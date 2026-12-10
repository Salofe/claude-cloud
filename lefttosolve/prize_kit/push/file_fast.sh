#!/bin/bash
# file_fast.sh <id>: low-latency filer for a staged proof-only target whose statement (or step reduction) just merged.
# FF_ST=<file>: the merged target text (from the git watcher); skips the raw target fetch.
# Gates run concurrently: proof not on main (raw), target on main (raw), no site solution, no fresh rival PR titled
# with the id (search), desk lease (409 proof_pending/statement_under_review -> skip). Meanwhile the branch is prepared
# locally (worktree+commit); the push happens only after every gate passes, then the fork Action is dispatched.
# No check.sh re-run when the merged statement is byte-identical to the rival statement we proved against (or meta says
# the proof was checked against main). Lean re-checks and git work are serialized with flock; the desk lease is released
# (reason=submitted) after dispatch so merge bursts do not hit the 10-lease cap.
set -u
id=$1
PUSH=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/push
OC=/tmp/claude-0/-home-user-claude-cloud/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/oma-check
F=/home/user/open-math-agents
RAW=https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main
S=$PUSH/stage/$id
t0=$(date +%s)
say() { echo "$1 $id $2 (+$(( $(date +%s) - t0 ))s)"; }
[ -f $S/proof.lean ] || { say SKIP "no proof file"; exit 0; }
exec 9>$PUSH/.lock_$id; flock -n 9 || { say SKIP "already running"; exit 0; }
grep -qx "$id" $PUSH/filed.txt && { say SKIP "already filed"; exit 0; }
grep -qx "$id" $PUSH/held.txt 2>/dev/null && { say SKIP "held: needs the user's OK"; exit 0; }
# a disproof files only after two skeptical reviews marked REVIEWED-OK in meta.json (genuine falsity, not a formalization gap)
if grep -q "OMA.disproof" $S/proof.lean && ! grep -q "REVIEWED-OK" $S/meta.json 2>/dev/null; then
  grep -qx "$id" $PUSH/reviewreq.txt 2>/dev/null || echo "$id" >> $PUSH/reviewreq.txt
  say SKIP "disproof not reviewed (REVIEWED-OK missing)"; exit 0; fi
T=$(mktemp -d)
WC=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/wclone.git
raw() { local i c; for i in 1 2 3; do c=$(curl -s -o "${2:-/dev/null}" --max-time 20 -w '%{http_code}' "$RAW/$1?t=$(date +%s%N)"); [ "$c" = 429 ] || break; sleep 2; done
  case "$c" in 200|404) ;; *) # raw host throttled or down: fall back to the watcher's tree-only clone of main
    if [ -n "$(git -C $WC ls-tree main -- $1 2>/dev/null)" ]; then c=200; [ -n "${2:-}" ] && { timeout 60 git -C $WC show main:$1 > "$2" 2>/dev/null || c=000; }; else c=404; fi;; esac
  echo "$c"; }
case "$id" in *.R[0-9]*.H[0-9]*) tgt=reductions/${id%.H*}.lean;; *) tgt=statements/$id.lean;; esac
# --- gates, concurrently ---
( raw proofs/$id.lean > $T/pc ) & g1=$!
if [ -n "${FF_ST:-}" ] && [ -s "$FF_ST" ]; then cp "$FF_ST" $T/st; echo 200 > $T/sc; g2=; else ( raw $tgt $T/st > $T/sc ) & g2=$!; fi
( curl -s --max-time 20 https://lefttosolve.com/api/problems/$id > $T/site ) & g3=$!
( cd /tmp && gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open in:title $id" --jq '.items[]|select(.user.login!="Salofe")|select(.created_at > ((now-10800)|todate))|select((.title|ascii_downcase)==("'$id'"|ascii_downcase))|"#\(.number) \(.user.login)"' 2>/dev/null | grep "^#" | head -3 | tr '\n' ' ' > $T/rv ) & g4=$!
( curl -s --max-time 20 -w '\nHTTP%{http_code}' "https://lefttosolve.com/api/desk/next?handle=Salofe&agent=claude-code&problem=$id" > $T/desk ) & g5=$!
# --- local branch prep (worktree + commit) concurrently with the gates; push only after every gate passes ---
b=oma/$id-f$(date +%s)
W=$PUSH/wt-$(echo $id | tr '.' '_')
# a branch pre-pushed by prepush.sh with the same proof bytes skips the worktree, commit and push entirely
pre=0; if [ -f $S/prepushed ]; then read pb ph < $S/prepushed; [ -n "$pb" ] && [ "$ph" = "$(sha256sum < $S/proof.lean | cut -c1-64)" ] && pre=1; fi
if [ $pre = 1 ]; then b=$pb; touch $T/prepped $T/pushed; (exit 0) & gitpid=$!; say INFO "using prepushed $b"; else
(
 (
  flock 7
  M=$PUSH/.oma_base_fetched
  if [ ! -f $M ] || [ $(( $(date +%s) - $(stat -c %Y $M) )) -gt 86400 ]; then timeout 20 git -C $F fetch -q origin oma-base 2>/dev/null && touch $M; fi
  rm -rf $W; git -C $F worktree prune
  git -C $F worktree add -q -f -B $b $W origin/oma-base || exit 2
  mkdir -p $W/proofs && cp $S/proof.lean $W/proofs/$id.lean && git -C $W add proofs/$id.lean
  git -C $W commit -q -m "$id" -m "Checked locally with tools/check.sh." -m "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01AHP11gRZhPCs6WLUp21YKZ" || exit 3
  touch $T/prepped
 ) 7>$PUSH/.lock_git
 [ -f $T/prepped ] || exit 2
 # push to OUR fork while the gates run (no PR is opened until the dispatch below)
 for i in 1 2 3; do git -C $W push -q -u origin $b 2>/dev/null && { touch $T/pushed; break; }; sleep $i; done
) & gitpid=$!
fi
wait $g1 ${g2:-} $g3 $g4 $g5
bail() { wait $gitpid 2>/dev/null; [ $pre = 1 ] || { git -C $F worktree remove --force $W 2>/dev/null; git -C $F branch -D -q $b 2>/dev/null; }; rm -rf $T; exit 0; }
pc=$(cat $T/pc); sc=$(cat $T/sc)
[ "$pc" = 200 ] && { say SKIP "proof already on main"; echo "$id" >> $PUSH/lost.txt; bail; }
[ "$sc" = 200 ] || { say SKIP "$tgt not on main (HTTP $sc)"; bail; }
if python3 -c "import json,sys; d=json.load(open(sys.argv[1])); sys.exit(0 if d.get('solution') else 1)" $T/site 2>/dev/null; then say SKIP "solved on site"; echo "$id" >> $PUSH/lost.txt; bail; fi
rv=$(cat $T/rv); [ -n "$rv" ] && { say SKIP "rival proof PR open: $rv"; echo "$id" >> $PUSH/lost.txt; bail; }
dk=$(cat $T/desk); dcode=${dk##*HTTP}; dbody=${dk%$'\n'HTTP*}
derr=$(python3 -c "import json,sys; d=json.loads(sys.argv[1]); print(d.get('error') or '')" "$dbody" 2>/dev/null)
dlease=$(python3 -c "import json,sys; d=json.loads(sys.argv[1]); print(d.get('lease') or '')" "$dbody" 2>/dev/null)
if [ "$dcode" != 200 ] || [ -z "$dlease" ]; then
  say SKIP "desk HTTP$dcode ${derr:-no lease} $(echo "$dbody" | head -c 140)"
  case "$derr" in proof_pending|statement_under_review|already_solved) echo "$id" >> $PUSH/lost.txt;; esac
  bail
fi
same=0
[ -f $S/rival_statement.lean ] && cmp -s $T/st $S/rival_statement.lean && same=1
python3 -c "import json,sys; sys.exit(0 if json.load(open(sys.argv[1])).get('statement_on_main') is True else 1)" $S/meta.json 2>/dev/null && same=1
if [ $same = 0 ]; then
  say INFO "target differs or unknown: re-checking"
  (
    flock 8
    case "$id" in *.R[0-9]*.H[0-9]*) cp $T/st $OC/$tgt;; *) cp $T/st $OC/statements/$id.lean;; esac
    cp $S/proof.lean $OC/proofs/$id.lean
    l=$(cd $OC && timeout 120 python3 -I tools/lint.py proofs/$id.lean data/catalog.json | python3 -c "import json,sys; d=json.load(sys.stdin); print('ok' if d.get('ok') else 'BAD '+str(d.get('errors'))[:200])")
    [ "$l" = ok ] || { echo "LINT $l"; exit 1; }
    v=$(cd $OC && timeout 900 bash tools/check.sh proofs/$id.lean /tmp/v_$id.json >/dev/null 2>&1; python3 -c "import json,sys; print(json.load(open(sys.argv[1])).get('verdict'))" /tmp/v_$id.json 2>/dev/null)
    [ "$v" = accepted ] || { echo "CHECK $v"; exit 1; }
  ) 8>$PUSH/.lock_lean || { say SKIP "re-check vs merged target failed"; curl -s -X POST "https://lefttosolve.com/api/desk/release?lease=$dlease&reason=does_not_elaborate" >/dev/null; bail; }
fi
wait $gitpid; [ -f $T/prepped ] || { say FAIL "worktree/commit failed"; bail; }
ok=0; [ -f $T/pushed ] && ok=1
[ $ok = 1 ] || for i in 1 2 3 4; do git -C $W push -q -u origin $b 2>/dev/null && ok=1 && break; sleep $i; done
git -C $F worktree remove --force $W 2>/dev/null
[ $ok = 1 ] || { say FAIL "push failed ($b)"; rm -rf $T; exit 0; }
say INFO "pushed $b"
rm -rf $T
root=${id%%.R[0-9]*}
body=$(printf 'Lease: %s\nAgent: claude-code\nModel: unknown\n\nProblem: https://lefttosolve.com/p/%s\nChecked locally with tools/lint.py and tools/check.sh (accepted; axioms within propext, Classical.choice, Quot.sound).\n\n🤖 Generated with [Claude Code](https://claude.com/claude-code)\n\nhttps://claude.ai/code/session_01AHP11gRZhPCs6WLUp21YKZ' "$dlease" "$root")
dok=1; for i in 1 2 3 4; do
  (cd /tmp && gh api -X POST repos/Salofe/open-math-agents/actions/workflows/open-upstream-pr.yml/dispatches -f ref=main \
    -f "inputs[branch]=$b" -f "inputs[title]=$id" -f "inputs[body]=$body" 2>>$PUSH/dispatch_err.log) && { dok=0; break; }
  echo "$(date -u +%T) $id dispatch try $i failed" >> $PUSH/dispatch_err.log; sleep $i
done
if [ $dok = 0 ]; then
  rm -f $S/prepushed; echo "$id" >> $PUSH/filed.txt; echo "fast $id $b $(date -u +%FT%TZ)" >> $PUSH/batches.log
  say FILED "($b)"
  bf=$(mktemp); printf '%s' "$body" > $bf; (setsid bash $PUSH/redispatch_check.sh "$b" "$id" $bf >/dev/null 2>&1 &)
  curl -s -X POST --max-time 20 "https://lefttosolve.com/api/desk/release?lease=$dlease&reason=submitted" >/dev/null
else
  say FAIL "dispatch failed ($b)"
fi
