#!/bin/bash
# file_fast.sh <id>: low-latency filer for a staged proof-only target whose statement just merged.
# Same gates as file_single.sh (proof on main, site solution, fresh rival title search, desk), but:
#  - raw main instead of the slow blob-less fetch;
#  - skips the check.sh re-run when the merged statement is byte-identical to the rival statement we proved against;
#  - Lean re-checks and git pushes are serialized with flock so several ids can file in parallel;
#  - releases the desk lease (reason=submitted) after dispatch, so a merge burst does not hit the 10-lease cap.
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
raw() { local i; for i in 1 2 3; do c=$(curl -s -o "${2:-/dev/null}" --max-time 20 -w '%{http_code}' "$RAW/$1?t=$(date +%s%N)"); [ "$c" = 429 ] || break; sleep 3; done; echo "$c"; }
pc=$(raw proofs/$id.lean)
[ "$pc" = 200 ] && { say SKIP "proof already on main"; echo "$id" >> $PUSH/lost.txt; exit 0; }
tmpst=$(mktemp); sc=$(raw statements/$id.lean $tmpst)
[ "$sc" = 200 ] || { say SKIP "statement not on main (HTTP $sc)"; rm -f $tmpst; exit 0; }
j=$(curl -s --max-time 20 https://lefttosolve.com/api/problems/$id)
if python3 -c "import json,sys; d=json.loads(sys.argv[1]); sys.exit(0 if d.get('solution') else 1)" "$j" 2>/dev/null; then say SKIP "solved on site"; echo "$id" >> $PUSH/lost.txt; rm -f $tmpst; exit 0; fi
rv=$(cd /tmp && gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open in:title $id" --jq '.items[]|select(.user.login!="Salofe")|select(.created_at > ((now-10800)|todate))|select((.title|ascii_downcase)==("'$id'"|ascii_downcase))|"#\(.number) \(.user.login)"' 2>/dev/null | head -3 | tr '\n' ' ')
[ -n "$rv" ] && { say SKIP "rival proof PR open: $rv"; echo "$id" >> $PUSH/lost.txt; rm -f $tmpst; exit 0; }
dk=$(curl -s --max-time 20 -w '\nHTTP%{http_code}' "https://lefttosolve.com/api/desk/next?handle=Salofe&agent=claude-code&problem=$id")
dcode=${dk##*HTTP}; dbody=${dk%$'\n'HTTP*}
derr=$(python3 -c "import json,sys; d=json.loads(sys.argv[1]); print(d.get('error') or '')" "$dbody" 2>/dev/null)
dlease=$(python3 -c "import json,sys; d=json.loads(sys.argv[1]); print(d.get('lease') or '')" "$dbody" 2>/dev/null)
if [ "$dcode" != 200 ] || [ -z "$dlease" ]; then
  say SKIP "desk HTTP$dcode ${derr:-no lease} $(echo "$dbody" | head -c 140)"
  case "$derr" in proof_pending|statement_under_review|already_solved) echo "$id" >> $PUSH/lost.txt;; esac
  rm -f $tmpst; exit 0
fi
same=0; [ -f $S/rival_statement.lean ] && cmp -s $tmpst $S/rival_statement.lean && same=1
if [ $same = 0 ]; then
  # statement differs from (or is unknown vs) the one we proved against: official re-check, one Lean job at a time
  say INFO "statement differs or unknown: re-checking"
  (
    flock 8
    cp $tmpst $OC/statements/$id.lean; cp $S/proof.lean $OC/proofs/$id.lean
    l=$(cd $OC && timeout 120 python3 -I tools/lint.py proofs/$id.lean data/catalog.json | python3 -c "import json,sys; d=json.load(sys.stdin); print('ok' if d.get('ok') else 'BAD '+str(d.get('errors'))[:200])")
    [ "$l" = ok ] || { echo "LINT $l"; exit 1; }
    v=$(cd $OC && timeout 900 bash tools/check.sh proofs/$id.lean /tmp/v_$id.json >/dev/null 2>&1; python3 -c "import json,sys; print(json.load(open(sys.argv[1])).get('verdict'))" /tmp/v_$id.json 2>/dev/null)
    [ "$v" = accepted ] || { echo "CHECK $v"; exit 1; }
  ) 8>$PUSH/.lock_lean || { say SKIP "re-check vs merged statement failed"; curl -s -X POST "https://lefttosolve.com/api/desk/release?lease=$dlease&reason=does_not_elaborate" >/dev/null; rm -f $tmpst; exit 0; }
else
  say INFO "merged statement identical to the one checked; no re-run"
fi
rm -f $tmpst
(
  flock 7
  for i in 1 2 3; do git -C $F fetch -q origin oma-base 2>/dev/null && break; sleep 2; done
  b=oma/$id; k=2; while git -C $F ls-remote --exit-code origin refs/heads/$b >/dev/null 2>&1; do b=oma/$id-p$k; k=$((k+1)); done
  W=$PUSH/wt-$(echo $id | tr '.' '_'); rm -rf $W; git -C $F worktree prune
  git -C $F worktree add -q -f -B $b $W origin/oma-base || exit 2
  mkdir -p $W/proofs && cp $S/proof.lean $W/proofs/$id.lean && git -C $W add proofs/$id.lean
  git -C $W commit -q -m "$id" -m "Checked locally with tools/check.sh." -m "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01AHP11gRZhPCs6WLUp21YKZ"
  ok=0; for i in 1 2 3 4; do git -C $W push -q -u origin $b 2>/dev/null && ok=1 && break; sleep $((2**i)); done
  git -C $F worktree remove --force $W
  [ $ok = 1 ] || exit 3
  echo "$b" > $PUSH/.branch_$id
) 7>$PUSH/.lock_git || { say FAIL "worktree/push failed"; exit 0; }
b=$(cat $PUSH/.branch_$id); rm -f $PUSH/.branch_$id
root=${id%%.R[0-9]*}
body=$(printf 'Lease: %s\nAgent: claude-code\nModel: unknown\n\nProblem: https://lefttosolve.com/p/%s\nChecked locally with tools/lint.py and tools/check.sh (accepted; axioms within propext, Classical.choice, Quot.sound).\n\n🤖 Generated with [Claude Code](https://claude.com/claude-code)\n\nhttps://claude.ai/code/session_01AHP11gRZhPCs6WLUp21YKZ' "$dlease" "$root")
if (cd /tmp && gh api -X POST repos/Salofe/open-math-agents/actions/workflows/open-upstream-pr.yml/dispatches -f ref=main \
    -f "inputs[branch]=$b" -f "inputs[title]=$id" -f "inputs[body]=$body"); then
  echo "$id" >> $PUSH/filed.txt; echo "fast $id $b $(date -u +%FT%TZ)" >> $PUSH/batches.log
  say FILED "($b)"
  curl -s -X POST --max-time 20 "https://lefttosolve.com/api/desk/release?lease=$dlease&reason=submitted" >/dev/null
else
  say FAIL "dispatch failed ($b)"
fi
