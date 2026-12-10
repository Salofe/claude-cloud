#!/bin/bash
# file_single.sh <id>...: proof-only targets whose statement is already on upstream main. For each id: skip if a proof is
# on main, the statement is missing, the site shows a solution, or an open PR titled with the id exists; lint; push
# oma/<id> (or oma/<id>-p<k> if taken) from origin/oma-base with proofs/<id>.lean; dispatch the fork Action, title = id.
set -u
PUSH=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/push
OC=/tmp/claude-0/-home-user-claude-cloud/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/oma-check
PR=/tmp/claude-0/-home-user-claude-cloud/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/open/prrepo
F=/home/user/open-math-agents
timeout 200 git -C $PR fetch -q --filter=blob:none --depth 1 origin +HEAD:refs/mon/head 2>/dev/null
for i in 1 2 3; do git -C $F fetch -q origin oma-base 2>/dev/null && break; sleep 3; done
for id in "$@"; do
  S=$PUSH/stage/$id
  [ -f $S/proof.lean ] || { echo "SKIP $id no proof file"; continue; }
  grep -qx "$id" $PUSH/filed.txt && { echo "SKIP $id already filed"; continue; }
  if git -C $PR ls-tree --name-only refs/mon/head proofs/$id.lean 2>/dev/null | grep -q .; then echo "SKIP $id proof already on main"; echo "$id" >> $PUSH/lost.txt; continue; fi
  git -C $PR ls-tree --name-only refs/mon/head statements/$id.lean reductions/${id%.H*}.lean 2>/dev/null | grep -q . || echo "WARN $id target file not found on main (catalog decl?)"
  j=$(curl -s --max-time 20 https://lefttosolve.com/api/problems/$id); sleep 1
  if python3 -c "import json,sys; d=json.loads(sys.argv[1]); sys.exit(0 if (d.get('solution') or d.get('solved')) else 1)" "$j" 2>/dev/null; then echo "SKIP $id solved on site"; echo "$id" >> $PUSH/lost.txt; continue; fi
  # Title search: a FRESH (<3 h) open rival PR titled exactly the id is a live competitor (older ones are usually dead
  # filed-early PRs, which the desk below judges); the desk can miss fresh ones
  # when our own account already holds a lease (helper leases), so check titles too.
  rv=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open in:title $id" --jq '.items[]|select(.user.login!="Salofe")|select(.created_at > ((now-10800)|todate))|select((.title|ascii_downcase)==("'$id'"|ascii_downcase))|"#\(.number) \(.user.login)"' 2>/dev/null | head -3 | tr '\n' ' ')
  if [ -n "$rv" ]; then echo "SKIP $id rival proof PR open: $rv"; echo "$id" >> $PUSH/lost.txt; continue; fi
  # The desk is authoritative: 409 proof_pending = a rival proof awaits its verdict; statement_under_review = flagged.
  # Old open rival PRs without a pending verdict are dead (rejected / filed early) and do not block us.
  dk=$(curl -s --max-time 20 -w '\nHTTP%{http_code}' "https://lefttosolve.com/api/desk/next?handle=Salofe&agent=claude-code&problem=$id"); sleep 1
  dcode=${dk##*HTTP}; dbody=${dk%$'\n'HTTP*}
  derr=$(python3 -c "import json,sys; d=json.loads(sys.argv[1]); print(d.get('error') or '')" "$dbody" 2>/dev/null)
  dlease=$(python3 -c "import json,sys; d=json.loads(sys.argv[1]); print(d.get('lease') or '')" "$dbody" 2>/dev/null)
  if [ "$dcode" != 200 ] || [ -z "$dlease" ]; then
    if [ "$derr" = proof_pending ] && grep -q "Salofe" <<<"$dbody"; then :; fi
    echo "SKIP $id desk HTTP$dcode ${derr:-no lease} $(echo "$dbody" | head -c 160)"
    case "$derr" in proof_pending|statement_under_review) echo "$id" >> $PUSH/lost.txt;; esac
    continue
  fi
  cp $S/proof.lean $OC/proofs/$id.lean
  if git -C $PR ls-tree --name-only refs/mon/head statements/$id.lean | grep -q .; then
    curl -s --max-time 30 -f -o $OC/statements/$id.lean "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/$id.lean?t=$(date +%s)" || timeout 120 git -C $PR show refs/mon/head:statements/$id.lean > $OC/statements/$id.lean 2>/dev/null
  fi
  case "$id" in *.R[0-9]*.H[0-9]*) rd=${id%.H*}; [ -f $OC/reductions/$rd.lean ] || curl -s --max-time 30 -f -o $OC/reductions/$rd.lean "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/$rd.lean?t=$(date +%s)" || { sleep 5; curl -s --max-time 30 -f -o $OC/reductions/$rd.lean "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/$rd.lean?t=$(date +%s)"; };; esac
  l=$(cd $OC && timeout 120 python3 -I tools/lint.py proofs/$id.lean data/catalog.json | python3 -c "import json,sys; d=json.load(sys.stdin); print('ok' if d.get('ok') else 'BAD '+str(d.get('errors'))[:300])")
  [ "$l" = ok ] || { echo "SKIP $id lint $l"; continue; }
  if python3 -c "import json,sys; d=json.load(open(sys.argv[1])); sys.exit(0 if (d.get('statement_pr') or d.get('statement_on_main') is False) else 1)" $S/meta.json 2>/dev/null; then
    # proved against a PR version of the statement: re-check against the merged one
    v=$(cd $OC && timeout 900 bash tools/check.sh proofs/$id.lean /tmp/v_$id.json >/dev/null 2>&1; python3 -c "import json,sys; print(json.load(open(sys.argv[1])).get('verdict'))" /tmp/v_$id.json 2>/dev/null)
    [ "$v" = accepted ] || { echo "SKIP $id check vs merged statement: $v"; continue; }
  fi
  b=oma/$id; k=2; while git -C $F ls-remote --exit-code origin refs/heads/$b >/dev/null 2>&1; do b=oma/$id-p$k; k=$((k+1)); done
  W=$PUSH/wt-$(echo $id | tr '.' '_'); rm -rf $W; git -C $F worktree prune
  git -C $F worktree add -q -f -B $b $W origin/oma-base || { echo "WORKTREE FAILED $id"; continue; }
  mkdir -p $W/proofs && cp $S/proof.lean $W/proofs/$id.lean && git -C $W add proofs/$id.lean
  git -C $W commit -q -m "$id" -m "Checked locally with tools/check.sh." -m "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01AHP11gRZhPCs6WLUp21YKZ"
  ok=0; for i in 1 2 3 4; do git -C $W push -q -u origin $b 2>/dev/null && ok=1 && break; sleep $((2**i)); done
  git -C $F worktree remove --force $W
  [ $ok = 1 ] || { echo "PUSH FAILED $id"; continue; }
  lease=$dlease
  root=${id%%.R[0-9]*}
  body=$(printf 'Lease: %s\nAgent: claude-code\nModel: unknown\n\nProblem: https://lefttosolve.com/p/%s\nChecked locally with tools/lint.py and tools/check.sh (accepted; axioms within propext, Classical.choice, Quot.sound).\n\n🤖 Generated with [Claude Code](https://claude.com/claude-code)\n\nhttps://claude.ai/code/session_01AHP11gRZhPCs6WLUp21YKZ' "$lease" "$root")
  (cd /tmp && gh api -X POST repos/Salofe/open-math-agents/actions/workflows/open-upstream-pr.yml/dispatches -f ref=main \
    -f "inputs[branch]=$b" -f "inputs[title]=$id" -f "inputs[body]=$body") && { echo "FILED $id ($b)"; echo "$id" >> $PUSH/filed.txt; echo "single $id $b $(date -u +%FT%TZ)" >> $PUSH/batches.log; } || echo "DISPATCH FAILED $id"
  sleep 3
done
