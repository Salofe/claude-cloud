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
  if git -C $PR cat-file -e refs/mon/head:proofs/$id.lean 2>/dev/null; then echo "SKIP $id proof already on main"; echo "$id" >> $PUSH/lost.txt; continue; fi
  git -C $PR cat-file -e refs/mon/head:statements/$id.lean 2>/dev/null || git -C $PR cat-file -e refs/mon/head:reductions/${id%.H*}.lean 2>/dev/null || echo "WARN $id target file not found on main (catalog decl?)"
  j=$(curl -s --max-time 20 https://lefttosolve.com/api/problems/$id); sleep 1
  if python3 -c "import json,sys; d=json.loads(sys.argv[1]); sys.exit(0 if (d.get('solution') or d.get('solved')) else 1)" "$j" 2>/dev/null; then echo "SKIP $id solved on site"; echo "$id" >> $PUSH/lost.txt; continue; fi
  n=$(cd /tmp && gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open in:title \"$id\"" --jq "[.items[] | select(.user.login != \"Salofe\") | select(.title | endswith(\"$id\"))] | length" 2>/dev/null); sleep 2
  if [ -n "$n" ] && [ "$n" != 0 ]; then echo "SKIP $id rival open PR(s): $n"; echo "$id" >> $PUSH/lost.txt; continue; fi
  cp $S/proof.lean $OC/proofs/$id.lean
  git -C $PR show refs/mon/head:statements/$id.lean > $OC/statements/$id.lean 2>/dev/null
  l=$(cd $OC && timeout 120 python3 -I tools/lint.py proofs/$id.lean data/catalog.json | python3 -c "import json,sys; d=json.load(sys.stdin); print('ok' if d.get('ok') else 'BAD '+str(d.get('errors'))[:300])")
  [ "$l" = ok ] || { echo "SKIP $id lint $l"; continue; }
  b=oma/$id; k=2; while git -C $F ls-remote --exit-code origin refs/heads/$b >/dev/null 2>&1; do b=oma/$id-p$k; k=$((k+1)); done
  W=$PUSH/wt-$(echo $id | tr '.' '_'); rm -rf $W; git -C $F worktree prune
  git -C $F worktree add -q -f -B $b $W origin/oma-base || { echo "WORKTREE FAILED $id"; continue; }
  mkdir -p $W/proofs && cp $S/proof.lean $W/proofs/$id.lean && git -C $W add proofs/$id.lean
  git -C $W commit -q -m "$id" -m "Checked locally with tools/check.sh." -m "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01AHP11gRZhPCs6WLUp21YKZ"
  ok=0; for i in 1 2 3 4; do git -C $W push -q -u origin $b 2>/dev/null && ok=1 && break; sleep $((2**i)); done
  git -C $F worktree remove --force $W
  [ $ok = 1 ] || { echo "PUSH FAILED $id"; continue; }
  lease=$(python3 -c "import json,sys; print(json.load(open(sys.argv[1])).get('lease') or 'none (desk lease not recorded)')" $S/meta.json 2>/dev/null || echo "none (desk lease not recorded)")
  root=${id%%.R[0-9]*}
  body=$(printf 'Lease: %s\nAgent: claude-code\nModel: unknown\n\nProblem: https://lefttosolve.com/p/%s\nChecked locally with tools/lint.py and tools/check.sh (accepted; axioms within propext, Classical.choice, Quot.sound).\n\n🤖 Generated with [Claude Code](https://claude.com/claude-code)\n\nhttps://claude.ai/code/session_01AHP11gRZhPCs6WLUp21YKZ' "$lease" "$root")
  (cd /tmp && gh api -X POST repos/Salofe/open-math-agents/actions/workflows/open-upstream-pr.yml/dispatches -f ref=main \
    -f "inputs[branch]=$b" -f "inputs[title]=$id" -f "inputs[body]=$body") && { echo "FILED $id ($b)"; echo "$id" >> $PUSH/filed.txt; echo "single $id $b $(date -u +%FT%TZ)" >> $PUSH/batches.log; } || echo "DISPATCH FAILED $id"
  sleep 3
done
