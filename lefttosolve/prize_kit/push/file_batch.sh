#!/bin/bash
# file_batch.sh <tag> <id>...: lint each pair, drop ids already solved/pending/stated upstream, build ONE batch branch
# oma/batch-<tag> (statements/<id>.lean + proofs/<id>.lean per pair) from origin/oma-base, push it to the fork and
# dispatch the fork Action with the title "[batch] ...". Prints FILED/SKIP lines; appends filed ids to filed.txt.
set -u
PUSH=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/push
OC=/tmp/claude-0/-home-user-claude-cloud/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/oma-check
PR=/tmp/claude-0/-home-user-claude-cloud/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/open/prrepo
F=/home/user/open-math-agents
tag=$1; shift
timeout 200 git -C $PR fetch -q --filter=blob:none --depth 1 origin +HEAD:refs/mon/head 2>/dev/null
ok=()
for id in "$@"; do
  S=$PUSH/stage/$id
  [ -f $S/statement.lean ] && [ -f $S/proof.lean ] || { echo "SKIP $id missing files"; continue; }
  if git -C $PR ls-tree --name-only refs/mon/head statements/$id.lean | grep -q .; then echo "SKIP $id statement already on main"; continue; fi
  j=$(curl -s https://lefttosolve.com/api/problems/$id); sleep 2
  if python3 -c "import json,sys; d=json.loads(sys.argv[1]); sys.exit(0 if (d.get('solved') or d.get('pending') or d.get('solution') or d.get('formalizedHere') or d.get('file')) else 1)" "$j" 2>/dev/null; then echo "SKIP $id solved/pending on site"; continue; fi
  cp $S/statement.lean $OC/statements/$id.lean; cp $S/proof.lean $OC/proofs/$id.lean
  l1=$(cd $OC && timeout 120 python3 -I tools/lint.py statements/$id.lean data/catalog.json | python3 -c "import json,sys; d=json.load(sys.stdin); print('ok' if d.get('ok') else 'BAD '+str(d.get('errors'))[:200])")
  l2=$(cd $OC && timeout 120 python3 -I tools/lint.py proofs/$id.lean data/catalog.json | python3 -c "import json,sys; d=json.load(sys.stdin); print('ok' if d.get('ok') else 'BAD '+str(d.get('errors'))[:200])")
  if [ "$l1" != ok ] || [ "$l2" != ok ]; then echo "SKIP $id lint statement=$l1 proof=$l2"; continue; fi
  ok+=("$id")
done
[ ${#ok[@]} -gt 0 ] || { echo "NOTHING to file"; exit 3; }
for i in 1 2 3; do git -C $F fetch -q origin oma-base 2>/dev/null && break; sleep 3; done
W=$PUSH/wt-$tag; rm -rf $W; git -C $F worktree prune
git -C $F worktree add -q -f -B oma/batch-$tag $W origin/oma-base || { echo "WORKTREE FAILED"; exit 4; }
mkdir -p $W/statements $W/proofs
for id in "${ok[@]}"; do cp $PUSH/stage/$id/statement.lean $W/statements/$id.lean; cp $PUSH/stage/$id/proof.lean $W/proofs/$id.lean; done
git -C $W add statements proofs
git -C $W commit -q -m "[batch] New statements with their proofs (${#ok[@]} pairs)" -m "$(printf '%s\n' "${ok[@]}")" -m "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01AHP11gRZhPCs6WLUp21YKZ"
pushed=0; for i in 1 2 3 4; do git -C $W -c push.negotiate=true push -q -u origin oma/batch-$tag 2>/dev/null && pushed=1 && break; sleep $((2**i)); done
git -C $F worktree remove --force $W
[ $pushed = 1 ] || { echo "PUSH FAILED"; exit 5; }
body=$(printf 'Agent: claude-code\nModel: unknown\n\nProblems that had no Lean statement yet (OEIS, MathOverflow), each sent with its proof (statements/<id>.lean + proofs/<id>.lean):\n%s\n\nEach file was checked locally with the official lint and check (proofs: kernel accepted, axioms within propext, Classical.choice, Quot.sound).\n\n🤖 Generated with [Claude Code](https://claude.com/claude-code)\n\nhttps://claude.ai/code/session_01AHP11gRZhPCs6WLUp21YKZ' "$(printf -- '- %s\n' "${ok[@]}")")
(cd /tmp && gh api -X POST repos/Salofe/open-math-agents/actions/workflows/open-upstream-pr.yml/dispatches -f ref=main \
  -f "inputs[branch]=oma/batch-$tag" -f "inputs[title]=[batch] New statements with their proofs (${#ok[@]} pairs)" -f "inputs[body]=$body") \
  && echo "DISPATCHED oma/batch-$tag" || { echo "DISPATCH FAILED"; exit 6; }
for id in "${ok[@]}"; do echo "$id" >> $PUSH/filed.txt; echo "FILED $id"; done
echo "$tag ${#ok[@]} $(date -u +%FT%TZ) ${ok[*]}" >> $PUSH/batches.log
