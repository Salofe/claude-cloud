#!/bin/bash
# push_file.sh <reductions|proofs> <id> : push oma/<id> with exactly <dir>/<id>.lean from oma-check, based on origin/oma-base
set -u
dir=$1; id=$2; SP=/tmp/claude-0/-home-user-claude-cloud/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad; F=/home/user/open-math-agents
for i in 1 2 3 4 5; do git -C $F fetch -q origin oma-base 2>/dev/null && break; sleep 3; done
W=$SP/submit/$id; rm -rf "$W"; git -C $F worktree prune
git -C $F worktree add -q -f -B oma/$id "$W" origin/oma-base || { echo "WORKTREE FAILED"; exit 4; }
mkdir -p "$W/$dir" && cp $SP/oma-check/$dir/$id.lean "$W/$dir/" && git -C "$W" add $dir/$id.lean
git -C "$W" commit -q -m "$id" -m "Checked locally with tools/check.sh." -m "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01AHP11gRZhPCs6WLUp21YKZ"
ok=0; for i in 1 2 3 4; do git -C "$W" push -q -u origin oma/$id 2>/dev/null && ok=1 && break; sleep $((2**i)); done
git -C $F worktree remove --force "$W"
[ $ok = 1 ] && echo "PUSHED oma/$id" || { echo "PUSH FAILED $id"; exit 5; }
