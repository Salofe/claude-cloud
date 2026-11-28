#!/bin/bash
# repush_step_samepr.sh <stepid>  -- DISABLED unless the user approved (see LEARNINGS C2): adds one commit to the EXISTING
# fork branch oma/<stepid> (head of our older proof PR) that appends a comment line to proofs/<stepid>.lean, so the
# upstream check-proof workflow (on: pull_request, synchronize) re-runs on the same, older PR number. Never force-pushes.
set -u
[ -e "$(dirname $0)/SAMEPR_ENABLED" ] || { echo "SKIP $1: same-PR re-push not enabled"; exit 0; }
id=$1; F=/home/user/open-math-agents; SP=/tmp/claude-0/-home-user-claude-cloud/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad
git -C $F fetch -q origin "oma/$id" || { echo "FAIL $id: no branch"; exit 1; }
W=$SP/submit/$id-same; rm -rf $W; git -C $F worktree prune
git -C $F worktree add -q -f --detach $W FETCH_HEAD || { echo "FAIL $id: worktree"; exit 1; }
printf '%s\n' "-- Re-checked after the reduction merged upstream." >> $W/proofs/$id.lean
git -C $W add proofs/$id.lean && git -C $W commit -q -m "$id: re-run the check now that the reduction is on main" -m "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01AHP11gRZhPCs6WLUp21YKZ"
ok=0; for t in 1 2 3 4; do git -C $W push -q origin HEAD:refs/heads/oma/$id 2>/dev/null && { ok=1; break; }; sleep $((t*2)); done
git -C $F worktree remove --force $W
[ $ok = 1 ] && echo "SAMEPR $id pushed to oma/$id" || echo "FAIL $id: push"
