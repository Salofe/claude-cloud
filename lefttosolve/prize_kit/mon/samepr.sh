#!/bin/bash
# samepr.sh <id> [origPR]  -- user-approved 28 Nov 20:25 UTC (LEARNINGS U10): when the statement or reduction of <id> has
# merged, re-run OUR OLDER proof PR instead of opening a new one: add one commit to the fork branch oma/<id> (the head of
# that PR) appending a comment line to proofs/<id>.lean. CI (on: pull_request, synchronize) re-runs under the old number.
# Never force-pushes. Prints "SAMEPR <id> #<n>" on success, "NOSAME <id>: <reason>" otherwise (caller falls back to -p2).
# DRYRUN=1 does everything except the push.
id=$1; orig=${2:-}; F=/home/user/open-math-agents; SP=/tmp/claude-0/-home-user-claude-cloud/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad
open=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open author:Salofe in:title $id" --jq "[.items[] | select(.title==\"$id\") | .number] | sort | .[]" 2>/dev/null)
[ -n "$open" ] || { echo "NOSAME $id: no open Salofe PR titled $id"; exit 1; }
if [ -n "$orig" ] && grep -qx "$orig" <<<"$open"; then n=$orig; else n=$(head -1 <<<"$open"); fi
git -C $F fetch -q origin "oma/$id" 2>/dev/null || { echo "NOSAME $id: no fork branch oma/$id"; exit 1; }
git -C $F cat-file -e FETCH_HEAD:proofs/$id.lean 2>/dev/null || { echo "NOSAME $id: no proofs/$id.lean on oma/$id"; exit 1; }
W=$SP/submit/$id-same; rm -rf $W; git -C $F worktree prune
git -C $F worktree add -q -f --detach $W FETCH_HEAD || { echo "NOSAME $id: worktree"; exit 1; }
[ "$(git -C $W ls-files | grep -c '^proofs/')" -ge 1 ] || true
nl=0; [ -n "$(tail -c1 $W/proofs/$id.lean)" ] && { printf '\n' >> $W/proofs/$id.lean; nl=1; }
printf '%s\n' "-- Re-run after the statement or reduction merged upstream." >> $W/proofs/$id.lean
git -C $W add proofs/$id.lean && git -C $W commit -q -m "$id: re-run the check now that the statement or reduction is on main" -m "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01AHP11gRZhPCs6WLUp21YKZ" || { git -C $F worktree remove --force $W; echo "NOSAME $id: commit"; exit 1; }
# exactly one file changed, by exactly one appended line
d=$(git -C $W diff --numstat HEAD~1 HEAD); exp=$(printf '1\t0\tproofs/%s.lean' "$id"); [ $nl = 1 ] && exp=$(printf '2\t1\tproofs/%s.lean' "$id"); [ "$d" = "$exp" ] || { git -C $F worktree remove --force $W; echo "NOSAME $id: unexpected diff $d"; exit 1; }
if [ "${DRYRUN:-0}" = 1 ]; then git -C $F worktree remove --force $W; echo "DRY $id #$n ok"; exit 0; fi
ok=0; for t in 1 2 3 4; do git -C $W push -q origin HEAD:refs/heads/oma/$id 2>/dev/null && { ok=1; break; }; sleep $((t*2)); done
git -C $F worktree remove --force $W
[ $ok = 1 ] && echo "SAMEPR $id #$n" || { echo "NOSAME $id: push failed"; exit 1; }
