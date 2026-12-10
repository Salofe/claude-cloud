#!/bin/bash
# samepr.sh <id> [origPR]  -- user-approved 28 Nov 20:25 UTC (LEARNINGS U10): when the statement or reduction of <id> has
# merged, re-run OUR OLDER proof PR instead of opening a new one: ONE commit on the fork branch oma/<id> (head of that PR)
# appending a comment line to proofs/<id>.lean. CI (pull_request synchronize) re-runs under the old number. Never force.
# Idempotent (one re-run per PR), verifies the PR head is oma/<id> before and after the push (git only), own ids only when
# the merged statement is ours, event ids only for PRs opened during the event. Prints "SAMEPR <id> #<n> ..." on success,
# "NOSAME <id>: <reason>" otherwise (caller falls back to -p2). DRYRUN=1 does everything except the push.
id=$1; orig=${2:-}; F=/home/user/open-math-agents; SP=/tmp/claude-0/-home-user-claude-cloud/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad
M=$SP/open/mon; UPURL=https://github.com/lefttosolve2/open-math-agents
[ -e $M/SAMEPR_ENABLED ] || { echo "NOSAME $id: disabled"; exit 1; }
exec 9>$M/.samepr.$id.lock; flock -n 9 || { echo "SAMEPR $id (busy elsewhere)"; exit 0; }
grep -q "^$id " $M/samepr_done.tsv 2>/dev/null && { echo "SAMEPR $id #$(grep "^$id " $M/samepr_done.tsv | head -1 | cut -d' ' -f2) (already re-run)"; exit 0; }
items=""; for t in 1 2 3; do items=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open author:Salofe in:title $id" -f per_page=100 --jq ".items[] | select(.title==\"$id\") | [.number,.created_at] | @tsv" 2>/dev/null) && break; items=FAIL; sleep $((t*3)); done
sleep 2.1
if [ "$items" = FAIL ] || [ -z "$items" ]; then
  [ -n "$orig" ] || { echo "NOSAME $id: no open Salofe PR titled $id (search: ${items:-empty})"; exit 1; }
  n=$orig; created=""
else
  if [ -n "$orig" ] && grep -q "^$orig	" <<<"$items"; then n=$orig; else n=$(sort -n <<<"$items" | head -1 | cut -f1); fi
  created=$(grep "^$n	" <<<"$items" | cut -f2)
fi
case $id in Erdos*) [ -n "$created" ] && [[ "$created" < "2026-11-28T17:00:00Z" ]] && { echo "NOSAME $id: PR #$n opened before the event"; exit 1; };; esac
if grep -qx "$id" $SP/open/own_statement_ids.txt 2>/dev/null && [ -f $SP/open/formalize/statements/$id.lean ]; then
  a=$(git hash-object $SP/open/formalize/statements/$id.lean); b=$(git -C $SP/open/prrepo rev-parse refs/mon/head:statements/$id.lean 2>/dev/null)
  [ "$a" = "$b" ] || { echo "NOSAME $id: statement on main differs from ours (adapt)"; exit 1; }
fi
git -C $F fetch -q origin "+refs/heads/oma/$id:refs/samepr/$id" 2>/dev/null || { echo "NOSAME $id: no fork branch oma/$id"; exit 1; }
sha=$(git -C $F rev-parse refs/samepr/$id)
P=proofs/$id.lean; git -C $F cat-file -e refs/samepr/$id:$P 2>/dev/null || P=reductions/$id.lean
git -C $F cat-file -e refs/samepr/$id:$P 2>/dev/null || { echo "NOSAME $id: no proofs/ or reductions/$id.lean on oma/$id"; exit 1; }
if git -C $F log -1 --format=%s refs/samepr/$id | grep -q "^$id: re-run the check"; then echo "$id $n $sha $(date -u +%FT%TZ) already" >> $M/samepr_done.tsv; echo "SAMEPR $id #$n (already re-run)"; exit 0; fi
prh=$(git ls-remote $UPURL refs/pull/$n/head 2>/dev/null | cut -f1)
[ "$prh" = "$sha" ] || { echo "NOSAME $id: PR #$n head ${prh:0:8} is not oma/$id ${sha:0:8}"; exit 1; }
W=$SP/submit/$id-same; rm -rf $W; git -C $F worktree prune
git -C $F worktree add -q -f --detach $W refs/samepr/$id || { echo "NOSAME $id: worktree"; exit 1; }
nl=0; [ -n "$(tail -c1 $W/$P)" ] && { printf '\n' >> $W/$P; nl=1; }
printf '%s\n' "-- Re-run after the statement or reduction merged upstream." >> $W/$P
git -C $W add $P && git -C $W commit -q -m "$id: re-run the check now that the statement or reduction is on main" -m "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01AHP11gRZhPCs6WLUp21YKZ" || { git -C $F worktree remove --force $W; echo "NOSAME $id: commit"; exit 1; }
d=$(git -C $W diff --numstat HEAD~1 HEAD); exp=$(printf '1\t0\t%s' "$P"); [ $nl = 1 ] && exp=$(printf '2\t1\t%s' "$P")
[ "$d" = "$exp" ] || { git -C $F worktree remove --force $W; echo "NOSAME $id: unexpected diff $d"; exit 1; }
new=$(git -C $W rev-parse HEAD)
if [ "${DRYRUN:-0}" = 1 ]; then git -C $F worktree remove --force $W; echo "DRY $id #$n ok (head verified ${sha:0:8})"; exit 0; fi
ok=0; for t in 1 2 3 4; do git -C $W push -q origin HEAD:refs/heads/oma/$id 2>/dev/null && { ok=1; break; }; sleep $((t*2)); done
git -C $F worktree remove --force $W
[ $ok = 1 ] || { echo "NOSAME $id: push failed"; exit 1; }
echo "$id $n $new $(date -u +%FT%TZ)" >> $M/samepr_done.tsv
for t in $(seq 1 30); do [ "$(git ls-remote $UPURL refs/pull/$n/head 2>/dev/null | cut -f1)" = "$new" ] && { echo "SAMEPR $id #$n (re-run pushed, PR head updated)"; exit 0; }; sleep 3; done
echo "SAMEPR $id #$n (pushed; PR head not yet updated after 90 s, check the PR)"
