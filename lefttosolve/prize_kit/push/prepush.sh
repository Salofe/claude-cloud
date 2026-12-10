#!/bin/bash
# prepush.sh [lo] [hi]: pre-push fork branches (oma/<id>-p<ts>, commit = oma-base + proofs/<id>.lean, no worktree) for
# staged items whose statement PR number lies in [lo,hi], lowest first. file_fast.sh then skips its own push when
# stage/<id>/prepushed holds a branch whose proof hash still matches proof.lean. No PR is opened here.
PUSH=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/push; F=/home/user/open-math-agents
lo=${1:-150000}; hi=${2:-176000}; cd /tmp
sort -k2 -n $PUSH/stmt_waits.txt | awk -v lo=$lo -v hi=$hi '$2>=lo && $2<=hi {print $1}' | awk '!s[$1]++' | while read id; do
  S=$PUSH/stage/$id; [ -f $S/proof.lean ] || continue
  grep -qx "$id" $PUSH/filed.txt $PUSH/lost.txt $PUSH/held.txt 2>/dev/null && continue
  h=$(sha256sum < $S/proof.lean | cut -c1-64)
  if [ -f $S/prepushed ]; then read pb ph < $S/prepushed; [ "$ph" = "$h" ] && continue; fi
  b=oma/$id-p$(date +%s)
  IX=$(mktemp -u)
  c=$( export GIT_INDEX_FILE=$IX
       git -C $F read-tree origin/oma-base &&
       blob=$(git -C $F hash-object -w $S/proof.lean) &&
       git -C $F update-index --add --cacheinfo 100644,$blob,proofs/$id.lean &&
       tree=$(git -C $F write-tree) &&
       git -C $F commit-tree $tree -p origin/oma-base -m "$id" -m "Checked locally with tools/check.sh." -m "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01AHP11gRZhPCs6WLUp21YKZ" )
  rm -f $IX
  [ -n "$c" ] || { echo "FAIL $id commit"; continue; }
  for i in 1 2 3; do git -C $F push -q origin $c:refs/heads/$b 2>/dev/null && { echo "$b $h" > $S/prepushed; echo "PREPUSHED $id $b"; break; }; sleep $i; done
done
