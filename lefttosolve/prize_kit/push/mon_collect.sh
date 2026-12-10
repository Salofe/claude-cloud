#!/bin/bash
# Staging monitor: refresh upstream main ref every 3rd loop; print READY when the unfiled staged set changes.
PUSH=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/push
PR=/tmp/claude-0/-home-user-claude-cloud/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/open/prrepo
FL=/home/user/claude-cloud/lefttosolve/push/flagged_skip.txt
last=""; n=0
while true; do
  if [ $((n % 3)) = 0 ]; then timeout 150 git -C $PR fetch -q --filter=blob:none --depth 1 origin +HEAD:refs/mon/head 2>/dev/null || echo "WARN main ref fetch failed"; fi
  n=$((n+1))
  r=$(bash $PUSH/collect.sh 2>/dev/null | while read -r x; do i=${x#S:}; grep -qx "$i" $FL 2>/dev/null && { echo "$i" >> $PUSH/lost.txt; continue; }; echo "$x"; done | sort | tr '\n' ' ')
  if [ -n "$r" ] && [ "$r" != "$last" ]; then echo "READY $(wc -w <<<"$r") unfiled (S: = proof-only): $r"; last="$r"; fi
  sleep 200
done
