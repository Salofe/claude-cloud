#!/bin/bash
# final_file.sh: one pass of file_fast.sh over staged proofs whose statement is on main (end of the 10 Dec push).
PUSH=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/push
cap=0
while read -r id; do
  out=$(cd /tmp && timeout 900 bash $PUSH/file_fast.sh "$id" 2>&1 | grep -E '^(FILED|SKIP|FAIL)')
  echo "$(date -u +%T) $out"
  case "$out" in *too_many_waiting*) cap=$((cap+1));; *) cap=0;; esac
  [ $cap -ge 3 ] && { echo "STOP: too_many_waiting three times in a row"; break; }
  sleep 3
done < $PUSH/final_ready.txt
echo DONE
