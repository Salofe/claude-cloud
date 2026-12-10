#!/bin/bash
# stmt_watch.sh: for each "id statementPR" in stmt_waits.txt not yet filed/lost, poll upstream main for
# statements/<id>.lean (raw, cache-busted); when it appears, run file_single.sh <id> at once (desk check inside).
PUSH=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/push
declare -A done
while true; do
  while read -r id spr; do
    [ -z "$id" ] && continue
    [ -n "${done[$id]}" ] && continue
    grep -qx "$id" $PUSH/filed.txt $PUSH/lost.txt 2>/dev/null && { done[$id]=1; continue; }
    c=$(curl -s -o /dev/null --max-time 15 -w '%{http_code}' "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/$id.lean?t=$(date +%s)")
    if [ "$c" = 200 ]; then
      echo "STMT-MERGED $id (statement PR #$spr) $(date -u +%H:%M:%S)"
      done[$id]=1
      bash $PUSH/file_single.sh "$id" 2>&1 | grep -E '^(FILED|SKIP|WARN|PUSH|DISPATCH|WORKTREE)' | sed 's/^/  /'
    fi
    sleep 1
  done < $PUSH/stmt_waits.txt
  sleep 40
done
