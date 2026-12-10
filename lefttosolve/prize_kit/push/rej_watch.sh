#!/bin/bash
# rej_watch.sh: ids whose only rival proof PRs were opened before the statement merged (filed-early). Every 90 s, check
# whether those rival PRs are still open (GitHub search); once none is open, run the normal desk-gated file_single.sh.
PUSH=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/push
L=$PUSH/rej_watch.txt   # lines: <id> <rival pr numbers comma-separated>
while true; do
  [ -s $L ] || { echo "REJ-WATCH empty, exiting"; exit 0; }
  while read -r id prs; do
    [ -z "$id" ] && continue
    grep -qx "$id" $PUSH/filed.txt && { sed -i "/^$id /d" $L; continue; }
    open=$(cd /tmp && gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open in:title $id" --jq '.items[]|select(.user.login!="Salofe")|.number' 2>/dev/null) || { sleep 3; continue; }
    still=""; for p in ${prs//,/ }; do grep -qx "$p" <<<"$open" && still="$still #$p"; done
    if [ -z "$still" ]; then
      echo "RIVAL-CLOSED $id (was ${prs}) $(date -u +%H:%M:%S); filing via file_single.sh"
      (cd $PUSH && bash file_single.sh $id 2>&1 | grep -E 'FILED|SKIP|FAIL|WARN' | sed 's/^/  /')
      sed -i "/^$id /d" $L
    fi
    sleep 3
  done < <(cat $L)
  sleep 90
done
