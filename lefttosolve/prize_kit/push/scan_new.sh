#!/bin/bash
# scan_new.sh: every 10 min, find NEW rival statement-only targets in open upstream PRs:
#  - single PRs titled "statement: <id>" / "Statement: <id>"
#  - [batch] PRs adding statements/<id>.lean without proofs/<id>.lean in the same PR
# Emits "NEWSTMT <id> #<pr> <author>" once per id (seen list in scan_seen.txt). Skips ids proved on main,
# flagged in open_review, or already in stmt_waits/filed/lost.
S=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad
PUSH=$S/push; R=$S/scanrepo
SEEN=$PUSH/scan_seen.txt; touch $SEEN
last=${1:-$(date -u -d '-20 min' +%Y-%m-%dT%H:%M:%SZ)}
n=0
while true; do
  now=$(date -u +%Y-%m-%dT%H:%M:%SZ)
  # refresh main tree every ~30 min
  if [ $((n % 3)) = 0 ]; then timeout 300 git -C $R fetch -q --filter=blob:none --depth 1 origin +main:refs/main/head 2>/dev/null; fi
  n=$((n+1))
  for q in 'statement in:title' 'batch in:title'; do
    gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open created:>=$last $q" -f per_page=100 \
      --jq '.items[]|select(.user.login!="Salofe")|"\(.number)\t\(.user.login)\t\(.title)"' 2>/dev/null
    sleep 3
  done | sort -u > $PUSH/scan_batch.tmp
  while IFS=$'\t' read -r num who title; do
    [ -z "$num" ] && continue
    ids=""
    if echo "$title" | grep -qiE '^statement:? '; then
      ids=$(echo "$title" | sed -E 's/^[Ss]tatement:? +//; s/ .*//')
    elif echo "$title" | grep -q '^\[batch\]'; then
      timeout 120 git -C $R fetch -q --filter=blob:none --depth 1 origin +pull/$num/head:refs/pr/$num 2>/dev/null || continue
      added=$(git -C $R diff --name-status refs/main/head refs/pr/$num 2>/dev/null | awk '$1=="A"{print $2}')
      st=$(echo "$added" | sed -n 's#^statements/\(.*\)\.lean$#\1#p')
      for id in $st; do echo "$added" | grep -qx "proofs/$id.lean" || ids="$ids $id"; done
    fi
    for id in $ids; do
      grep -qx "$id" $SEEN && continue
      echo "$id" >> $SEEN
      git -C $R ls-tree --name-only refs/main/head "proofs/$id.lean" 2>/dev/null | grep -q . && continue
      grep -qx "$id" $PUSH/flagged.txt && { echo "FLAGGED-SKIP $id #$num" >&2; continue; }
      grep -q "^$id " $PUSH/stmt_waits.txt && continue
      grep -qx "$id" $PUSH/filed.txt $PUSH/lost.txt 2>/dev/null && continue
      echo "NEWSTMT $id #$num $who"
    done
  done < $PUSH/scan_batch.tmp
  last=$now
  sleep 600
done
