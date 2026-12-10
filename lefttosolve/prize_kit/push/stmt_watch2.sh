#!/bin/bash
# stmt_watch2.sh: low-latency merge watcher for staged proofs waiting on a statement (stmt_waits.txt: "<id> <statementPR>").
# Every ~20 s: one GitHub search for PRs merged in the last 4 min; an entry fires when its statement PR number merged or a
# merged PR is titled with the id ("<id>" / "statement: <id>" / a [batch] whose number we track). Each cycle also raw-checks
# 4 waiting ids in rotation (catches merges through untracked PRs). Fired ids run file_fast.sh in the background.
PUSH=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/push
RAW=https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main
declare -A fired
rot=0
fire() { # id reason
  [ -n "${fired[$1]}" ] && return; fired[$1]=1
  echo "STMT-MERGED $1 ($2) $(date -u +%H:%M:%S)"
  (bash $PUSH/file_fast.sh "$1" 2>&1 | grep -E '^(FILED|SKIP|FAIL|INFO)' | sed 's/^/  /') &
}
while true; do
  mapfile -t W < <(awk 'NF>=2' $PUSH/stmt_waits.txt | while read -r id spr; do grep -qx "$id" $PUSH/filed.txt $PUSH/lost.txt 2>/dev/null || echo "$id $spr"; done)
  since=$(date -u -d '-4 min' +%Y-%m-%dT%H:%M:%SZ)
  m=$(cd /tmp && gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:merged merged:>=$since" -f per_page=100 \
      --jq '.items[]|"\(.number)\t\(.title)"' 2>/dev/null)
  if [ -n "$m" ]; then
    nums=$(cut -f1 <<<"$m"); titles=$(cut -f2 <<<"$m" | sed -E 's/^[Ss]tatement:? +//' | tr 'A-Z' 'a-z')
    for e in "${W[@]}"; do
      id=${e%% *}; spr=${e##* }
      grep -qx "$spr" <<<"$nums" && { fire "$id" "statement PR #$spr merged"; continue; }
      grep -qxF "$id" <<<"$titles" && fire "$id" "a PR titled $id merged"
    done
  fi
  n=${#W[@]}
  if [ $n -gt 0 ]; then
    for k in 0 1 2 3; do
      e=${W[$(( (rot + k) % n ))]}; id=${e%% *}
      [ -n "${fired[$id]}" ] && continue
      c=$(curl -s -o /dev/null --max-time 15 -w '%{http_code}' "$RAW/statements/$id.lean?t=$(date +%s%N)")
      [ "$c" = 200 ] && fire "$id" "statement found on main (raw)"
      sleep 1.5
    done
    rot=$(( (rot + 4) % n ))
  fi
  sleep 12
done
