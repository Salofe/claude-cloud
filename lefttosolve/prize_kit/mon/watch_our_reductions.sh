#!/usr/bin/env bash
# Backup watcher for the merge of OUR event reductions and the re-run of our proof pull requests.
# Prints one line per event (for the Monitor tool):
#   MERGED <reduction id> (PR <n>) seen <time>; proof PR <m> head <sha7>
#   RERUN  proof PR <m> head changed <s> s after merge of <reduction id>
#   STALE  proof PR <m> head UNCHANGED <s> s after merge of <reduction id>   -> tell the filing session at once
# State lives in $STATE so that re-arming the monitor does not repeat old events.
# Usage: watch_our_reductions.sh [poll seconds, default 30]
POLL=${1:-30}
SCR=/tmp/claude-0/-home-user-claude-cloud/4f778c91-3c22-566e-a5d1-dc6957726f84/scratchpad
W=$SCR/mergewatch.git
STATE=$SCR/mergewatch.state
mkdir -p "$STATE"
if [ ! -d "$W" ]; then
  git init -q --bare "$W" && git -C "$W" remote add origin https://github.com/GuillaumeBAUD-coder/open-math-agents
  git -C "$W" config gc.auto 0
fi
# reduction PR | reduction id | proof PR (0 = none)
MAP="40138|Erdos396.erdos_396.R3|40272
40713|Erdos1052.erdos_1052.R3|41143
40718|Erdos643.erdos_643.parts.ii.R3|41142
40809|Erdos396.erdos_396.R1.H2.R3|41144
41293|Erdos101.erdos_101.R2.H1.R3|41424
41297|Erdos101.erdos_101.R1.H2.R2|41646
42012|Erdos101.erdos_101.R1.H2.R3|42200
43245|Erdos101.erdos_101.R1.H2.R1.H1.R3|43258
43447|Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R3|43521
43705|Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R3.H1.R2|0
45050|Erdos1052.erdos_1052.R3.H2.R1|45053
45067|Erdos1052.erdos_1052.R3.H2.R2|45069
45237|Erdos396.erdos_396.R1.H2.R3.H2.R1|45321
45236|Erdos396.erdos_396.R1.H2.R3.H2.R2|45326
44875|Erdos396.erdos_396.R1.H2.R2.H2.R1|44876
45186|Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R2.H1.R2|45203"
REFS=$(echo "$MAP" | awk -F'|' '$3!="0"{printf "refs/pull/%s/head ", $3}')
fails=0
while true; do
  now=$(date +%s)
  if git -C "$W" fetch -q --depth 1 --filter=blob:none origin +main:refs/w/main 2>"$STATE/fetch.err"; then
    fails=0
    names=$(git -C "$W" ls-tree --name-only refs/w/main reductions/ 2>/dev/null)
    heads=$(git -C "$W" ls-remote origin $REFS 2>/dev/null)
    echo "$MAP" | while IFS='|' read -r rpr rid ppr; do
      head=$(echo "$heads" | awk -v r="refs/pull/$ppr/head" '$2==r{print substr($1,1,7)}')
      if echo "$names" | grep -qxF "reductions/$rid.lean"; then
        if [ ! -e "$STATE/$rpr.merged" ]; then
          pre=$(cat "$STATE/$rpr.head" 2>/dev/null); [ -z "$pre" ] && pre=$head
          echo "$now $pre" > "$STATE/$rpr.merged"
          echo "MERGED $rid (PR $rpr) seen $(date -u +%H:%M:%S); proof PR $ppr head ${pre:-none}"
        fi
        if [ "$ppr" != "0" ] && [ ! -e "$STATE/$rpr.done" ]; then
          read -r t0 pre < "$STATE/$rpr.merged"
          age=$((now - t0))
          if [ -n "$head" ] && [ "$head" != "$pre" ]; then
            echo "RERUN proof PR $ppr head changed ${age} s after merge of $rid"; : > "$STATE/$rpr.done"
          elif [ "$age" -ge 120 ] && [ ! -e "$STATE/$rpr.stale" ]; then
            echo "STALE proof PR $ppr head UNCHANGED ${age} s after merge of $rid"; : > "$STATE/$rpr.stale"
          fi
        fi
      else
        [ -n "$head" ] && echo "$head" > "$STATE/$rpr.head"
      fi
    done
  else
    fails=$((fails + 1))
    [ $((fails % 10)) -eq 5 ] && echo "WATCHER-FETCH-FAILING $fails times: $(tail -1 "$STATE/fetch.err" | cut -c1-100)"
  fi
  sleep "$POLL"
done
