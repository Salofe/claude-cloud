#!/bin/bash
# oldopen.sh: list open upstream PRs created 29 Nov - 2 Dec (non-"proof" titles) in 1-hour windows (splitting to 20 min
# when a window has >1000). Output: number \t login \t created \t title  -> $OUT
OUT=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/push/oldopen.tsv
: > $OUT
Q='repo:lefttosolve2/open-math-agents is:pr is:open -in:title proof'
fetchw() { # a b
  local pg o
  for pg in $(seq 1 10); do
    o=$(cd /tmp && gh api -X GET search/issues -f q="$Q created:$1..$2" -f per_page=100 -f page=$pg --jq '.items[]|"\(.number)\t\(.user.login)\t\(.created_at)\t\(.title)"' 2>/dev/null)
    [ -z "$o" ] && break
    echo "$o" >> $OUT; sleep 3.5
    [ $(wc -l <<<"$o") -lt 100 ] && break
  done
}
t=$(date -u -d '2026-11-29T00:00:00Z' +%s); end=$(date -u -d '2026-12-02T00:00:00Z' +%s)
while [ $t -lt $end ]; do
  a=$(date -u -d @$t +%Y-%m-%dT%H:%M:%SZ); b=$(date -u -d @$((t+3600)) +%Y-%m-%dT%H:%M:%SZ)
  n=$(cd /tmp && gh api -X GET search/issues -f q="$Q created:$a..$b" -f per_page=1 --jq .total_count 2>/dev/null); sleep 3.5
  if [ "${n:-0}" -gt 950 ]; then
    for s in 0 1200 2400; do fetchw $(date -u -d @$((t+s)) +%Y-%m-%dT%H:%M:%SZ) $(date -u -d @$((t+s+1200)) +%Y-%m-%dT%H:%M:%SZ); done
  elif [ "${n:-0}" -gt 0 ]; then fetchw $a $b; fi
  t=$((t+3600))
done
sort -u -o $OUT $OUT
echo "DONE $(wc -l < $OUT)"
