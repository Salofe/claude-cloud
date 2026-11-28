#!/bin/bash
# coverage.sh [RUNDIR] -- summarize which y-ranges have been scanned (from the *.log files of pent396v3).
R=${1:-/root/oma/.oma/scratch-c396/run}
echo "# Coverage of the pentagonal search (K=18), generated $(date -u +%FT%TZ)"
echo "# y-line: s = 2y+1, n = (s^2-1)/24 + c, c in {0,1,2}. Lines: prefix, status, y range, witnesses"
for f in "$R"/*.log; do p=$(basename "$f" .log)
  d=$(grep '^DONE' "$f" | tail -n 1)
  if [ -n "$d" ]; then echo "$p finished $(echo "$d" | sed 's/.*y=\(\[[0-9,]*)\).*wit=\([0-9]*\).*/\1 wit=\2/')"
  else l=$(tail -n 1 "$f"); echo "$p running  $(echo "$l" | sed 's/.*from=\([0-9]*\) y=\([0-9]*\).*wit=\([0-9]*\).*/[\1,\2) wit=\3 (in progress)/')"; fi
done
echo "# earlier runs (logged, see c396-tools/early-log-*.txt): y in [340000000, 8214619264) wit=0 ; [9313208320, 15636385024) wit=0 ; [90000000000, 97061160192) wit=0"
if [ -s /home/user/claude-cloud/lefttosolve/event142/creative/WITNESS-c396.txt ]; then echo "# WITNESS FILE IS NOT EMPTY:"; cat /home/user/claude-cloud/lefttosolve/event142/creative/WITNESS-c396.txt; fi
