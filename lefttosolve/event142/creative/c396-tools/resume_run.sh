#!/bin/bash
# resume_run.sh -- (re)start the two background workers of the K=18 pentagonal search on this machine.
# Safe to call at any time: does nothing if workers are already running; finished ranges are skipped via checkpoints.
# Stop the search with:  pkill -f worker.sh ; pkill -f pent396_v6o
R=/root/oma/.oma/scratch-c396/run
SRC=/home/user/claude-cloud/lefttosolve/event142/creative
mkdir -p $R
if pgrep -f "worker.sh A2" > /dev/null || pgrep -f pent396_v6o > /dev/null; then echo "workers already running"; exit 0; fi
if [ ! -x $R/pent396_v6o ]; then gcc -O3 -march=native -o $R/pent396_v6o $SRC/pent396.c -lm || exit 1; fi
cp $SRC/c396-tools/worker.sh $R/worker.sh; chmod +x $R/worker.sh
J1="A2:15636385024:90000000000"; J2="B2:97061160192:180000000000"
for k in $(seq 0 199); do a=$((180000000000 + k*40000000000)); b=$((a+40000000000))
  if [ $((k%2)) -eq 0 ]; then J1="$J1 C$k:$a:$b"; else J2="$J2 C$k:$a:$b"; fi; done
cd $R; (nohup ./worker.sh $J1 > w1.out 2>&1 &); (nohup ./worker.sh $J2 > w2.out 2>&1 &)
sleep 1; pgrep -fa pent396_v6o
