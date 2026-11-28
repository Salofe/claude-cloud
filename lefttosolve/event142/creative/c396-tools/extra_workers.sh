#!/bin/bash
# extra_workers.sh -- start two MORE background workers of the K=18 pentagonal search on this machine
# (in addition to resume_run.sh), on y-ranges disjoint from resume_run.sh (which ends at 8.18e12) and from the
# range reserved for a desktop run (1e13 .. 6e13). Idempotent: does nothing if the extra workers are running;
# finished or partly done chunks resume from their checkpoints. Stop: pkill -f "worker19.sh" ; pkill -f pent396_v6o
R=/root/oma/.oma/scratch-c396/run
SRC=/home/user/claude-cloud/lefttosolve/event142/creative
mkdir -p $R
if pgrep -f "worker19.sh" > /dev/null; then echo "extra workers already running"; exit 0; fi
if [ ! -x $R/pent396_v6o ]; then gcc -O3 -march=native -o $R/pent396_v6o $SRC/pent396.c -lm || exit 1; fi
cat > $R/worker19.sh <<'EOW'
#!/bin/bash
# worker19.sh NAME:START:END ...   like worker.sh, with segment size 2^19 (for y above 2e12)
cd "$(dirname "$0")"
export WITFILE=/home/user/claude-cloud/lefttosolve/event142/creative/WITNESS-c396.txt
export WITFILE2=/root/oma/.oma/scratch-c396/WITNESS-c396.txt
for job in "$@"; do IFS=: read name a b <<< "$job"
  nice -n 15 ./pent396_v6o $a $b ./$name 18 0 7 19 >> $name.out 2>> $name.err
done
EOW
chmod +x $R/worker19.sh
J1=""; J2=""
for k in $(seq 0 39); do a=$((8200000000000 + k*40000000000)); b=$((a+40000000000))
  if [ $((k%2)) -eq 0 ]; then J1="$J1 D$k:$a:$b"; else J2="$J2 D$k:$a:$b"; fi; done
cd $R; (nohup ./worker19.sh $J1 > w3.out 2>&1 &); (nohup ./worker19.sh $J2 > w4.out 2>&1 &)
sleep 1; pgrep -fa pent396_v6o
