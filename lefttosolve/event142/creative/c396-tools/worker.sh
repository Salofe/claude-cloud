#!/bin/bash
# worker.sh NAME:START:END [NAME:START:END ...]   run the listed y-ranges one after another (resumable)
cd "$(dirname "$0")"
export WITFILE=/home/user/claude-cloud/lefttosolve/event142/creative/WITNESS-c396.txt
export WITFILE2=/root/oma/.oma/scratch-c396/WITNESS-c396.txt
for job in "$@"; do IFS=: read name a b <<< "$job"; lg=16; if [ "$a" -gt 2000000000000 ]; then lg=19; fi
  nice -n 15 ./pent396_v5r $a $b ./$name 18 0 7 $lg >> $name.out 2>> $name.err
done
