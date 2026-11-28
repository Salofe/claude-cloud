#!/bin/bash
# chain.sh NAME START STEP COUNT [WAITPID] : run consecutive chunks [START+i*STEP, START+(i+1)*STEP) one after another.
# Each chunk is resumable (prefix NAME_i, checkpoint file NAME_i.ckpt). Safe to re-run: finished chunks return at once.
cd "$(dirname "$0")"
NAME=$1; START=$2; STEP=$3; COUNT=$4; WAITPID=$5
if [ -n "$WAITPID" ]; then while kill -0 "$WAITPID" 2>/dev/null; do sleep 5; done; fi
for ((i=0;i<COUNT;i++)); do
  a=$((START+i*STEP)); b=$((a+STEP))
  nice -n 15 ./pent396_v2 $a $b ./${NAME}_$i 18 0 >> ${NAME}_$i.out 2>> ${NAME}_$i.err
done
