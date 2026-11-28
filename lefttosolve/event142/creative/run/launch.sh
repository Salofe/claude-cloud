#!/bin/bash
# launch.sh NPROC START STEP NCHUNKS [BINARY]  -- run NPROC worker processes over chunks of the y line.
# Chunk k is y in [START + k*STEP, START + (k+1)*STEP); worker w takes the chunks k = w mod NPROC, in order.
# Everything is resumable: re-running the same command continues from the checkpoints (files L<k>.ckpt).
# Witnesses are appended to L<k>.wit and printed to L<k>.out (line starting with WITNESS).  Stop: pkill -f pent396
# Example for a 16-thread desktop (y from 2e11 upward, 2e10 per chunk):   ./launch.sh 16 200000000000 20000000000 4000
cd "$(dirname "$0")"
NPROC=$1; START=$2; STEP=$3; NCH=$4; BIN=${5:-./pent396_v3}
for ((w=0;w<NPROC;w++)); do
  ( for ((k=w;k<NCH;k+=NPROC)); do a=$((START+k*STEP)); b=$((a+STEP)); lg=16; if [ $a -gt 2000000000000 ]; then lg=19; fi
      nice -n 15 $BIN $a $b ./L$k 18 0 7 $lg >> L$k.out 2>> L$k.err; done ) &
done
wait
