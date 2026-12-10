#!/bin/bash
# helper.sh INDEX [start|status|stop]
# Runs the K=18 pentagonal search for Erdos 396 (pent396.c, v6) on a helper machine, one process per core, nice 15.
# Helper INDEX (1, 2, 3, ...) owns the y-range [INDEX*1e13, (INDEX+1)*1e13), cut into chunks of 2e10.
# The lead machine scans below 1e13, so ranges never overlap. Everything is resumable: `start` is idempotent and
# continues from the checkpoints (files L<k>.ckpt) after a restart of the machine.
#   start   compile if needed and start the workers in the background (detached); prints the process count
#   status  one line: processes, chunks finished, y scanned so far, witnesses; then any WITNESS lines
#   stop    stop the workers of this helper
set -u
IDX=${1:?usage: helper.sh INDEX [start|status|stop]}
CMD=${2:-start}
SRC="$(cd "$(dirname "$0")/.." && pwd)"
R="$HOME/c396-helper-$IDX"
START=$((IDX*10000000000000)); STEP=20000000000; NCH=500
mkdir -p "$R"
case "$CMD" in
  start)
    if pgrep -f "$R/pent396h" > /dev/null; then echo "already running: $(pgrep -fc "$R/pent396h") search processes"; exit 0; fi
    if [ ! -x "$R/pent396h" ]; then gcc -O3 -march=native -o "$R/pent396h" "$SRC/pent396.c" -lm || { echo "COMPILE FAILED"; exit 1; }; fi
    cat > "$R/hworker.sh" <<'EOW'
#!/bin/bash
# hworker.sh W NPROC START STEP NCH : worker W scans chunks k = W, W+NPROC, ... (resumable; finished chunks are skipped)
cd "$(dirname "$0")"
export WITFILE="$PWD/WITNESS.txt"
W=$1; NP=$2; START=$3; STEP=$4; NCH=$5
for ((k=W;k<NCH;k+=NP)); do
  [ -e "L$k.done" ] && continue
  a=$((START+k*STEP)); b=$((a+STEP))
  nice -n 15 "$PWD/pent396h" $a $b ./L$k 18 0 7 19 >> L$k.out 2>> L$k.err && touch "L$k.done"
done
EOW
    chmod +x "$R/hworker.sh"
    NP=$(nproc)
    for ((w=0;w<NP;w++)); do (cd "$R" && setsid nohup "$R/hworker.sh" $w $NP $START $STEP $NCH > hw$w.out 2>&1 &); done
    sleep 3
    echo "started: $(pgrep -fc "$R/pent396h") search processes on $(nproc) cores, range y in [$START, $((START+STEP*NCH))), dir $R"
    ;;
  status)
    cd "$R" || exit 1
    done_n=$(ls L*.done 2>/dev/null | wc -l)
    part=0
    for f in L*.ckpt; do [ -e "$f" ] || continue; k=${f#L}; k=${k%.ckpt}; [ -e "L$k.done" ] && continue
      y=$(cat "$f" 2>/dev/null); a=$((START+k*STEP)); [ -n "$y" ] && [ "$y" -gt "$a" ] 2>/dev/null && part=$((part+y-a)); done
    wit=$(cat L*.wit WITNESS.txt 2>/dev/null | grep -c WITNESS)
    echo "STATUS helper=$IDX procs=$(pgrep -fc "$R/pent396h") chunks_done=$done_n y_scanned=$((done_n*STEP+part)) witness_lines=$wit at $(date -u +%H:%M:%S)"
    cat L*.wit WITNESS.txt 2>/dev/null | grep WITNESS | sort -u | head -5
    grep -h "WITNESS\|UNRESOLVED" L*.err 2>/dev/null | sort -u | head -5
    ;;
  stop)
    pkill -f "$R/hworker.sh"; sleep 1; pkill -f "$R/pent396h"; sleep 1
    echo "stopped; remaining processes: $(pgrep -fc "$R/pent396h")"
    ;;
  *) echo "usage: helper.sh INDEX [start|status|stop]"; exit 1;;
esac
