#!/bin/bash
# leanrun.sh <file.lean> [max_anon_MB=5000] [timeout_s=1500]
# Runs `lake env lean <file>` in the pinned checkout and kills it if its anonymous memory exceeds the limit
# (the container has one shared 16 GB memory cgroup: an out-of-memory kill takes other agents' Lean down too).
export PATH=$HOME/.elan/bin:$PATH
F=$(readlink -f "$1"); LIM=${2:-5000}; TMO=${3:-1500}
cd /root/oma/.oma/formal-conjectures || exit 2
S=$(date +%s)
timeout "$TMO" nice -n 5 lake env lean "$F" &
PID=$!
while kill -0 $PID 2>/dev/null; do
  for c in $(pgrep -f "lean $F" 2>/dev/null) $(pgrep -P $PID 2>/dev/null); do
    for cc in $c $(pgrep -P $c 2>/dev/null); do
      R=$(awk '/^RssAnon:/{print $2}' /proc/$cc/status 2>/dev/null)
      if [ -n "$R" ] && [ "$R" -gt $((LIM*1024)) ]; then
        kill -9 $cc 2>/dev/null; echo "LEANRUN: KILLED pid $cc, anonymous memory $((R/1024)) MB > limit $LIM MB (chunk the kernel computation)"
      fi
    done
  done
  sleep 1
done
wait $PID; RC=$?
echo "LEANRUN: rc=$RC secs=$(( $(date +%s)-S ))"
exit $RC
