#!/bin/bash
# compile core in scratch (decides replaced by sorry unless $1 = full)
export PATH=$HOME/.elan/bin:$PATH
G=/home/user/claude-cloud/lefttosolve/moonshots/upn-classification/gen9
F=/root/oma/.oma/formal-conjectures/scratch_upy1.lean
if [ "$1" = full ]; then python3 -I $G/mk.py X ne9 $F; else python3 -I $G/mk.py X ne9 $F --nodecide; fi
sed -i '1s/.*/import FormalConjectures.ErdosProblems.«1052»/' $F
sed -i '/^theorem OMA.solution/,$d' $F
cat $G/extra.lean >> $F 2>/dev/null
cd /root/oma/.oma/formal-conjectures
pkill -STOP -f pent396_v6o
S=$(date +%s)
timeout 1700 lake env lean $F 2>&1 | grep -v "^Note\|linter\|Hint\|warning\|^$\|binding can be\|\[apply\]" | head -${2:-60}
echo "secs=$(( $(date +%s)-S ))"
pkill -CONT -f pent396_v6o
