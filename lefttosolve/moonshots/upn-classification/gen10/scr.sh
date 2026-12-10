#!/bin/bash
# usage: scr.sh <body.lean> [name]  -- compiles header + body in the pinned FC checkout
export PATH=$HOME/.elan/bin:$PATH
B=$1; N=${2:-scratch_ten}
F=/root/oma/.oma/formal-conjectures/$N.lean
printf 'import FormalConjectures.ErdosProblems.\xc2\xab1052\xc2\xbb\nimport Mathlib\n' > $F
cat $B >> $F
cd /root/oma/.oma/formal-conjectures
S=$(date +%s.%N)
timeout 1700 nice -n 5 lake env lean $F 2>&1 | grep -v "^Note\|linter\|Hint\|^$\|binding can be\|\[apply\]" | head -${3:-80}
echo "secs=$(echo "$(date +%s.%N) - $S" | bc)"
