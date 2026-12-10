#!/bin/bash
export PATH=$HOME/.elan/bin:$PATH
SID=$1
V=/tmp/claude-0/-home-user-claude-cloud/4f778c91-3c22-566e-a5d1-dc6957726f84/scratchpad/seven/verdict_$SID.json
rm -f $V
cd /root/oma
pkill -STOP -f pent396_v6o
python3 -I tools/lint.py proofs/$SID.lean data/catalog.json > /dev/null; L=$?
S=$(date +%s)
if [ $L = 0 ]; then bash tools/check.sh proofs/$SID.lean $V > /dev/null 2>&1; fi
E=$(date +%s)
pkill -CONT -f pent396_v6o
echo "lint=$L secs=$((E-S))"
python3 -I -c "import json,sys; d=json.load(open(sys.argv[1])); print(d.get('verdict'), d.get('reason')); print(d.get('log','')[-3000:] if d.get('verdict')!='accepted' else '')" $V
