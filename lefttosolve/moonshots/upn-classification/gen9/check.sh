#!/bin/bash
# usage: check.sh <relpath under /root/oma, e.g. reductions/X.lean or proofs/X.lean> <tag>
export PATH=$HOME/.elan/bin:$PATH
F=$1; TAG=$2
V=/tmp/claude-0/-home-user-claude-cloud/4f778c91-3c22-566e-a5d1-dc6957726f84/scratchpad/seven/verdict_$TAG.json
rm -f $V
cd /root/oma
pkill -STOP -f pent396_v6o
python3 -I tools/lint.py $F data/catalog.json; L=$?
S=$(date +%s)
if [ $L = 0 ]; then bash tools/check.sh $F $V > /dev/null 2>&1; fi
E=$(date +%s)
pkill -CONT -f pent396_v6o
echo "lint=$L secs=$((E-S))"
python3 -I -c "import json,sys; d=json.load(open(sys.argv[1])); print(d.get('verdict'), d.get('reason')); print({k:v for k,v in d.items() if k not in ('log',)}); print(d.get('log','')[-3000:] if d.get('verdict')!='accepted' else '')" $V
