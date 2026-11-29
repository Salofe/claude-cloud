#!/bin/bash
# handover.sh <rid> : build, check, overlap, copy, READY marker
G=/home/user/claude-cloud/lefttosolve/moonshots/upn-classification/gen9
PB=/home/user/claude-cloud/lefttosolve/event142/prebuilt
R=$1
if grep -q "card ≠ 9" $PB/$R.lean; then K=ne9; else K=r89; fi
python3 -I $G/mk.py $R $K /root/oma/proofs/$R.H1.lean
OUT=$(bash $G/check.sh proofs/$R.H1.lean $R.H1 2>&1)
echo "$OUT" | grep -E "^lint|^accepted|^rejected" 
SECS=$(echo "$OUT" | grep -o "secs=[0-9]*" | cut -d= -f2)
python3 -I /home/user/claude-cloud/lefttosolve/prize_kit/overlap_check.py /root/oma/proofs/$R.H1.lean > /tmp/claude-0/-home-user-claude-cloud/4f778c91-3c22-566e-a5d1-dc6957726f84/scratchpad/seven/ov_$R.txt 2>&1; OV=$?
echo "kind=$K overlap_exit=$OV"; tail -3 /tmp/claude-0/-home-user-claude-cloud/4f778c91-3c22-566e-a5d1-dc6957726f84/scratchpad/seven/ov_$R.txt
V=/tmp/claude-0/-home-user-claude-cloud/4f778c91-3c22-566e-a5d1-dc6957726f84/scratchpad/seven/verdict_$R.H1.json
VER=$(python3 -I -c "import json,sys; print(json.load(open(sys.argv[1])).get('verdict'))" $V)
if [ "$VER" = accepted ]; then
  cp /root/oma/proofs/$R.H1.lean $PB/$R.H1.lean
  H=$(git hash-object $PB/$R.lean)
  echo "$R.H1 accepted ${SECS}s reduction-blob $H" > $PB/READY-$R.H1.txt
  echo "READY written: $(cat $PB/READY-$R.H1.txt)"
fi
