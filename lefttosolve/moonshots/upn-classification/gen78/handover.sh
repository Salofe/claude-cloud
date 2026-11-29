#!/bin/bash
# usage: handover.sh <step id> <seconds>
SID=$1; T=$2
V=/tmp/claude-0/-home-user-claude-cloud/4f778c91-3c22-566e-a5d1-dc6957726f84/scratchpad/seven/verdict_$SID.json
PB=/home/user/claude-cloud/lefttosolve/event142/prebuilt
python3 -I -c "import json,sys; d=json.load(open(sys.argv[1])); assert d.get('verdict')=='accepted', d.get('verdict')" $V || exit 1
cp /root/oma/proofs/$SID.lean $PB/$SID.lean
echo "$SID accepted $T" > $PB/READY-$SID.txt
cat $PB/READY-$SID.txt
python3 -I /home/user/claude-cloud/lefttosolve/prize_kit/overlap_check.py $PB/$SID.lean > /tmp/claude-0/-home-user-claude-cloud/4f778c91-3c22-566e-a5d1-dc6957726f84/scratchpad/seven/gen/ov_$SID.txt; echo "overlap exit $?"; tail -2 /tmp/claude-0/-home-user-claude-cloud/4f778c91-3c22-566e-a5d1-dc6957726f84/scratchpad/seven/gen/ov_$SID.txt
