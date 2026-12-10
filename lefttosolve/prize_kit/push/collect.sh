#!/bin/bash
# collect.sh: pull finished pairs from helper branches into the local stage dir; print the ids ready to file.
set -u
PUSH=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/push
REC=/home/user/claude-cloud
touch $PUSH/filed.txt
mkdir -p $PUSH/stage
for h in 1 2 3 4 5 6 7 8 9 10 11 6c1 6c2 6c3 fable; do
  b=claude/oma-pairs-h$h; [ $h = fable ] && b=claude/oma-fable
  git -C $REC fetch -q origin "+refs/heads/$b:refs/remotes/origin/$b" 2>/dev/null || continue
  for d in $(git -C $REC ls-tree -d --name-only "origin/$b" pairs/ 2>/dev/null); do
    id=${d#pairs/}
    [ -d $PUSH/stage/$id ] && continue
    git -C $REC cat-file -e "origin/$b:pairs/$id/proof.lean" 2>/dev/null || continue
    mkdir -p $PUSH/stage/$id
    git -C $REC show "origin/$b:pairs/$id/statement.lean" > $PUSH/stage/$id/statement.lean 2>/dev/null || rm -f $PUSH/stage/$id/statement.lean
    git -C $REC show "origin/$b:pairs/$id/proof.lean" > $PUSH/stage/$id/proof.lean
    git -C $REC show "origin/$b:pairs/$id/meta.json" > $PUSH/stage/$id/meta.json 2>/dev/null
    git -C $REC show "origin/$b:pairs/$id/rival_statement.lean" > $PUSH/stage/$id/rival_statement.lean 2>/dev/null || rm -f $PUSH/stage/$id/rival_statement.lean
    echo "h$h" > $PUSH/stage/$id/from
  done
done
for d in $PUSH/stage/*/; do
  id=$(basename $d)
  [ -f $d/proof.lean ] || continue
  grep -qx "$id" $PUSH/filed.txt && continue
  grep -qx "$id" $PUSH/lost.txt 2>/dev/null && continue
  grep -qx "$id" $PUSH/held.txt 2>/dev/null && continue
  grep -q "^$id " $PUSH/stmt_waits.txt 2>/dev/null && continue
  # proof of a RIVAL's pending statement: enroll in the merge watcher instead of filing now
  if [ ! -f $d/statement.lean ] && [ -f $d/meta.json ]; then
    spr=$(python3 -I -c "import json,re,sys;m=json.load(open(sys.argv[1]));t=json.dumps(m);k=str(m.get('kind',''))+' '+str(m.get('verdict_statement',''));r=re.search(r'#?(\d{5,7})',str(m.get('statement_pr','')) or str(m.get('verdict_statement','')));print('' if 'FORMALIZATION-GAP' in t.upper() or not r or not (m.get('statement_on_main') is False or re.search('RIVAL|not ours|pending',k,re.I) or (m.get('statement_pr') and sys.argv[2]=='0')) else r.group(1))" $d/meta.json $(grep -qxF statements/$id.lean $PUSH/.tree5_prev 2>/dev/null && echo 1 || echo 0) 2>/dev/null)
    if [ -n "$spr" ]; then echo "$id $spr" >> $PUSH/stmt_waits.txt; echo "ENROLLED $id $spr" >&2; continue; fi
  fi
  [ -f $d/statement.lean ] && echo "$id" || echo "S:$id"
done
