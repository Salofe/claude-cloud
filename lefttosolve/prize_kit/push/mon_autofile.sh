#!/bin/bash
# mon_autofile.sh: every 45 s pull helper branches (collect.sh); print READY when the unfiled set changes; auto-file
# proof-only items whose meta says statement_on_main true (no BACKUP note) with file_fast.sh (all gates inside).
PUSH=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/push
FL=/home/user/claude-cloud/lefttosolve/push/flagged_skip.txt
last=""
while true; do
  r=$(bash $PUSH/collect.sh 2>/dev/null | while read -r x; do i=${x#S:}; grep -qx "$i" $FL 2>/dev/null && { echo "$i" >> $PUSH/lost.txt; continue; }; echo "$x"; done | sort | tr '\n' ' ')
  if [ -n "$r" ] && [ "$r" != "$last" ]; then echo "READY $(wc -w <<<"$r") unfiled: $r"; last="$r"; fi
  for x in $r; do
    case $x in S:*) ;; *) continue;; esac
    id=${x#S:}; m=$PUSH/stage/$id/meta.json
    [ -f $m ] || continue
    grep -qx "$id" $PUSH/autotried.txt 2>/dev/null && continue
    ok=$(python3 -I -c "import json,sys;m=json.load(open(sys.argv[1]));t=json.dumps(m).upper();print(1 if m.get('statement_on_main') is True and 'BACKUP' not in t and 'FORMALIZATION-GAP' not in t else 0)" $m 2>/dev/null)
    [ "$ok" = 1 ] || continue
    # disproofs of on-main statements need a skeptical review before filing (genuine vs formalization gap)
    dis=$(python3 -I -c "import json,sys;m=json.load(open(sys.argv[1]));import os;t=json.dumps(m).upper();pf=os.path.join(os.path.dirname(sys.argv[1]),'proof.lean');d=os.path.exists(pf) and 'OMA.disproof' in open(pf).read();print(1 if d and 'REVIEWED-OK' not in t else 0)" $m 2>/dev/null)
    if [ "$dis" = 1 ]; then grep -qx "$id" $PUSH/reviewreq.txt 2>/dev/null || { echo "$id" >> $PUSH/reviewreq.txt; echo "REVIEW $id (disproof staged; needs skeptical review, then add REVIEWED-OK to meta notes)"; }; continue; fi
    echo "$id" >> $PUSH/autotried.txt
    echo "AUTOFILE $id $(date -u +%H:%M:%S)"
    timeout 600 bash $PUSH/file_fast.sh "$id" 2>&1 | grep -E 'FILED|SKIP|FAIL|fail|409|rival' | head -4 | sed 's/^/  /'
  done
  sleep 45
done
