#!/bin/bash
# freshfree.sh: every 10 min, list PRs merged in the last 90 min whose title is a bare problem id (or "statement: <id>"),
# merged >= 8 min ago, where the site shows no solution and no PR titled with the id was opened after the merge.
# These are statements that the fast rivals had no prebuilt proof for. Emits "FRESHFREE <id> #<pr> <merged_at> d=<difficulty>"
# once per id (seen list in freshfree_seen.txt). Skips flagged ids and ids already filed/lost/staged.
PUSH=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/push
SEEN=$PUSH/freshfree_seen.txt; touch $SEEN
Q='repo:lefttosolve2/open-math-agents is:pr'
while true; do
  since=$(date -u -d '-90 min' +%Y-%m-%dT%H:%M:%SZ); cut=$(date -u -d '-8 min' +%Y-%m-%dT%H:%M:%SZ)
  : > $PUSH/ff_merged.tmp; : > $PUSH/ff_recent.tmp
  for pg in 1 2 3 4 5; do
    o=$(cd /tmp && gh api -X GET search/issues -f q="$Q is:merged merged:>=$since" -f per_page=100 -f page=$pg \
      --jq '.items[]|"\(.pull_request.merged_at)\t\(.number)\t\(.title)"' 2>/dev/null); [ -z "$o" ] && break
    echo "$o" >> $PUSH/ff_merged.tmp; sleep 2.5
  done
  for pg in 1 2 3 4 5 6 7 8 9 10; do
    o=$(cd /tmp && gh api -X GET search/issues -f q="$Q created:>=$since" -f per_page=100 -f page=$pg \
      --jq '.items[]|"\(.created_at)\t\(.number)\t\(.title)"' 2>/dev/null); [ -z "$o" ] && break
    echo "$o" >> $PUSH/ff_recent.tmp; sleep 2.5
  done
  python3 -I - "$cut" "$PUSH" <<'EOF' > $PUSH/ff_cands.tmp
import re,sys
cut,P=sys.argv[1],sys.argv[2]
rx=re.compile(r'^(?:[Ss]tatement:? +)?((?:mo|oeis|arxiv|opg|wp|wpc)-[0-9a-z.\-]+)$')
rec={}
for l in open(P+'/ff_recent.tmp'):
    p=l.rstrip('\n').split('\t')
    if len(p)==3: rec.setdefault(p[2].strip().lower(),[]).append(p[0])
skip=set()
for f in ('filed.txt','lost.txt','flagged.txt','freshfree_seen.txt'):
    try: skip|=set(x.strip() for x in open(P+'/'+f))
    except OSError: pass
out={}
for l in open(P+'/ff_merged.tmp'):
    p=l.rstrip('\n').split('\t')
    if len(p)!=3: continue
    t,num,title=p; m=rx.match(title.strip())
    if not m or t>cut: continue
    i=m.group(1)
    if i in skip or i in out: continue
    if any(c>=t for c in rec.get(i.lower(),[])): continue
    out[i]=(num,t)
for i,(num,t) in out.items(): print(i,num,t)
EOF
  while read -r id num t; do
    [ -z "$id" ] && continue
    j=$(curl -s --max-time 20 "https://lefttosolve.com/api/problems/$id"); sleep 1
    r=$(python3 -I -c "import json,sys
try: d=json.loads(sys.argv[1])
except Exception: print('ERR'); sys.exit()
print('TAKEN' if (d.get('solution') or not d.get('formalizedHere')) else 'd=%s'%d.get('difficulty'))" "$j")
    case "$r" in ERR) continue;; esac
    echo "$id" >> $SEEN
    [ "$r" = TAKEN ] && continue
    echo "FRESHFREE $id #$num $t $r"
  done < $PUSH/ff_cands.tmp
  sleep 600
done
