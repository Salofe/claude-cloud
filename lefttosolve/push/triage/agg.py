import json,glob,collections,sys
MIN=int(sys.argv[1]) if len(sys.argv)>1 else 6
rows=[]; nb=0
for f in sorted(glob.glob('out/*.json')):
    try: d=json.load(open(f))
    except Exception as e: print('BAD',f,e); continue
    nb+=1
    for r in d.get('results',[]): r['batch']=d.get('batch'); rows.append(r)
c=collections.Counter(r.get('verdict') for r in rows)
print('batches',nb,'items',len(rows),dict(c))
good=sorted([r for r in rows if (r.get('feasibility') or 0)>=MIN],key=lambda r:(-(r.get('feasibility') or 0),-(r.get('confidence') or 0)))
for r in good:
    print(f"{r.get('feasibility')}/{r.get('confidence')} {r.get('verdict')} {r['id']} [{r.get('batch')}] :: {(r.get('plan') or '')[:230]}")
