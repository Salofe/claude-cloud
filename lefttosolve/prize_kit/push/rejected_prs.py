# rejected_prs.py <cand file>: for each author in the candidate list (num id author count), page through
# /api/pending?handle=<author>&view=open-rejections and print candidates whose PR is NOT an open rejection.
import json,sys,subprocess,collections,time
c=[l.split() for l in open(sys.argv[1]) if l.strip() and not l.startswith('TOTAL')]
auth=collections.Counter(x[2] for x in c)
rej={}
for a in auth:
    url=f'https://lefttosolve.com/api/pending?handle={a}&view=open-rejections'; s=set(); n=0
    while url and n<40:
        r=subprocess.run(['curl','-s','--max-time','30',url],capture_output=True,text=True).stdout
        try: d=json.loads(r)
        except Exception: break
        for x in d.get('submissions',[]): s.add(int(x['pr']))
        nx=d.get('next'); url=('https://lefttosolve.com'+nx) if nx else None; n+=1
    rej[a]=s
    print(f'# {a}: {len(s)} open rejections',file=sys.stderr)
for x in c:
    if int(x[0]) in rej[x[2]]: continue
    print(' '.join(x))
