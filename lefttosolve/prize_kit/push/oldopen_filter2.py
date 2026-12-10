# oldopen_filter.py: from oldopen.tsv keep open statement-shaped PRs (title = bare id or "statement: id") whose id has
# no statement and no proof on main (scanrepo listing), is not flagged and is not already ours (stage/filed/lost/waits).
import re,sys,os,json,collections
P='/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/push'
S=set(l.strip()[11:-5] for l in open('/tmp/main_stmts.txt'))
PR=set(l.strip()[7:-5] for l in open('/tmp/main_proofs.txt'))
def ids(f):
    try: return set(l.split()[0] for l in open(P+'/'+f) if l.strip())
    except OSError: return set()
mine=ids('filed.txt')|ids('lost.txt')|ids('flagged.txt')|ids('stmt_waits.txt')|ids('held.txt')|set(os.listdir(P+'/stage'))
rx=re.compile(r'^(?:\[?[Ss]tatement\]?:? +)?((?:mo|oeis|arxiv|opg|wp|wpc|mse)-[0-9a-z.\-]+)$')
by=collections.defaultdict(list)
for l in open(P+'/oldopen2.tsv'):
    p=l.rstrip('\n').split('\t')
    if len(p)<4: continue
    num,who,cr,title=p[0],p[1],p[2],'\t'.join(p[3:]).strip()
    m=rx.match(title)
    if not m: continue
    by[m.group(1).lower()].append((int(num),who,cr,title))
out=[]
for i,prs in by.items():
    if i in S or i in PR or i in mine: continue
    prs.sort(); out.append((prs[0][0],i,prs[0][1],len(prs)))
out.sort()
for num,i,who,k in out: print(num,i,who,k)
print('TOTAL',len(out),file=sys.stderr)
