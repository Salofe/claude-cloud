import glob,sys
sets={}
for fn in glob.glob('t*.txt'):
    for line in open(fn):
        if not line.startswith('S '): continue
        head,pl=line.split('|',1)
        parts=head.split(':')
        s=int(parts[0].split()[1]); ks=frozenset(int(x) for x in parts[1].split())
        sets.setdefault(ks,(s,pl.strip()))
print('distinct tileable sets:',len(sets), 'sides:',sorted(set(v[0] for v in sets.values())))
cands=list(sets.items())
def solve(N):
    U=set(range(1,N+1))
    C=[(ks,v) for ks,v in cands if max(ks)<=N]
    by={}
    for ks,v in C:
        for k in ks: by.setdefault(k,[]).append((ks,v))
    res=[]
    def rec(cov,chosen):
        if cov==U:
            if len(chosen)>=2: res.append(list(chosen)); return True
            return False
        k=min(U-cov)
        for ks,v in by.get(k,[]):
            if ks & cov: continue
            chosen.append((ks,v))
            if rec(cov|ks,chosen): return True
            chosen.pop()
        return False
    rec(frozenset(),[])
    return res
for N in range(9,int(sys.argv[1]) if len(sys.argv)>1 else 40):
    r=solve(N)
    if r:
        print('FOUND N=',N)
        for ks,v in r[0]: print(' side',v[0],sorted(ks),'|',v[1])
        break
else: print('none')
