import sys
sys.path.insert(0,'.')
from fac import *
K=int(sys.argv[1]); ylo=int(sys.argv[2]); yhi=int(sys.argv[3])
out=[]
for s in range(2*ylo+19, 2*(yhi-1)-19+1, 2):
    if s%3==0: continue
    for c in range(3):
        n=(s*s-1)//24+c
        tot={}; ok=True
        # early exit using big primes only, then exact
        for i in range(K):
            f=factor(n-i)
            for p,e in f.items():
                if p>17 and carries(p,n)<e: ok=False; break
                tot[p]=tot.get(p,0)+e
            if not ok: break
        if ok and all(e<=carries(p,n) for p,e in tot.items()):
            out.append((s,c,n))
for s,c,n in out: print("WITNESS K=%d s=%d c=%d n=%d"%(K,s,c,n))
print("count",len(out),file=sys.stderr)
