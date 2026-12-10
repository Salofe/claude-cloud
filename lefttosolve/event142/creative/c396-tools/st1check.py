import sys
sys.path.insert(0,'.')
from fac import *
ylo=int(sys.argv[1]); yhi=int(sys.argv[2])
W=[1,5,7,11,13,17,19]
res=[]
for s in range(2*ylo+19, 2*(yhi-1)-19+1, 2):
    if s%3==0: continue
    n=(s*s-1)//24
    ok=True
    for w in W:
        N=(s-w)*(s+w)//24
        assert N==n-(w*w-1)//24
        for y in ((s-w)//2,(s+w)//2):
            f=factor(y)
            for p,e in f.items():
                if p>=1024 and carries(p,n)<e: ok=False; break
            if not ok: break
        if not ok: break
    if ok: res.append(s)
for s in res: print("S1",s)
