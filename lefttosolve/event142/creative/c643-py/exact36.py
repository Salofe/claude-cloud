# exhaustive: r=3, n=6: all 2^20 families
import itertools
n=6;r=3
allsets=[sum(1<<i for i in c) for c in itertools.combinations(range(n),r)]
idx={A:i for i,A in enumerate(allsets)}
comp=[(i,idx[(2**n-1)^A]) for i,A in enumerate(allsets) if idx[(2**n-1)^A]>i]
pairs=sorted({A&~(1<<i) for A in allsets for i in range(n) if A>>i&1})
pidx={p:i for i,p in enumerate(pairs)}
shm=[0]*len(allsets)
for i,A in enumerate(allsets):
    for j in range(n):
        if A>>j&1: shm[i]|=1<<pidx[A&~(1<<j)]
worst=-99; maxsize=0
for mask in range(1,1<<20):
    c=0
    for (i,j) in comp:
        if mask>>i&1 and mask>>j&1:
            c+=1
            if c>1: break
    if c>1: continue
    s=0; m=mask; k=0
    while m:
        b=(m&-m).bit_length()-1; s|=shm[b]; m&=m-1; k+=1
    d=k-bin(s).count('1')
    if d>worst: worst=d
    if k>maxsize: maxsize=k
print('r=3 n=6 exhaustive: max |F|-|shadow| over nonempty RDU-free F =',worst,'; max |F| =',maxsize)
