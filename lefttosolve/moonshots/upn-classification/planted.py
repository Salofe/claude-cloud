# randomized completeness test: plant a set R of pairwise coprime prime powers (one power of 2) as the
# remaining parts of a synthetic state (P0 odd, D0 = 2 P0 prod R / prod(1+R)), run the search from that state,
# and check R is found. Exercises every rule, since each rule is derived only from the invariant + coprimality.
import random, sys, importlib
from math import gcd, prod
mod=importlib.import_module(sys.argv[1]); cfg=eval(sys.argv[2]); trials=int(sys.argv[3]); seed=int(sys.argv[4])
random.seed(seed)
primes=[p for p in range(3,400) if all(p%d for d in range(2,int(p**.5)+1))]
def v2(x):
    c=0
    while x%2==0: x//=2; c+=1
    return c
ok=bad=skip=capped=0; steps=0; CAP=int(sys.argv[5]) if len(sys.argv)>5 else 300000
while ok+bad<trials:
    j=random.randint(2,6)
    ps=random.sample(primes,j-1)
    R=[2**random.randint(1,12)]+[p**random.choice([1,1,1,2,3]) for p in ps]
    Q=prod(1+x for x in R); M=2*prod(R)
    P0=Q//gcd(Q,M)
    # optionally multiply P0 by extra odd primes coprime to R (keeps D0 integral)
    for p in random.sample(primes,random.randint(0,2)):
        if all(x%p for x in R): P0*=p
    if P0%2==0 or any(gcd(P0,x)>1 for x in R): skip+=1; continue
    if (2*P0*prod(R))%Q: skip+=1; continue
    D0=2*P0*prod(R)//Q
    m=random.randint(2,min(R))
    s=mod.S(cfg); s.limit=CAP
    class Cap(Exception): pass
    otick=s.tick
    def tick(key,n=1,otick=otick,s=s):
        otick(key,n)
        if s.steps>CAP: raise Cap
    s.tick=tick
    try: s.lev(j,P0,m,D0,v2(D0),-1,[])
    except (Cap,OverflowError):
        capped+=1; continue
    steps+=s.steps
    if sorted(R) in [sorted(x) for x in s.sols]: ok+=1
    else:
        bad+=1; print('MISSING',R,'P0',P0,'m',m,'found',s.sols[:5])
print(sys.argv[1],cfg,'ok',ok,'bad',bad,'skip',skip,'capped',capped,'steps',steps)
