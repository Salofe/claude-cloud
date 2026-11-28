# (1) Exact check of the crossing formula in a finite model (primes <= 29), by brute force over all subsets.
import itertools, math, random
P=[2,3,5,7,11,13,17,19,23,29]
lam={p:-math.log(1-1/p) for p in P}
def M(q):  # prod_{p<=q}(1-1/p) over P
    r=1.0
    for p in P:
        if p<=q: r*=1-1/p
    return r
subs=[]
for r in range(len(P)+1):
    for c in itertools.combinations(P,r):
        pr=1.0
        for p in P: pr*= (1/p) if p in c else (1-1/p)
        subs.append((c,sum(lam[p] for p in c),pr))
def nu(a,b): return sum(pr for c,s,pr in subs if a<s<=b)
def G(q,r): # P(sum_{p>q} eps lam <= r)
    Q=[p for p in P if p>q]
    tot=0.0
    for rr in range(len(Q)+1):
        for c in itertools.combinations(Q,rr):
            if sum(lam[p] for p in c)<=r+1e-15:
                pr=1.0
                for p in Q: pr*= (1/p) if p in c else (1-1/p)
                tot+=pr
    return tot
random.seed(3)
worst=0
for trial in range(40):
    y=random.uniform(0.1,1.5); h=random.uniform(0.01,0.3)
    lhs=nu(y,y+h)
    rhs=0.0
    for c,s,pr in subs:
        if len(c)==0: continue
        q=c[-1]; sm=s-lam[q]
        if sm<=y<s<=y+h:
            phi=1
            for p in c: phi*=p-1
            rhs+=M(q)/phi*G(q,y+h-s)
    worst=max(worst,abs(lhs-rhs))
print('crossing formula: max |lhs-rhs| over 40 random (y,h):',worst)
# also nu((y,inf)) = sum over crossing kernels M(q)/phi
y=0.8
lhs=nu(y,1e9); rhs=0
for c,s,pr in subs:
    if len(c)==0: continue
    q=c[-1]
    if s-lam[q]<=y<s:
        phi=1
        for p in c: phi*=p-1
        rhs+=M(q)/phi
print('tail identity:',lhs,rhs)
