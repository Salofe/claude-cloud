# Larger sanity test of H2 (total charge >= 2|H| for RDU-free 3-uniform H) and H1 (<= 2 C(n,2)).
import itertools, random
from fractions import Fraction as Fr
def charge_total(H,n):
    Hs=set(H); d={}
    for e in H:
        for p in itertools.combinations(sorted(e),2): d[p]=d.get(p,0)+1
    w={}
    wing=[]
    for e in H:
        for x in e:
            rest=e-{x}
            for y in range(n):
                if y not in e and (rest|{y}) in Hs:
                    w[(x,y)]=w.get((x,y),0)+1; wing.append((e,x,y))
    tot=Fr(0)
    for e in H:
        for p in itertools.combinations(sorted(e),2): tot+=Fr(1,d[p])
    for (e,x,y) in wing: tot+=Fr(1,2*w[(x,y)])
    return tot
class Fam:
    def __init__(s): s.H=set(); s.u={}
    def can(s,A):
        return all(not (A&B)==frozenset() or (A|B) not in s.u for B in s.H)
    def add(s,A):
        for B in s.H:
            if not (A&B): s.u[A|B]=1
        s.H.add(A)
random.seed(11); bad=0; mn=None
# projective plane of order 4 (S(2,5,21)) via GF(4) is tedious; use PG(2,2)-like small designs instead:
# S(2,5,n) smallest are n=21,25. Build AG(2,5): 25 points, lines of 5 points -> triples within lines.
pts=[(a,b) for a in range(5) for b in range(5)]; idx={p:i for i,p in enumerate(pts)}
lines=set()
for a in range(5):
    for b in range(5):
        for (dx,dy) in [(1,0),(0,1),(1,1),(1,2),(1,3),(1,4)]:
            lines.add(frozenset(idx[((a+k*dx)%5,(b+k*dy)%5)] for k in range(5)))
H=[frozenset(c) for L in lines for c in itertools.combinations(sorted(L),3)]
t=charge_total(H,25); print('AG(2,5) design: |H|',len(H),'C(25,2)',300,'total charge',t, t>=2*len(H), t<=600)
for trial in range(3000):
    n=random.choice([7,8,9,10,11,12])
    alls=[frozenset(c) for c in itertools.combinations(range(n),3)]
    mode=random.random()
    F=Fam()
    if mode<0.3:
        random.shuffle(alls)
    elif mode<0.6:   # star-biased
        v=random.randrange(n); alls.sort(key=lambda e:(v not in e, random.random()))
    else:            # clique-biased: K5 blocks first
        blocks=[random.sample(range(n),5) for _ in range(4)]
        key={}
        for e in alls: key[e]=min([0 if e<=set(b) else 1 for b in blocks])+random.random()*0.5
        alls.sort(key=lambda e:key[e])
    p=random.choice([0.5,0.8,1.0])
    for e in alls:
        if random.random()<p and F.can(e): F.add(e)
    H=list(F.H); tot=charge_total(H,n)
    if not (2*len(H)<=tot<=n*(n-1)): bad+=1; print('VIOLATION',n,sorted(map(sorted,H)))
    if H:
        r=tot/len(H); mn=r if mn is None or r<mn else mn
print('trials 3000, violations',bad,'min average charge',mn, float(mn))
