# Test of the conjecture |F| <= |shadow F| for repeated-disjoint-union-free r-uniform families.
# (1) exact for small (r,n) by DFS over subsets with pruning; (2) annealing among NONEMPTY families.
import sys, random, math, itertools, time
r=int(sys.argv[1]); n=int(sys.argv[2]); secs=float(sys.argv[3]); seed=int(sys.argv[4])
random.seed(seed)
allsets=[sum(1<<i for i in c) for c in itertools.combinations(range(n),r)]
subs={A:[A & ~(1<<i) for i in range(n) if A>>i&1] for A in allsets}
disj={A:[B for B in allsets if A&B==0] for A in allsets}
F=set(); ucount={}; sh={}
def can_add(A):
    for B in disj[A]:
        if B in F and ucount.get(A|B,0)>0: return False
    return True
def add(A):
    for B in disj[A]:
        if B in F: ucount[A|B]=ucount.get(A|B,0)+1
    F.add(A)
    for S in subs[A]: sh[S]=sh.get(S,0)+1
def rem(A):
    F.discard(A)
    for B in disj[A]:
        if B in F:
            ucount[A|B]-=1
            if ucount[A|B]==0: del ucount[A|B]
    for S in subs[A]:
        sh[S]-=1
        if sh[S]==0: del sh[S]
best=-10**9; bestF=None; t0=time.time(); it=0; restarts=0
while time.time()-t0<secs:
    # restart: random clique on 2r-1 or 2r or 2r+1 points, greedily filled
    for A in list(F): rem(A)
    restarts+=1
    k=random.choice([2*r-1,2*r,2*r+1,n]); k=min(k,n)
    pts=random.sample(range(n),k); m=sum(1<<i for i in pts)
    cand=[A for A in allsets if A&~m==0]; random.shuffle(cand)
    for A in cand:
        if can_add(A): add(A)
    T=0.6
    for step in range(20000):
        it+=1; T=max(0.05,T*0.9997)
        cur=len(F)-len(sh)
        if random.random()<0.55:
            A=random.choice(allsets)
            if A in F or not can_add(A): continue
            add(A); new=len(F)-len(sh)
            if new<cur and random.random()>math.exp((new-cur)/T): rem(A)
        elif len(F)>1:
            A=random.choice(tuple(F))
            rem(A); new=len(F)-len(sh)
            if new<cur and random.random()>math.exp((new-cur)/T): add(A)
        o=len(F)-len(sh)
        if F and (o>best or (o==best and len(F)>len(bestF))):
            best=o; bestF=set(F)
        if time.time()-t0>secs: break
print('r',r,'n',n,'seed',seed,'restarts',restarts,'iters',it,'best |F|-|shadow| over nonempty F:',best,'at |F| =',len(bestF),flush=True)
if best>0: print('COUNTEREXAMPLE',sorted(bestF),flush=True)
