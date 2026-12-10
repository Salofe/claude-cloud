from itertools import combinations
from fractions import Fraction as Fr
U=list(range(6))
subs=[frozenset(c) for k in range(7) for c in combinations(U,k)]
def eB(S): S=frozenset(S); return {T:(1 if T==S else 0) for T in subs}
def ss(A,B): return 1 if sum(1 for a in A for b in B if b<a)%2==0 else -1
def wedge(a,b):
    r={}
    for S in subs:
        tot=0
        for k in range(len(S)+1):
            for A in combinations(sorted(S),k):
                A=frozenset(A); B=S-A
                tot+=ss(A,B)*a[A]*b[B]
        r[S]=tot
    return r
def add(a,b): return {S:a[S]+b[S] for S in subs}
def sc(c,a): return {S:c*a[S] for S in subs}
zero={S:0 for S in subs}
def dB(T):
    r=zero
    if 4 in T:
        s=1 if len([j for j in T if j<4])%2==0 else -1
        r=add(r,sc(s,wedge(eB({0,1}),eB(T-{4}))))
    if 5 in T:
        s=1 if len([j for j in T if j<5])%2==0 else -1
        r=add(r,sc(s,wedge(eB({0,2}),eB(T-{5}))))
    return r
DB={T:dB(T) for T in subs}
def d(a): return {S:sum(a[T]*DB[T][S] for T in subs) for S in subs}
full=frozenset(U)
# d^2 = 0 on basis
print('d2', all(all(v==0 for v in d(d(eB(T))).values()) for T in subs))
print('top', all(d(eB(T))[full]==0 for T in subs))
wT=add(add(eB({0,1}),eB({2,3})),eB({4,5})); wN=add(add(eB({0,5}),eB({1,4})),eB({2,3}))
print('dwN', [ (sorted(S),v) for S,v in d(wN).items() if v!=0])
print('wT^3', wedge(wedge(wT,wT),wT)[full], 'wN^3', wedge(wedge(wN,wN),wN)[full])
e12=eB({1,2}); print('de12', [ (sorted(S),v) for S,v in d(e12).items() if v!=0])
lhs=wedge(e12,wN); rhs=d(sc(-1,eB({2,4,5})))
print('e12^wN = d(-e245)?', all(lhs[S]==rhs[S] for S in subs), [(sorted(S),lhs[S],rhs[S]) for S in subs if lhs[S]!=rhs[S]])
deg2=[S for S in subs if len(S)==2]
# torus HR nondegenerate
import sympy
M=sympy.Matrix([[wedge(wedge(eB(A),eB(B)),wT)[full] for B in deg2] for A in deg2]); print('torus rank',M.rank())
# e12 in image of d? image of d restricted: e12 degree 2, image from degree1
img=sympy.Matrix([[d(eB(T))[S] for S in deg2] for T in subs if len(T)==1]); 
aug=img.col_join(sympy.Matrix([[1 if S==frozenset({1,2}) else 0 for S in deg2]]))
print('e12 exact?', img.rank()!=aug.rank() and 'no' or 'YES')
# closed deg2 beta: kernel of d on deg2 -> deg3
deg3=[S for S in subs if len(S)==3]
Dm=sympy.Matrix([[d(eB(T))[S] for T in deg2] for S in deg3]); ker=Dm.nullspace()
vals=[sum(v[i]*wedge(wedge(e12,eB(deg2[i])),wN)[full] for i in range(len(deg2))) for v in ker]
print('pair with closed', vals)
