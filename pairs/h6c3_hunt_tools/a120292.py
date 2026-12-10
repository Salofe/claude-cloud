from sympy import primerange, factorint
from fractions import Fraction
import sys
P=list(primerange(2,10**7))
N=int(sys.argv[1])
# verify closed form on small n with exact det
from sympy import Matrix, Rational
def det_exact(n):
    M=Matrix(n,n,lambda i,j: Rational(P[i],1+P[i]) if i==j else 1)
    return Fraction(int(M.det().p), int(M.det().q))
def closed(n):
    S=n-1+sum(P[:n]); D=1
    for p in P[:n]: D*=(1+p)
    return Fraction((-1)**(n+1)*S, D)
for n in range(1,12): assert det_exact(n)==closed(n),n
print('closed form ok')
from collections import defaultdict
S=0; cnt=defaultdict(int)  # exponent of q in prod(1+p_i)
hits=0
for n in range(1,N+1):
    p=P[n-1]; S+=p
    for q,e in factorint(p+1).items(): cnt[q]+=e
    T=n-1+S
    f=factorint(T)
    rem={q:e-min(e,cnt[q]) for q,e in f.items()}
    omega=sum(rem.values())
    if omega>=3:
        print('HIT n=',n,'T=',T,'a(n) factors',{q:e for q,e in rem.items() if e}); hits+=1
        if hits>5: break
print('done to',N)
