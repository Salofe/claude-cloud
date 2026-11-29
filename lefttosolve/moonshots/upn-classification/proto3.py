import sys
from math import gcd
sys.setrecursionlimit(10000)
def is_pp(q):
    p=2
    while p*p<=q:
        if q%p==0:
            while q%p==0: q//=p
            return q==1
        p+=1
    return True
class S:
    def __init__(s,mode): s.steps=0; s.sols=[]; s.mode=mode; s.calls=0; s.lv={}; s.odd2=0; s.even2=0; s.tw=0; s.big=[]
    def ok(s,q,P,N,D):
        if gcd(q,P)!=1: return False
        Pn=P*q; Dn=D*(q+1); Nn=N*q
        if gcd(Dn//gcd(Dn,Nn),Pn)!=1: return False
        return True
    def last(s,P,m,N,D,chosen):
        s.calls+=1
        if D<N and D%(N-D)==0 and m<=D//(N-D):
            e=D//(N-D)
            if gcd(e,P)==1:
                s.sols.append(chosen+[e])
    def lev(s,k,P,m,N,D,chosen):
        if k==1: return s.last(P,m,N,D,chosen)
        if k==2 and 'tw' in s.mode and P%2==1:
            # exactly one of the two remaining parts is even, hence a power of two T; other part z from the linear equation
            T=2; cnt=0
            lim=D*(1+2*D//(N-D)+2)
            while T<=lim:
                s.steps+=1; s.tw+=1; cnt+=1
                den=(N-D)*T-D
                if den>0 and (D*(1+T))%den==0:
                    z=D*(1+T)//den
                    if z!=T and min(z,T)>=m and gcd(z,T)==1 and gcd(z*T,P)==1:
                        s.sols.append(chosen+sorted([z,T]))
                T*=2
            return
        q=m; start=s.steps
        while True:
            s.steps+=1; s.lv[k]=s.lv.get(k,0)+1
            if (q+1)**k*D < N*q**k: break
            if (q+1)*D < N*q and s.ok(q,P,N,D):
                s.lev(k-1,P*q,q+1,N*q,D*(q+1),chosen+[q])
            q+=1
        if k==2:
            L=s.steps-start
            if P%2: s.odd2+=L
            else: s.even2+=L
            if L>20000: s.big.append((L,chosen))
if __name__=='__main__':
    k=int(sys.argv[1]); mode=sys.argv[2].split('+')
    s=S(mode); s.lev(k,1,2,2,1,[])
    print('k',k,'mode','+'.join(mode),'steps',s.steps,'L1calls',s.calls,'solutions',len(s.sols),'per-level',dict(sorted(s.lv.items())),'lvl2 oddP',s.odd2,'evenP',s.even2,'tw',s.tw)
    for x in s.sols[:12]: print('  SOL',x, [is_pp(t) for t in x])
    for b in sorted(s.big,reverse=True)[:8]: print('  BIG',b)
