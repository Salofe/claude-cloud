# Exact Python mirror of the Lean checker upy (gen9). usage: python3 -I final.py k
import sys, time
from math import gcd
PVALL = '--pvall' in sys.argv
L = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
def W(j, D):
    while j > 1:
        D = D * (1 + (2**j - 1) * D); j -= 1
    return D
class M:
    def __init__(s): s.steps=0; s.lv={}; s.sols=[]
    def t(s,k,n=1): s.steps+=n; s.lv[k]=s.lv.get(k,0)+n
    def strip(s,p,C):
        while C>0 and C%p==0: s.t('strip'); C//=p
        return C
    def td(s,E):
        r=0; C=E
        for p in L:
            s.t('td')
            if C%p==0: r=p; C=s.strip(p,C)
        return r,C
    def pr(s,C):
        if not (2<=C): return False
        d=2
        while True:
            s.t('pr')
            if d*d>C: return True
            if C%d==0: return False
            d+=1
    def node(s,j,P,m,D,ch):
        N=2*P; s.t('node')
        if j==0: return
        if j==1:
            if D<N and D%(N-D)==0:
                e=D//(N-D)
                if e>=m and gcd(e,P)==1: s.sols.append(ch+[e])
            return
        if (m+1)**j*D < N*m**j: return
        if P%2==1 and j==2: return s.tw(P,m,D,ch)
        if (P%2==0 and j==2) or (P%2==1 and j==3) or (PVALL and j>=2):
            E=D//gcd(D,N); r,C=s.td(E)
            rr = C if (C < 9604 and s.pr(C)) else r
            if rr!=0: return s.pivot(j,P,m,D,ch,rr)
        s.plain(j,P,m,D,ch)
    def child(s,j,P,D,x,mn,ch):
        N=2*P
        if gcd(x,P)==1 and (x+1)*D<N*x and gcd(D*(x+1)//gcd(D*(x+1),N*x),P*x)==1:
            s.node(j-1,P*x,mn,D*(x+1),ch+[x])
    def plain(s,j,P,m,D,ch):
        N=2*P; x=m if m%2==1 else m+1
        while True:
            s.t('lp%d'%j)
            if (x+1)**j*D < N*x**j: break
            s.child(j,P,D,x,x+1,ch); x+=2
        if P%2==1:
            T=2
            while True:
                s.t('T%d'%j)
                if (T+1)**j*D < N*T**j: break
                if T>=m: s.child(j,P,D,T,T+1,ch)
                T*=2
    def pivot(s,j,P,m,D,ch,r):
        Wb=W(j,D); y=r; n=0
        while True:
            s.t('pv%d'%j); n+=1
            if y>Wb: break
            if y>=m: s.child(j,P,D,y,m,ch)
            y*=r
        s.maxpv=max(getattr(s,'maxpv',0),n)
    def tw(s,P,m,D,ch):
        N=2*P
        if N<=D: return
        cc=D//(N-D)+1; mm=max(m,cc)
        A=N*mm-D*(mm+1); B=D*(mm+1); T=2; n=0
        while True:
            s.t('tw'); n+=1
            if T*A>B: break
            if D*(1+T)<N*T and (D*(1+T))%(N*T-D*(1+T))==0:
                z=D*(1+T)//(N*T-D*(1+T))
                if z!=T and z>=m and T>=m and gcd(z,T)==1 and gcd(z*T,P)==1: s.sols.append(ch+[z,T])
            T*=2
        s.maxtw=max(getattr(s,'maxtw',0),n)
if __name__=='__main__':
    k=int(sys.argv[1]); s=M(); t0=time.time(); s.node(k,1,2,1,[])
    print('k',k,'steps',s.steps,dict(sorted(s.lv.items())),'sols',len(s.sols),'maxpv',getattr(s,'maxpv',0),'maxtw',getattr(s,'maxtw',0),'%.1fs'%(time.time()-t0))
    for x in s.sols: print('  SOL',sorted(x))
