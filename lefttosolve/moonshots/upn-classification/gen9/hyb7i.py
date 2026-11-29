# UPN k-part search, rules: SORT (sorted loop bounds), EV (exactly one even part = 2^a, odd parts odd),
# V2 (2-adic count a+1 = sum v2(1+q_odd)), GV (gcd(E,P)=1), TW (one odd + T), OM (omega(E_odd) <= #odd left),
# PV (pivot on a known prime r | E_odd: some remaining odd part is a power of r), adaptive trial-division budget.
import sys, time
from math import gcd
def v2(x):
    c=0
    while x%2==0: x//=2; c+=1
    return c
def is_pp(q):
    p=2
    while p*p<=q:
        if q%p==0:
            while q%p==0: q//=p
            return q==1
        p+=1
    return q>1
def wmax(j,D):
    Bv=D
    for i in range(j-1):
        Bv=Bv*(1+(2**(j-i)-1)*Bv)
    return Bv
class S:
    def __init__(s,cfg):
        s.cfg=cfg; s.rec=[]; s.steps=0; s.lv={}; s.sols=[]; s.cnt={}
    def tick(s,key,n=1):
        s.steps+=n; s.lv[key]=s.lv.get(key,0)+n
    def c(s,key): s.cnt[key]=s.cnt.get(key,0)+1
    # ---- loop bound helpers
    def contf(s,j,D,N,a,Ta):
        if a<0:
            def cont(x):
                f=max(x,Ta)
                return (x+1)**(j-1)*(f+1)*D >= N*x**(j-1)*f
        else:
            def cont(x): return (x+1)**j*D >= N*x**j
        return cont
    def est(s,cont,m,cap):
        # number of loop iterations (odd x from m) up to cap, by doubling + bisection; cost counted
        if not cont(m): s.tick('est'); return 0
        lo=0; hi=1
        while hi<cap and cont(m+2*hi): s.tick('est'); lo=hi; hi*=2
        if hi>=cap: return cap
        while hi-lo>1:
            s.tick('est'); md=(lo+hi)//2
            if cont(m+2*md): lo=md
            else: hi=md
        return lo+1
    def lev(s,j,P,m,D,sv,a,ch):
        N=2*P; cfg=s.cfg
        if j==1:
            s.tick('1')
            if a<0:
                if sv<1: return
                T=2**(sv-1)
                if T>=m and D*(1+T)==N*T: s.sols.append(sorted(ch+[T]))
            else:
                if N>D and D%(N-D)==0:
                    x=D//(N-D)
                    if x>=m and x%2==1 and gcd(x,P)==1 and v2(x+1)==a+1-sv: s.sols.append(sorted(ch+[x]))
            return
        if a>=0 and a+1-sv<j: return
        J=j if a>=0 else j-1
        if a<0 and j==2:
            return s.tw(P,m,D,sv,ch)
        Ta=2**(sv+J-1) if a<0 else None
        cont=s.contf(j,D,N,a,Ta)
        fx=cfg.get('fixed')
        if ('pv' in cfg or 'om' in cfg) and (fx is None or J in fx):
            if fx is None:
                L=s.est(cont,m if m%2 else m+1,cfg.get('cap',10**12))
                bud=min(cfg.get('tdmax',10**9), int(cfg.get('tdf',1.0)*L)+cfg.get('tdmin',20))
            else:
                L=10**30; bud=fx[J]
            # trial division of odd part of E by odd d
            E=D//gcd(D,N)
            while E%2==0: E//=2
            Sp=[]; C=E; complete=(C==1)
            for d in s.divs(bud):
                if d*d>C: complete=True; break
                s.tick('td')
                if C%d==0:
                    Sp.append(d)
                    while C%d==0: C//=d
            if C==1: complete=True
            if 'om' in cfg and len(Sp)+(C>1)>J: s.c('om%d'%j); return
            known=Sp+([C] if C>1 and complete else [])
            if 'pv' in cfg and known and j<=cfg.get('pvmaxj',99):
                r=max(known)
                W=wmax(j,D)
                # PV cost estimate: number of powers of r in [m, W]
                pc=0; y=r
                while y<=W: pc+=1; y*=r
                if pc*cfg.get('pvw',1) < L:
                    return s.pivot(j,P,m,D,sv,a,ch,r,E,W)
        # plain loop over odd x, then the 2-part as next part
        x=m if m%2 else m+1
        st0=s.steps
        while True:
            s.tick(str(j))
            if not cont(x): break
            s.child(j,P,m,D,sv,a,ch,x,x+1)
            x+=2
        if j>=3:
            E_=D//gcd(D,N)
            while E_%2==0: E_//=2
            s.rec.append((s.steps-st0,j,a>=0,E_,ch[:],(N-D)/D, a+1-sv if a>=0 else None))
        if a<0:
            T=2**max(sv+J-1,1)
            while T<m: T*=2
            while True:
                s.tick(str(j)+'T')
                if (T+1)**j*D < N*T**j: break
                if (T+1)*D < N*T:
                    Pn=P*T; Dn=D*(T+1)
                    aa=T.bit_length()-1
                    if aa+1-sv>=J and s.gvok(Pn,Dn):
                        s.lev(j-1,Pn,T+1,Dn,sv,aa,ch+[T])
                T*=2
    def divs(s,bud):
        if 'wheel' not in s.cfg:
            d=3
            while d<=bud: yield d; d+=2
            return
        for d in (3,5):
            if d<=bud: yield d
        b=0
        while True:
            for o in (7,11,13,17,19,23,29,31):
                d=b+o
                if d>bud: return
                yield d
            b+=30
    def gvok(s,Pn,Dn):
        E=Dn//gcd(Dn,2*Pn)
        return gcd(E,Pn)==1
    def child(s,j,P,m,D,sv,a,ch,x,mnew):
        N=2*P
        if (x+1)*D < N*x and gcd(x,P)==1:
            w_=v2(x+1)
            J=j if a>=0 else j-1
            if a>=0 and w_>a+1-sv-(J-1): return False
            Pn=P*x; Dn=D*(x+1)
            if not s.gvok(Pn,Dn): return False
            s.lev(j-1,Pn,mnew,Dn,sv+w_,a,ch+[x]); return True
        return False
    def pivot(s,j,P,m,D,sv,a,ch,r,E,W):
        N=2*P; J=j if a>=0 else j-1
        s.c('PV%d'%j)
        y=1; t=E
        while t%r==0: t//=r; y*=r
        while y<m: y*=r
        while y<=W:
            s.tick('%dPV'%j)
            if (y+1)*D < N*y and gcd(y,P)==1:
                w_=v2(y+1); ok=True
                if a>=0 and w_>a+1-sv-(J-1): ok=False
                Pn=P*y; Dn=D*(y+1); svn=sv+w_
                if ok:
                    if a<0:
                        f=max(m,2**max(svn+(J-1)-1,0))
                        if (m+1)**(j-2)*(f+1)*Dn < 2*Pn*m**(j-2)*f: ok=False
                    else:
                        if (m+1)**(j-1)*Dn < 2*Pn*m**(j-1): ok=False
                if ok and s.gvok(Pn,Dn): s.lev(j-1,Pn,m,Dn,svn,a,ch+[y])
            y*=r
    def tw(s,P,m,D,sv,ch):
        N=2*P
        if N<=D: return
        cc=D//(N-D)+1; mm=max(m,cc)
        if 'twe' in s.cfg:
            E=D//gcd(D,N)
            while E%2==0: E//=2
            mm=max(mm,E)   # E_odd | x, so x >= E_odd
        A=N*mm-D*(mm+1); Bq=D*(mm+1)
        T=2**sv
        while T<m: T*=2
        if 'twe' in s.cfg:
            # den=(N-D)T-D>0 needs T>D/(N-D); jump with log2 (one kernel op)
            lo=cc
            if T<lo: T=2**((lo-1).bit_length()) if lo>1 else T
            if T<lo: T*=2
        while True:
            s.tick('2tw')
            if T*A>Bq: break
            den=(N-D)*T-D
            if den>0 and (D*(1+T))%den==0:
                z=D*(1+T)//den
                aa=T.bit_length()-1
                if z>=m and z%2==1 and gcd(z,P)==1 and v2(z+1)==aa+1-sv:
                    s.sols.append(sorted(ch+[z,T]))
            T*=2
def run(k,cfg):
    s=S(cfg); t=time.time(); s.lev(k,1,2,1,0,-1,[]); s.t=time.time()-t; return s
if __name__=='__main__':
    k=int(sys.argv[1]); cfg=eval(sys.argv[2]) if len(sys.argv)>2 else {'pv':1,'om':1}
    s=run(k,cfg)
    print('k',k,cfg,'steps',s.steps,dict(sorted(s.lv.items())),s.cnt,'sols',len(s.sols),'%.1fs'%s.t)
    for x in s.sols[:20]: print('  SOL',x,[is_pp(t) for t in x])
    import pickle; pickle.dump(s.rec,open('/tmp/claude-0/-home-user-claude-cloud/4f778c91-3c22-566e-a5d1-dc6957726f84/scratchpad/seven/rec%d.pkl'%k,'wb'))
    R=sorted(s.rec,key=lambda t:-t[0])
    tot=sum(t[0] for t in R); print('j>=3 plain loop work (incl subtree)',tot)
    for t in R[:40]: print(t)
