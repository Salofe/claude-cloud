# Independent re-implementation (written separately from hyb*.py) for cross-checking.
# State: rem = number of remaining parts, all >= lo, pairwise coprime prime powers, coprime to P;
#   prod_{rem}(1+x) * D = 2P * prod_{rem} x.   t2 = exponent of the chosen power of 2 (None if not chosen),
#   s2 = sum of v2(1+q) over chosen odd parts.
import sys
from math import gcd
def val2(n):
    return (n & -n).bit_length()-1
def oddpart(n):
    return n >> val2(n)
class Search:
    def __init__(self, tdcap=2000, pv_upto=4):
        self.n=0; self.found=[]; self.tdcap=tdcap; self.pv_upto=pv_upto
    def small_prime_of(self, e, cap):
        # smallest prime factor of odd e if <= cap (or e itself if e is prime and found by sqrt test)
        d=3
        while d<=cap and d*d<=e:
            self.n+=1
            if e%d==0: return d
            d+=2
        if e>1 and d*d>e: return e
        return None
    def nprimes_lb(self, e, cap):
        cnt=0; d=3
        while d<=cap and d*d<=e:
            self.n+=1
            if e%d==0:
                cnt+=1
                while e%d==0: e//=d
            d+=2
        return cnt+(1 if e>1 else 0)
    limit=10**18
    def go(self, rem, P, lo, D, s2, t2, path):
        if self.n>self.limit: raise OverflowError('cap')
        N=2*P
        odd_rem = rem if t2 is not None else rem-1
        if t2 is not None and t2+1-s2 < odd_rem: return
        if rem==1:
            self.n+=1
            if t2 is None:
                if s2>=1:
                    T=1<<(s2-1)
                    if T>=lo and T>=2 and (T+1)*D==N*T: self.found.append(sorted(path+[T]))
            else:
                if N>D and D%(N-D)==0:
                    x=D//(N-D)
                    if x>=lo and x&1 and gcd(x,P)==1 and val2(x+1)==t2+1-s2: self.found.append(sorted(path+[x]))
            return
        Eo=oddpart(D//gcd(D,N))
        if odd_rem<=3 and Eo>1:
            if self.nprimes_lb(Eo,self.tdcap)>odd_rem: return
        if t2 is None and rem==2:
            # odd z and T=2^a, a>=s2 ; z >= max(lo, Eo) ; T >= lo
            if N<=D: return
            zlo=max(lo, D//(N-D)+1, Eo)
            a=s2
            while (1<<a)<lo: a+=1
            while True:
                T=1<<a; self.n+=1
                if T*(N*zlo-D*(zlo+1))>D*(zlo+1): break
                den=(N-D)*T-D
                if den>0 and (D*(T+1))%den==0:
                    z=D*(T+1)//den
                    if z>=lo and z&1 and gcd(z,P)==1 and val2(z+1)==a+1-s2: self.found.append(sorted(path+[z,T]))
                a+=1
            return
        # pivot on a prime of Eo when cheap
        if Eo>1 and odd_rem<=self.pv_upto:
            # heuristic loop-length estimate (float), only used to decide whether to pivot
            import math
            lr=math.log(N)-math.log(D) if N<10**300 else (N.bit_length()-D.bit_length())*0.693
            lr=max(lr,1e-300)
            est=max(0.0,(rem/lr-lo)/2)
            cap=min(self.tdcap,int(est/4)+10)
            r=self.small_prime_of(Eo,cap)
            if r is not None:
                Bv=D
                for i in range(rem-1): Bv=Bv*(1+((1<<(rem-i))-1)*Bv)
                npow=Bv.bit_length()/max(1,r.bit_length()-1)
                if 3*npow<est:
                    return self.pivot(rem,P,lo,D,s2,t2,path,r,Eo)
        # sorted loop: odd candidates x
        if t2 is None:
            Tmin=1<<(s2+odd_rem-1)
        x=lo|1
        while True:
            self.n+=1
            if t2 is None:
                f=x if x>Tmin else Tmin
                if (x+1)**odd_rem*(f+1)*D < N*x**odd_rem*f: break
            else:
                if (x+1)**rem*D < N*x**rem: break
            self.take(rem,P,lo,D,s2,t2,path,x,x+1)
            x+=2
        if t2 is None:
            a=max(1,s2+odd_rem-1)
            while (1<<a)<lo: a+=1
            while True:
                T=1<<a; self.n+=1
                if (T+1)**rem*D < N*T**rem: break
                if (T+1)*D<N*T:
                    P2=P*T; D2=D*(T+1)
                    if gcd(oddpart(D2//gcd(D2,2*P2)),P2)==1 and a+1-s2>=odd_rem:
                        self.go(rem-1,P2,T+1,D2,s2,a,path+[T])
                a+=1
    def take(self,rem,P,lo,D,s2,t2,path,x,newlo):
        N=2*P
        if (x+1)*D>=N*x or gcd(x,P)!=1: return
        w=val2(x+1)
        odd_rem = rem if t2 is not None else rem-1
        if t2 is not None and w>t2+1-s2-(odd_rem-1): return
        P2=P*x; D2=D*(x+1)
        E2=D2//gcd(D2,2*P2)
        if gcd(E2,P2)!=1: return
        self.go(rem-1,P2,newlo,D2,s2+w,t2,path+[x])
    def pivot(self,rem,P,lo,D,s2,t2,path,r,Eo):
        # bound on any remaining part
        Bv=D
        for i in range(rem-1): Bv=Bv*(1+((1<<(rem-i))-1)*Bv)
        y=r
        while Eo%(y*r)==0: y*=r
        while y<lo: y*=r
        while y<=Bv:
            self.n+=1
            self.take(rem,P,lo,D,s2,t2,path,y,lo)
            y*=r
if __name__=='__main__':
    k=int(sys.argv[1]); cap=int(sys.argv[2]) if len(sys.argv)>2 else 2000; pvu=int(sys.argv[3]) if len(sys.argv)>3 else 4
    S=Search(cap,pvu); S.go(k,1,2,1,0,None,[])
    print('k',k,'cap',cap,'pv_upto',pvu,'work',S.n,'found',S.found)
