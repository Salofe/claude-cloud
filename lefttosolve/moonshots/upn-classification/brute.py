# truly plain sorted search over pairwise coprime integers (loop bound + gcd + ratio room only), then filter prime powers
import sys
from math import gcd
def is_pp(q):
    p=2
    while p*p<=q:
        if q%p==0:
            while q%p==0: q//=p
            return q==1
        p+=1
    return q>1
def search(k):
    sols=[]
    def lev(j,P,m,N,D,ch):
        if j==1:
            if D<N and D%(N-D)==0:
                e=D//(N-D)
                if e>=m and gcd(e,P)==1: sols.append(ch+[e])
            return
        q=m
        while (q+1)**j*D>=N*q**j:
            if (q+1)*D<N*q and gcd(q,P)==1: lev(j-1,P*q,q+1,N*q,D*(q+1),ch+[q])
            q+=1
    lev(k,1,2,2,1,[]); return sols
if __name__=='__main__':
    for k in range(2,int(sys.argv[1])+1):
        s=search(k); print(k,len(s),[x for x in s if all(is_pp(t) for t in x)])
