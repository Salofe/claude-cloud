# Check: kernels ordered by phi(k) are nu-distributed:  #{k : phi(k) <= Phi, s_k in J} ~ Phi * nu(J),
# and sum_{phi(k) <= Phi} 1/phi(k) ~ log Phi.
import numpy as np, math
cdf = np.load('/home/user/claude-cloud/lefttosolve/moonshots/prize-run2-2026-11-28/erdos50/cdf_W100000.npy'); delta=1e-6
def F(y):
    s=y/delta; i=int(math.floor(s)); f=s-i
    return cdf[i]*(1-f)+cdf[i+1]*f
J=22; Phi=2**J
def primes_upto(n):
    s=np.ones(n+1,bool); s[:2]=False
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=False
    return [int(p) for p in np.nonzero(s)[0]]
P=primes_upto(Phi+2); lamP=[-math.log(1-1/p) for p in P]
S=[];PH=[]
stack=[(0,1,0.0)]
while stack:
    idx,phi,s=stack.pop()
    S.append(s); PH.append(phi)
    j=idx; lim=Phi//phi
    while j<len(P) and P[j]-1<=lim:
        stack.append((j+1,phi*(P[j]-1),s+lamP[j])); j+=1
S=np.array(S); PH=np.array(PH,dtype=np.float64)
print('#kernels with phi<=2^22 / 2^22 =',len(S)/Phi,'   sum 1/phi =',(1/PH).sum(),' log Phi =',math.log(Phi))
for a,b in [(0.0,0.3),(0.3,0.7),(0.7,1.0),(1.0,1.5),(0.5,0.51),(0.90,0.901)]:
    for Ph in [2**16,2**19,2**22]:
        m=(PH<=Ph)
        c=((S[m]>a)&(S[m]<=b)).sum()/Ph
        print('J=(%.3f,%.3f] Phi=2^%d: count/Phi = %.5f   nu(J) = %.5f'%(a,b,int(math.log2(Ph)),c,F(b)-F(a)))
