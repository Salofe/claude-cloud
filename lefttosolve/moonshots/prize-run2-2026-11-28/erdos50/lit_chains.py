# Levels with a right approximant of class <= C/x, x = log phi(k):   0 < s_k - y <= C/(phi(k) log phi(k)).
import numpy as np, math, sys, time
J=int(sys.argv[1]) if len(sys.argv)>1 else 22
Phi=2**J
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
print('kernels with phi<=2^%d:'%J,len(S))
lo,hi=0.3,1.5
lev=np.floor(np.log2(PH)).astype(int)
def run(C,jmin):
    ev_pos=[];ev_val=[];ps=[]
    for j in range(jmin,J):
        m=(lev==j)&(S>lo)&(S<hi+1)
        w=C/(PH[m]*np.log(PH[m]))
        a=S[m]-w; b=S[m].copy()
        o=np.argsort(a); a=a[o]; b=b[o]
        bm=np.maximum.accumulate(b)
        start=np.ones(len(a),bool); start[1:]=a[1:]>bm[:-1]
        ia=np.nonzero(start)[0]
        A=a[ia]; B=np.maximum.reduceat(b,ia)
        A=np.clip(A,lo,hi); B=np.clip(B,lo,hi)
        keep=B>A; A=A[keep]; B=B[keep]
        ps.append(float((B-A).sum()/(hi-lo)))
        ev_pos+= [A,B]; ev_val+=[np.ones(len(A)),-np.ones(len(B))]
    pos=np.concatenate(ev_pos); val=np.concatenate(ev_val)
    o=np.argsort(pos,kind='stable'); pos=pos[o]; val=val[o]
    depth=np.cumsum(val)[:-1]; seg=np.diff(pos)
    L=J-jmin
    meas=np.array([seg[depth>=m].sum()/(hi-lo) for m in range(L+1)])
    dist=np.zeros(L+1); dist[0]=1
    for p in ps:
        dist[1:]=dist[1:]*(1-p)+dist[:-1]*p; dist[0]*=(1-p)
    tail=np.cumsum(dist[::-1])[::-1]
    print('C=%.2f levels %d..%d: p_j from %.4f (j=%d) to %.4f (j=%d); sum p_j = %.3f'%(C,jmin,J-1,ps[0],jmin,ps[-1],J-1,sum(ps)))
    print('   m : measure{hits>=m} actual | independent | ratio')
    for m in range(1,L+1):
        if meas[m]>0 or tail[m]>1e-10:
            print('  %2d : %.3e | %.3e | %s'%(m,meas[m],tail[m],('%.2f'%(meas[m]/tail[m]))))
    print('   max number of hit levels over all y: %d of %d'%(int(depth.max()),L))
for C in [0.5,1.0,2.0,4.0]:
    run(C,6)
