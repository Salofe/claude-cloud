import sys, pickle
from math import comb
W=int(sys.argv[1]); DEG=int(sys.argv[2])
n=2**W
def bits(c): return [(c>>(W-1-j))&1 for j in range(W)]
B=[bits(c) for c in range(n)]
def triok(u,v,w):
    U,V,X=B[u],B[v],B[w]
    for j in range(W-2):
        r1=(U[j],U[j+1],U[j+2]); r2=(V[j],V[j+1],V[j+2]); r3=(X[j],X[j+1],X[j+2])
        c1=(U[j],V[j],X[j]); c2=(U[j+1],V[j+1],X[j+1]); c3=(U[j+2],V[j+2],X[j+2])
        if not (r1<=r2 and r2<=r3 and c1<=c2 and c2<=c3): return False
    return True
succ={}
for u in range(n):
    for v in range(n):
        succ[(u,v)]=[w for w in range(n) if triok(u,v,w)]
Ts=[]
T={s:1 for s in succ}
for m in range(0,int(sys.argv[4]) if len(sys.argv)>4 else 30):
    Ts.append(T)
    T={s:sum(T[(s[1],w)] for w in succ[s]) for s in succ}
def Ktab(n0):
    # finite differences of T(n0+i, s)
    K={}
    for s in succ:
        seq=[Ts[n0+i][s] for i in range(DEG+3)]
        diffs=[]
        cur=seq[:]
        for k in range(DEG+3):
            diffs.append(cur[0]); cur=[cur[i+1]-cur[i] for i in range(len(cur)-1)]
        K[s]=diffs
    return K
for n0 in range(0,12):
    K=Ktab(n0)
    if all(all(x==0 for x in K[s][DEG+1:]) for s in succ):
        # verify for further n
        ok=all(Ts[nn][s]==sum(K[s][k]*comb(nn-n0,k) for k in range(DEG+1)) for s in succ for nn in range(n0,len(Ts)))
        print('n0',n0,'ok',ok)
        if ok: break
print('max |K|',max(abs(x) for s in succ for x in K[s]), 'neg', sum(1 for s in succ for x in K[s] if x<0))
print('distinct K rows', len(set(tuple(K[s][:DEG+1]) for s in succ)))
D=[sum(K[s][k] for s in succ) for k in range(DEG+1)]
print('D',D)
print('a small', [sum(Ts[m].values()) for m in range(0,n0+2)])
pickle.dump({'n0':n0,'K':{s:K[s][:DEG+1] for s in succ},'Ts':Ts[:n0+1],'D':D},open(sys.argv[3],'wb'))
