import json, sys
D='/home/user/claude-cloud/lefttosolve/moonshots/monostable-simplex-9/'
def parentOf(p,k):
    i=len(p)-k
    return p[i] if 0<=i<len(p) else 0
def ancAux(p,fuel,k):
    if fuel==0: return [0]
    if k==0: return [0]
    return [k]+ancAux(p,fuel-1,parentOf(p,k))
def anc(p): return ancAux(p,len(p),len(p))
def gen(n):
    if n==0: return [[]]
    return [[a]+p for p in gen(n-1) for a in anc(p)]
G=gen(9); print(len(G))
cert={tuple(e['par']):e['y'] for e in json.load(open(D+'certs10.json'))}
# lean-mirror matrix
def zw(a,c,u,r):
    out=[]
    for i in range(max(len(u),len(r))):
        x=u[i] if i<len(u) else 0; y=r[i] if i<len(r) else 0
        out.append(a*x-c*y)
    return out
def addU(U,V):
    return [zw(1,-1,U[i] if i<len(U) else [],V[i] if i<len(V) else []) for i in range(max(len(U),len(V)))]
def prodU(u,v):
    if not u or not v: return []
    return [[2*u[0]*v[0]]+zw(u[0],-v[0],v[1:],u[1:])]+prodU(u[1:],v[1:])
def unitL(k,c): return [0]*k+[c]
def vecV(m,j): return zw(1,-1,unitL(m-1,1),[1]*9 if j==0 else unitL(j-1,-1))
def patU(p,y):
    U=[]
    for i in reversed(range(9)):
        U=addU(prodU(unitL(i,y[i]),vecV(i+1,parentOf(p,i+1))),U)
    return U
def elim(a,r,U):
    if not r: return [zw(a,0,row,[]) for row in U]
    h=U[0] if U else []
    return [zw(a,r[0],h,r)]+elim(a,r[1:],U[1:])
def pd(n,U):
    if n==0: return len(U)==0
    if not U: return True
    row=U[0]
    if not row: return False
    if not row[0]>0: return False
    return pd(n-1,elim(row[0],row[1:],U[1:]))
def maxbits(n,U,acc=0):
    if not U or n==0: return acc
    row=U[0]; acc=max([acc]+[abs(x).bit_length() for r in U for x in r])
    return maxbits(n-1,elim(row[0],row[1:],U[1:]),acc)
W=[];mb=0
for p in G:
    par=tuple([-1]+p[::-1]); y=cert[par]
    U=patU(p,y); assert len(U)>=9 and pd(9,U), p
    mb=max(mb,maxbits(9,U)); W.append(y)
print('ok, maxbits',mb)
# negative control
y=list(W[0]); y[3]=0
print('neg', pd(9,patU(G[0],y)))
json.dump(W,open('W.json','w'))
