import itertools, sys, random
sys.setrecursionlimit(10000)
def mul(u,v):
    u=list(u)
    for x in v:
        if u and u[-1]==x: u.pop()
        else: u.append(x)
    return tuple(u)
def inv(u): return tuple(reversed(u))
def redw(w): return mul((),w)
def cyc(w):
    # w reduced -> (c, w0) with w = c w0 c^-1
    c=[]; w=list(w)
    while len(w)>=2 and w[0]==w[-1]:
        c.append(w[0]); w=w[1:-1]
    return tuple(c), tuple(w)
def inCn(w):
    m=len(w)
    for k in range(m%2,m+1,2):
        for D in itertools.combinations(range(m),k):
            if len(set(w[t] for t in D))!=k: continue
            if not redw([x for t,x in enumerate(w) if t not in D]): return D
    return None
STATS={}
def solve(w,n,depth=0):
    w=redw(w)
    c,w0=cyc(w)
    L0=solve0(w0,n,depth)
    return [mul(mul(c,r),inv(c)) for r in L0]
def solve0(w,n,depth):
    m=len(w)
    if m==0: return []
    if m==1: return [w]
    sup=sorted(set(w))
    if len(sup)==m:
        STATS['distinct']=STATS.get('distinct',0)+1
        return [(x,) for x in w]
    R=None
    for a in sup:
        if w.count(a)%2==0:
            R=[(),(a,)]; kind='even'; break
    if R is None:
        for a,b in itertools.combinations(sup,2):
            p=redw([x for x in w if x in (a,b)])
            if len(p)>=4:
                N=len(p)//2
                R=[()]; v=()
                for i in range(N-1):
                    v=v+((a,b)[i%2],); R.append(v)
                kind='pair'; break
    if R is None:
        D=inCn(w)
        assert D is not None, ('LemmaC fails',w)
        STATS['C']=STATS.get('C',0)+1
        out=[]; p=()
        for t,x in enumerate(w):
            if t in D: out.append(mul(mul(p,(x,)),inv(p)))
            else: p=mul(p,(x,))
        return out
    STATS[kind]=STATS.get(kind,0)+1
    Rs=set(R)
    mirrors=[(v,x) for v in R for x in range(n) if mul(v,(x,)) not in Rs]
    idx={mm:i for i,mm in enumerate(mirrors)}
    v=(); beta=[]; moves=0
    for x in w:
        u=mul(v,(x,))
        if u in Rs: v=u; moves+=1
        else: beta.append(idx[(v,x)])
    assert v==() and moves>0, ('walk',w,R)
    assert len(beta)<m
    Lk=solve(tuple(beta),len(mirrors),depth+1)
    def phi(word):
        out=()
        for i in word:
            vv,x=mirrors[i]
            out=mul(out,mul(mul(vv,(x,)),inv(vv)))
        return out
    return [phi(r) for r in Lk]
def valid(L,w):
    p=()
    for r in L: p=mul(p,r)
    if p!=redw(w): return 'prod'
    # Stallings check
    verts={():0}; edges=[]; loops=[]
    for r in L:
        assert len(r)%2==1 and r==inv(r)
        h=len(r)//2; u=r[:h]; x=r[h]
        cur=()
        for y in u:
            nx=cur+(y,)
            if nx not in verts: verts[nx]=len(verts)
            edges.append((verts[cur],y,verts[nx])); cur=nx
        loops.append((verts[cur],x))
    N=len(verts); par=list(range(N))
    def f(a):
        while par[a]!=a: par[a]=par[par[a]]; a=par[a]
        return a
    E=edges+[(v,x,v) for v,x in loops]
    ch=True
    while ch:
        ch=False; nb={}
        for a,x,b in E:
            for (s,t) in ((f(a),f(b)),(f(b),f(a))):
                if (s,x) in nb and f(nb[(s,x)])!=f(t):
                    par[f(nb[(s,x)])]=f(t); ch=True
                else: nb[(s,x)]=t
    Ls=[(f(v),x) for v,x in loops]
    if len(set(Ls))!=len(Ls): return 'loops'
    return 'ok'
if __name__=='__main__':
    n=int(sys.argv[1]); M=int(sys.argv[2]); mode=sys.argv[3] if len(sys.argv)>3 else 'all'
    if mode=='all':
        for m in range(1,M+1):
            res={}
            for w in itertools.product(range(n),repeat=m):
                if any(w[i]==w[i+1] for i in range(m-1)): continue
                L=solve(w,n); v=valid(L,w); res[v]=res.get(v,0)+1
                if v!='ok' and res[v]<3: print('BAD',w,v,L)
            print(m,res,STATS,flush=True)
    else:
        random.seed(int(mode))
        res={}
        for it in range(300):
            w=[random.randrange(n)]
            while len(w)<M:
                x=random.randrange(n)
                if x!=w[-1]: w.append(x)
            L=solve(tuple(w),n); v=valid(L,w); res[v]=res.get(v,0)+1
            if v!='ok': print('BAD',w,v)
        print(res,STATS)
