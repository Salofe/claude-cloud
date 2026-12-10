# Sanity check of the charge statements (Zhang 2610.34038, identity (2.1) and total charge >= 2|E|)
# in exactly the form used in the Lean hypotheses.
import itertools, random, sys
from fractions import Fraction as Fr
def rdu_free(H):
    seen={}
    Hl=list(H)
    for i,A in enumerate(Hl):
        for B in Hl[i+1:]:
            if not (A&B):
                U=A|B
                if U in seen: return False
                seen[U]=1
    return True
def charge(H,n):
    Hs=set(H)
    def d(p): return sum(1 for e in H if p<=e)
    def w(x,y): return sum(1 for e in H if x in e and y not in e and ((e-{x})|{y}) in Hs)
    tot=Fr(0); per={}
    for E in H:
        c=Fr(0)
        for p in itertools.combinations(sorted(E),2):
            c+=Fr(1,d(frozenset(p)))
        for x in range(n):
            for y in range(n):
                if x in E and y not in E and ((E-{x})|{y}) in Hs:
                    c+=Fr(1,2*w(x,y))
        per[E]=c; tot+=c
    return tot,per
def test(H,n,name):
    H=[frozenset(e) for e in H]
    assert rdu_free(H), name
    tot,per=charge(H,n)
    ok1 = tot <= 2*(n*(n-1)//2)
    ok2 = 2*len(H) <= tot
    print(name,'n',n,'|H|',len(H),'total charge',tot,'<=2C(n,2):',ok1,' >=2|H|:',ok2,' min C(E)=',min(per.values()) if per else None)
    return ok1 and ok2
ok=True
ok&=test(list(itertools.combinations(range(5),3)),5,'K5^3')
# star with centre 0 on n=8 plus a triple
ok&=test([(0,a,b) for a,b in itertools.combinations(range(1,8),2)]+[(1,2,3),(4,5,6)],8,'star+matching')
# Remark 3.6 example H_m, m=10: a=0,b=1,c=2,r=3, A=4..13, B=14..23, u=14
m=10; A=list(range(4,4+m)); B=list(range(4+m,4+2*m)); u=B[0]
Hm=[(0,1,2),(0,1,3),(1,2,u),(0,3,u),(1,3,u)]+[(0,1,x) for x in A]+[(0,2,y) for y in B]+[(0,x,y) for x in A for y in B]
ok&=test(Hm,4+2*m,'Remark3.6 H_10')
random.seed(5)
for trial in range(400):
    n=random.choice([6,7,8,9])
    alls=[frozenset(c) for c in itertools.combinations(range(n),3)]
    random.shuffle(alls)
    H=[]; 
    for e in alls:
        if random.random()<random.choice([0.3,0.6,1.0]):
            if rdu_free(H+[e]): H.append(e)
    tot,per=charge(H,n)
    if not (2*len(H)<=tot<=n*(n-1)):
        print('VIOLATION',n,sorted(map(sorted,H)),tot); ok=False
print('all ok' if ok else 'PROBLEM')
