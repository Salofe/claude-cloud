import itertools, json, sys
K=8
def code_of(r): return sum(r[j]*3**j for j in range(K))
rows=[tuple((c//3**j)%3 for j in range(K)) for c in range(3**K)]
assert all(code_of(rows[c])==c for c in range(3**K))
def P(a,b,c,d): return a+d<=max(b,c)
def ok(r,s): return all(P(r[j],r[j+1],s[j],s[j+1]) for j in range(K-1))
N=len(rows)
succ=[[] for _ in range(N)]; indeg=[0]*N
for i in range(N):
    for k in range(N):
        if ok(rows[i],rows[k]): succ[i].append(k); indeg[k]+=1
B=[c for c in range(N) if indeg[c]>0]
print('B',len(B), 'max indeg', max(indeg))
# forward N: N0=1, N(m+1)(r)=sum_{s in succ r} N(m)(s)
T=[[1]*N]
for m in range(12):
    T.append([sum(T[-1][s] for s in succ[r]) for r in range(N)])
a=[sum(T[m]) for m in range(12)]
print(a)
q=[2,-9,14,-5,-10,13,-6,1]
print('vec rec base k=3 on B', all(sum(q[i]*T[3+i][c] for i in range(8))==0 for c in B))
print('vec rec base k=2 on B', all(sum(q[i]*T[2+i][c] for i in range(8))==0 for c in B))
for m in range(11): print(m, max(T[m][c] for c in B))
# check a(m+1) = sum_s indeg(s) T_m(s)
for m in range(11): assert a[m+1]==sum(indeg[c]*T[m][c] for c in B)
json.dump({'B':B,'indeg':[indeg[c] for c in B],'T':[[T[m][c] for c in B] for m in range(11)],'a':a}, open(sys.argv[1],'w'))
