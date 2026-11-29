import itertools
def digits(c): return [c//27%3, c//9%3, c//3%3, c%3]
def unimodal(r):
    for p in range(4):
        if all(r[i]<=r[j] for i in range(4) for j in range(4) if i<=j<=p) and all(r[j]<=r[i] for i in range(4) for j in range(4) if p<=i<=j):
            return True
    return False
U=[c for c in range(81) if unimodal(digits(c))]
mask=sum(1<<c for c in U)
le=lambda c,d: all(x<=y for x,y in zip(digits(c),digits(d)))
N={}
for k in range(10):
    for c in range(81):
        if c not in U: N[(k,c)]=0
        elif k==0: N[(k,c)]=1
        else: N[(k,c)]=sum(N[(k-1,d)] for d in U if le(c,d) and d!=c)
assert all(N[(9,c)]==0 for c in range(81))
rows=['['+', '.join(str(N[(k,c)]) for k in range(9))+']' for c in range(81)]
print('MASK', mask)
print('NTAB')
print('  [' + ',\n   '.join(rows) + ']')
print('D', [sum(N[(k,c)] for c in range(81)) for k in range(9)])
