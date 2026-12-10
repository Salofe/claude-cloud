import sys, json
from math import lcm
# input: K and patterns p_k (list of ±1, length L_k), eps_k(0)=1, eps_k(j)=p_k[(j-1)%L_k]
K=int(sys.argv[1]); pats=json.loads(sys.argv[2]); mode=sys.argv[3] if len(sys.argv)>3 else 'test'
def eps(k,j):
    p=pats[k-1]; return 1 if j==0 else p[(j-1)%len(p)]
def pmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y: r[i+j]+=x*y
    return r
def trunc(k):
    L=len(pats[k-1]); out=[]
    for m in range(k*L+1):
        if m%k==0:
            out.append(eps(k,m//k) if m<k*L else eps(k,L)-eps(k,0))
        else: out.append(0)
    return out
N=[1]
for k in range(K,0,-1): N=pmul(trunc(k),N)
T=1
for k in range(1,K+1): T=lcm(T,k*len(pats[k-1]))
num=pmul([1]+[0]*(T-1)+[-1],N)
# divide by D = prod (1 - x^{q})
R=num[:]
for k in range(1,K+1):
    q=k*len(pats[k-1])
    # divide R by (1 - x^q): S with S - shift(S,q) = R  => S[n]=R[n]+S[n-q]
    S=[0]*len(R)
    for n in range(len(R)):
        S[n]=R[n]+(S[n-q] if n>=q else 0)
    # remainder check: top q coefficients must vanish appropriately: S has degree len(R)-1-q
    assert all(v==0 for v in S[len(R)-q:]), 'not divisible'
    R=S[:len(R)-q]
while len(R)>1 and R[-1]==0: R.pop()
if len(R)<T: R=R+[0]*(T-len(R))
M=len(R)
# check coefficients
c=[0]*(M)
for n in range(M): c[n]=R[n]+(c[n-T] if n>=T else 0)
assert all(abs(v)<=1 for v in c), 'bad coeffs'
print('T',T,'M',M,file=sys.stderr)
L=lambda l:'['+', '.join(str(x) for x in l)+']'
pat_cases='\n'.join(f'  | {k} => {L(pats[k-1])}' for k in range(1,K+1))
qs=[k*len(pats[k-1]) for k in range(1,K+1)]
dchain='sgpR'
for q in reversed(qs): dchain=f'(sgpSub {q} {dchain})'
nchain='[1]'
for k in range(K,0,-1): nchain=f'(sgpMul (sgpTrunc {k} (sgpPer {k}) (sgpEps {k})) {nchain})'
B=max(len(N)+T,len(R)+sum(qs))+2
open('inst.txt','w').write(json.dumps(dict(T=T,M=M)))
print(f'''
def sgpPat : ℕ → List ℤ
{pat_cases}
  | _ => [1]

def sgpPer (k : ℕ) : ℕ := (sgpPat k).length

def sgpEps (k j : ℕ) : ℤ := if j = 0 then 1 else (sgpPat k).getD ((j - 1) % sgpPer k) 1

def sgpR : List ℤ := {L(R)}

def sgpN : List ℤ := {nchain}

set_option maxRecDepth 100000 in
theorem sgp_identity : sgpPad {B} (sgpSub {T} sgpN) = sgpPad {B} {dchain} := by decide +kernel
''')
