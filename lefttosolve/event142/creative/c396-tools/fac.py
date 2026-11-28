import math, random
def is_prime(n):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % p == 0: return n == p
    d, s = n-1, 0
    while d % 2 == 0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True
def rho(n):
    if n % 2 == 0: return 2
    if n % 3 == 0: return 3
    while True:
        c = random.randrange(1,n); x = y = random.randrange(n); d = 1
        while d == 1:
            x = (x*x+c) % n; y = (y*y+c) % n; y = (y*y+c) % n
            d = math.gcd(abs(x-y), n)
        if d != n: return d
SP=[p for p in range(2,2000) if all(p%q for q in range(2,int(p**.5)+1))]
def factor(n):
    out={}
    for p in SP:
        if p*p>n: break
        while n%p==0: out[p]=out.get(p,0)+1; n//=p
    st=[n] if n>1 else []
    while st:
        m=st.pop()
        if m==1: continue
        if is_prime(m): out[m]=out.get(m,0)+1; continue
        d=rho(m); st.append(d); st.append(m//d)
    return out
def carries(p,n):
    c=0; q=p
    while q<=2*n:
        if q<=2*(n%q): c+=1
        q*=p
    return c
def witness(n,k):
    tot={}
    for i in range(k+1):
        for p,e in factor(n-i).items(): tot[p]=tot.get(p,0)+e
    return all(e<=carries(p,n) for p,e in tot.items())
