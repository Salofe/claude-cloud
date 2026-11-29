# Direct check that M(t) log t >= 1/3 for 2 <= t <= 1e6 (for t >= 285 use Rosser-Schoenfeld 1962, Theorem 7).
import math
def primes(n):
    s=[True]*(n+1); s[0]=s[1]=False
    for i in range(2,int(n**.5)+1):
        if s[i]:
            for j in range(i*i,n+1,i): s[j]=False
    return [i for i in range(n+1) if s[i]]
M=1.0; worst=9
for p in primes(10**6):
    M*=1-1/p; worst=min(worst,M*math.log(p))   # M is constant on [p, next prime), log t is increasing
print('min of M(t) log t on [2,1e6]:',worst)
