#!/usr/bin/env python3
"""Kummer check: does n(n-1)...(n-k) divide C(2n,n)?  (k+1 factors)
usage: wit396.py n k
Reports the failing primes (prime, need, have)."""
import sys
from sympy import factorint

def carries(n, p):
    c = 0; cnt = 0
    while n > 0:
        d = n % p
        if 2 * d + c >= p:
            c = 1; cnt += 1
        else:
            c = 0
        n //= p
    return cnt

def check(n, k):
    need = {}
    for i in range(k + 1):
        for p, e in factorint(n - i).items():
            need[p] = need.get(p, 0) + e
    bad = []
    for p, e in sorted(need.items()):
        h = carries(n, p)
        if h < e:
            bad.append((p, e, h))
    return bad

if __name__ == '__main__':
    n = int(sys.argv[1]); k = int(sys.argv[2])
    print(n, k, check(n, k))
