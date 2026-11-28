#!/usr/bin/env python3
"""Kummer check: does n(n-1)...(n-k) (k+1 factors) divide C(2n,n)?  No dependencies.
usage: wit396.py n k
Prints the failing primes as (prime, needed exponent, carries when adding n+n in that base)."""
import sys, math, random


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho(n):
    if n % 2 == 0:
        return 2
    while True:
        c = random.randrange(1, n)
        x = y = random.randrange(n)
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d


def factor(n, out):
    if n == 1:
        return out
    if is_prime(n):
        out[n] = out.get(n, 0) + 1
        return out
    d = rho(n)
    factor(d, out)
    factor(n // d, out)
    return out


def carries(n, p):
    c = 0
    cnt = 0
    while n > 0:
        d = n % p
        if 2 * d + c >= p:
            c = 1
            cnt += 1
        else:
            c = 0
        n //= p
    return cnt


def check(n, k):
    need = {}
    for i in range(k + 1):
        factor(n - i, need)
    return [(p, e, carries(n, p)) for p, e in sorted(need.items()) if carries(n, p) < e]


if __name__ == '__main__':
    n = int(sys.argv[1])
    k = int(sys.argv[2])
    bad = check(n, k)
    print('n', n, 'k', k, 'WITNESS' if not bad else 'fails at ' + str(bad))
