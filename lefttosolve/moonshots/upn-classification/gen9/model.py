# Python model of the Lean checker for k-part unitary perfect number exclusion (gen9).
# Mirrors the Lean definitions exactly (same branch order, same tests) so step counts transfer.
# usage: python3 -I model.py k [opts as python dict]
import sys, time
from math import gcd

PR = [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def v2(x):
    c = 0
    while x > 0 and x % 2 == 0: x //= 2; c += 1
    return c

def oddpart(E):
    while E > 0 and E % 2 == 0: E //= 2
    return E

def W(j, D):
    # W 1 D = D ; W (j+1) D = W j (D * (1 + (2^(j+1) - 1) * D))
    while j > 1:
        D = D * (1 + (2**j - 1) * D); j -= 1
    return D

class M:
    def __init__(s, opt):
        s.o = opt; s.steps = 0; s.lv = {}; s.sols = []; s.maxeval = 0
    def t(s, k, n=1):
        s.steps += n; s.lv[k] = s.lv.get(k, 0) + n
    def gv(s, Pn, Dn):
        return gcd(Dn // gcd(Dn, 2 * Pn), Pn) == 1
    def node(s, j, P, m, D, ch):
        N = 2 * P
        s.t('node')
        if j == 0:
            if D == N: s.sols.append(ch)
            return
        if j == 1:
            if D < N and D % (N - D) == 0:
                e = D // (N - D)
                if e >= m and gcd(e, P) == 1: s.sols.append(ch + [e])
            return
        # feasibility: min part >= m
        if (m + 1) ** j * D < N * m ** j: return
        podd = P % 2 == 1
        if podd and j == 2: return s.tw(P, m, D, ch)
        J = j - 1 if podd else j
        if J == 2 or (s.o.get('pvall') and j >= 2):
            E = D // gcd(D, N); Eo = oddpart(E)
            C = Eo; cnt = 0; r = 0
            if s.o.get('with2'): C = E
            for p in ([2] if s.o.get('with2') else []) + PR:
                s.t('td')
                if C % p == 0:
                    cnt += 1; r = p
                    while C % p == 0: C //= p
            if not s.o.get('noom') and cnt + (1 if C > 1 else 0) > J: return
            if s.o.get('cof') and 1 < C < 10201: r = C
            if r > 0:
                return s.pivot(j, P, m, D, ch, r)
        s.plain(j, P, m, D, ch)
    def child(s, j, P, D, x, mn, ch):
        N = 2 * P
        if s.o.get('v2') and P % 2 == 0:
            r = v2(P) + 1 - v2(D)
            if v2(x + 1) + (j - 1) > r: return
        if gcd(x, P) == 1 and (x + 1) * D < N * x and s.gv(P * x, D * (x + 1)):
            s.node(j - 1, P * x, mn, D * (x + 1), ch + [x])
    def plain(s, j, P, m, D, ch):
        N = 2 * P
        x = m if m % 2 == 1 else m + 1
        Ta = 2 ** (v2(D) + j - 2)
        while True:
            s.t('lp%d' % j)
            if s.o.get('v2ta') and P % 2 == 1:
                f = max(x, Ta)
                if (x + 1) ** (j - 1) * (f + 1) * D < N * x ** (j - 1) * f: break
            elif (x + 1) ** j * D < N * x ** j: break
            s.child(j, P, D, x, x + 1, ch)
            x += 2
        if P % 2 == 1:
            T = 2
            if s.o.get('v2'): T = max(2, 2 ** (v2(D) + j - 2))
            while T < m: s.t('dbl'); T *= 2
            while True:
                s.t('T%d' % j)
                if (T + 1) ** j * D < N * T ** j: break
                s.child(j, P, D, T, T + 1, ch)
                T *= 2
    def pivot(s, j, P, m, D, ch, r):
        N = 2 * P
        Wb = W(j, D)
        y = r
        while y <= Wb:
            s.t('pv%d' % j)
            if y >= m: s.child(j, P, D, y, m, ch)
            y *= r
    def tw(s, P, m, D, ch):
        N = 2 * P
        if N <= D: return
        cc = D // (N - D) + 1
        E = D // gcd(D, N); Eo = oddpart(E)
        mm = max(m, cc, 1 if s.o.get('noeo') else Eo)
        A = N * mm - D * (mm + 1); B = D * (mm + 1)
        T = 2
        if s.o.get('v2'):
            T = max(2, 2 ** v2(D))
        if s.o.get('twlog'):
            # jump to the largest power of two <= cc (one log2)
            T = max(T, 2 ** (cc.bit_length() - 1))
        while True:
            s.t('tw')
            if T * A > B: break
            if T >= m and (N - D) * T > D:
                den = (N - D) * T - D
                if (D * (1 + T)) % den == 0:
                    z = D * (1 + T) // den
                    if z >= m and z != T and gcd(z, T) == 1 and gcd(z * T, P) == 1:
                        s.sols.append(ch + [z, T])
            T *= 2

if __name__ == '__main__':
    k = int(sys.argv[1]); opt = eval(sys.argv[2]) if len(sys.argv) > 2 else {}
    s = M(opt); t0 = time.time()
    s.node(k, 1, 2, 1, [])
    print('k', k, opt, 'steps', s.steps, dict(sorted(s.lv.items())), 'sols', len(s.sols), '%.1fs' % (time.time() - t0))
    for x in s.sols[:30]: print('  SOL', sorted(x))
