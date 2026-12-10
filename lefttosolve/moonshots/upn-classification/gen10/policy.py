# Reference search policy for "no unitary perfect number has exactly k unitary prime-power parts" (gen10).
# Exact Python reference for the Lean checker; see SPEC.md for the invariants and the proof of every rule.
#
#   usage: python3 -I policy.py k                 full search for k parts, prints steps / per-key counts / survivors
#          python3 -I policy.py k "{'V2':0}"      same with a config override (ablations; keys in CFG below)
#          python3 -I policy.py k --frontier      also computes the chunk frontier and writes chunks.json
#
# A "step" is one tick() call: a node visit, one loop iteration, one trial division or one power enumeration;
# each costs O(1) natural-number operations (+ * / % gcd pow log2 and comparisons).
#
# Two kinds of states (N := 2 P everywhere):
#   STD (j, P, m, D):         j parts remain, all >= m, pairwise coprime prime powers coprime to P, and
#                             prod(1 + x) * D = N * prod(x) over the remaining parts x.
#   DEF (j, P, m, D, r, y0):  j "other" parts remain, all >= m, plus one deferred part y, a power of the prime r
#                             with y >= y0; all j + 1 parts pairwise coprime prime powers coprime to P, and
#                             prod(1 + x) * (1 + y) * D = N * prod(x) * y.
# Root: STD (k, 1, 2, 1).  A state is "refuted" when the search below it records no survivor.
import sys, json
from math import gcd

def _primes_below(n):
    return [p for p in range(2, n) if all(p % d for d in range(2, int(p**0.5) + 1))]

CFG = {
    'PB': 1000,     # trial-division list: all primes below PB (one gcd with their product, then a scan)
    'V2': 1,        # 2-adic node test for states with P even (rule V2)
    'OM': 1,        # omega test (rule OM)
    'COF': 1,       # pivot on the cofactor when it is a certified prime (below nextprime(PB)^2)
    'PVJ': 99,      # pivot only at nodes with j <= PVJ
    'DEFER': 1,     # deferred pivot (rule PVD + all DEF rules); 0 = enumerate powers up to W as in gen9
    'DPV': 1,       # pivot inside DEF states (rule DPV)
    'TB': 10,       # deferral threshold: the first power y of r with y >= 2^TB * B^TP is deferred, where
    'TP': 1,        #   B = c = D / (N - D) + 1 if TC else D
    'TC': 1,
    'LPMIN': 4,     # look for a pivot only if the loop-length proxy Lp exceeds LPMIN
    'PVW': 3,       # pivot iff PVW * (estimated number of pivot children) < Lp
    'DPVW': 1,      # same inside DEF states
    'D1K': 8,       # DEF j = 1: use the x-loop iff it has at most D1K + 1 candidates, else the y-loop
    'Z2': 1,        # j = 2: bound both parts by the TW-type bound Z instead of W (pivot loops, rule Z2)
    'STR': 1,       # j = 2, both parts odd: 2-adic stride for the plain loop (rule STRIDE)
    'TP2': 3,       # exponent TP used when the pivot prime is 2
    'DTW': 1,       # DEF j = 2, P odd, r odd: loop the power of two with the TW bound (rule DTW)
    'D1E': 1,       # DEF j = 1: x runs over multiples of the r-free part of E only
    'YT': 0,        # DEF j = 1 y-loop bound: 1 = D (1 + c), 0 = W(2, D)
    'TWJ': 1,       # start the power-of-two loops of TW / D1 at 2^log2(lower bound) instead of 2
}

def W(j, D):
    """Upper bound for every one of j remaining parts of a STD state with denominator D (rule W)."""
    while j > 1:
        D = D * (1 + (2**j - 1) * D); j -= 1
    return D

def low2(D):
    """Largest power of two dividing D (D < 2^4096); only its being a power of two dividing D is used."""
    return gcd(D, 2**4096)

class Search:
    def __init__(s, cfg=None):
        s.cfg = dict(CFG)
        if cfg: s.cfg.update(cfg)
        s.PL = _primes_below(s.cfg['PB'])
        s.PRIM = 1
        for p in s.PL: s.PRIM *= p
        q = s.cfg['PB']
        while any(q % d == 0 for d in range(2, int(q**0.5) + 1)): q += 1
        s.COFB = q * q                  # a number below COFB with no prime factor below PB is prime
        s.steps = 0; s.lv = {}; s.survivors = []; s.nsurv = 0
        s.maxloop = {}                  # longest single loop per key (fuel needed by the Lean checker)
        s.rec = None                    # optional recorder of (state, cost) for the frontier
        s.guide = None                  # optional guide set (validation c)
        s.cap = None
        s.cut = None                    # optional set of frontier states treated as already refuted
        s.mut = None                    # validation only: name of a deliberately UNSOUND rule variant
    # ------------------------------------------------------------------ bookkeeping
    def tick(s, key):
        s.steps += 1; s.lv[key] = s.lv.get(key, 0) + 1
        if s.cap is not None and s.steps > s.cap: raise OverflowError('step cap')
    def loopmax(s, key, n):
        if n > s.maxloop.get(key, 0): s.maxloop[key] = n
    def survive(s, why, parts):
        s.nsurv += 1
        if len(s.survivors) < 1000: s.survivors.append((why, parts))
    # ------------------------------------------------------------------ rule TD: bounded trial division
    def factor(s, E, excl, y0=1):
        """E >= 1. Returns (r, nf): nf <= number of distinct primes of E other than excl; r = a prime of E
        other than excl (the largest one found), or 0. One gcd, then a scan of the prime list."""
        if excl:
            E //= gcd(E, y0)                        # y0 is a power of excl: removes excl^min(v, e0) at once
            while E % excl == 0: s.tick('strip'); E //= excl
        s.tick('gcd')
        g = gcd(E, s.PRIM); C = E; r = 0; nf = 0
        for p in s.PL:                              # ascending; stops as soon as g is exhausted
            if g == 1: break
            s.tick('td')
            if g % p == 0:
                g //= p; nf += 1; r = p
                while C % p == 0: s.tick('strip'); C //= p
        if C > 1:
            nf += 1                                 # C has a prime factor outside the list
            if s.cfg['COF'] and C < s.COFB * (10**6 if s.mut == 'COF' else 1): r = C   # C is prime (no prime factor below PB, C < nextprime^2)
        return r, nf
    def npow(s, r, lo, hi):
        """cheap estimate of the number of powers of r in [lo, hi] (policy only, no soundness role)"""
        a = hi.bit_length() - max(lo, r).bit_length()
        return 2 + (a // (r.bit_length() - 1) if a > 0 else 0)
    def thr(s, c, D, r):
        """deferral threshold (policy only): powers of the pivot prime >= thr are deferred"""
        cfg = s.cfg
        return 2**cfg['TB'] * (c if cfg['TC'] else D)**(cfg['TP2'] if r == 2 else cfg['TP'])
    def zbound(s, j, N, D, m, y0=None):
        """rule Z2: upper bound for both parts when two parts (STD) / two other parts (DEF) remain; else W"""
        if y0 is None:
            if j != 2 or not s.cfg['Z2']: return W(j, D)
            mm = max(m, D // (N - D) + 1)
            if s.mut == 'Z2': return D * mm // (N * mm - D * (mm + 1)) // 2
            return D * (mm + 1) // (N * mm - D * (mm + 1))
        if j == 2 and s.cfg['Z2']:
            mm = max(m, D // (N - D) + 1)
            A = N * mm * y0 - D * (mm + 1) * (y0 + 1)
            if s.mut == 'DZ2': return D * mm // (N * mm - D * (mm + 1)) // 2
            if A > 0: return D * (mm + 1) * (y0 + 1) // A
        return W(j + 1, D)
    def stride(s, M, Z):
        """rule STRIDE: both remaining parts u, v odd and <= Z, M a power of two dividing (1+u)(1+v):
        then STR := M / gcd(M, H) divides 1 + u and 1 + v, H := the largest power of two <= Z + 1"""
        H = 2**((Z + 1).bit_length() - 1)
        if s.mut == 'STR': H = max(1, H // 8)
        return M // gcd(M, H)
    def gvok(s, Pn, Dn):
        """rule GV: the reduced denominator of a state is coprime to P"""
        return gcd(Dn // gcd(Dn, 2 * Pn), Pn) == 1
    # ------------------------------------------------------------------ STD states
    def node(s, j, P, m, D, ch=()):
        if s.guide is not None and not set(ch) <= s.guide: return
        if s.cut is not None and ('S', j, P, m, D) in s.cut: return
        if s.rec is not None:
            i = len(s.rec); s.rec.append(None); st0 = s.steps; par = s.cur; s.cur = i
            s.node_(j, P, m, D, ch)
            s.cur = par; s.rec[i] = (par, ('S', j, P, m, D), s.steps - st0, list(ch))
        else:
            s.node_(j, P, m, D, ch)
    def node_(s, j, P, m, D, ch):
        s.tick('node'); N = 2 * P; cfg = s.cfg
        if j == 0:
            if D == N: s.survive('S0', sorted(ch))
            return
        if N <= D: return                                           # rule RATIO
        if j == 1: return s.last(P, m, D, ch)                       # rule L1
        if (m + 1)**j * D < N * m**j: return                        # rule FEAS
        if cfg['V2'] and P % 2 == 0 and N % (2**(j + (s.mut == 'V2')) * low2(D)) != 0: return      # rule V2
        if P % 2 == 1 and j == 2: return s.tw(P, m, D, ch)          # rule TW
        if j <= cfg['PVJ']:
            c = D // (N - D) + 1
            Lp = (j * c - m) // 2 if j * c > m else 0               # proxy for the plain loop length
            if Lp > cfg['LPMIN']:
                E = D // gcd(D, N)
                r, nf = s.factor(E, 0)
                if cfg['OM'] and nf > j - (s.mut == 'OM'): return                     # rule OM
                if r:
                    thr = min(s.thr(c, D, r), s.zbound(j, N, D, m)) if cfg['DEFER'] else s.zbound(j, N, D, m)
                    if cfg['PVW'] * s.npow(r, m, thr) < Lp:
                        return s.pivot(j, P, m, D, r, ch)           # rule PV / PVD
        st = 2
        if cfg['STR'] and j == 2 and P % 2 == 0:                    # rule STRIDE (both parts odd)
            L2 = low2(N)
            st = max(2, s.stride(L2 // gcd(L2, D), s.zbound(2, N, D, m) if cfg['Z2'] else W(2, D)))
        s.plain(j, P, m, D, ch, st)                                 # rule PLAIN
    def last(s, P, m, D, ch):
        N = 2 * P
        if D % (N - D) == 0:
            x = D // (N - D)
            if x >= m and gcd(x, P) == 1: s.survive('L1', sorted(ch + (x,)))
    def child(s, j, P, D, x, mn, ch):
        """choose the part x; the child has j - 1 parts, all >= mn"""
        N = 2 * P
        if gcd(x, P) == 1 and (x + 1) * D < N * x and s.gvok(P * x, D * (x + 1)):
            s.node(j - 1, P * x, mn, D * (x + 1), ch + (x,))
    def plain(s, j, P, m, D, ch, st=2):
        N = 2 * P; x = m + (st - 1 - m % st); n = 0                 # first x >= m with st | x + 1
        while True:                                                 # smallest part odd
            s.tick('lp%d%s' % (j, 'o' if P % 2 else 'e')); n += 1
            if (x + 1)**j * D < N * x**j: break
            s.child(j, P, D, x, x + 1, ch); x += st
        s.loopmax('lp', n)
        if P % 2 == 1:                                              # smallest part the power of two
            T = 2; n = 0
            while True:
                s.tick('T%d' % j); n += 1
                if (T + 1)**j * D < N * T**j: break
                if T >= m: s.child(j, P, D, T, T + 1, ch)
                T *= 2
            s.loopmax('T', n)
    def pivot(s, j, P, m, D, r, ch):
        cfg = s.cfg; Wb = s.zbound(j, 2 * P, D, m); y = r; n = 0
        thr = s.thr(D // (2 * P - D) + 1, D, r)
        while True:
            s.tick('pv%d' % j); n += 1
            if y > Wb: break
            if cfg['DEFER'] and y >= thr:
                s.dnode(j - 1, P, m, D, r, y * r if s.mut == 'PVD' else y, ch); break    # rule PVD: all powers >= y at once
            if y >= m: s.child(j, P, D, y, m, ch)
            y *= r
        s.loopmax('pv', n)
    def tw(s, P, m, D, ch):
        """P odd, two parts left: the power of two T and an odd z (rule TW)"""
        N = 2 * P
        cc = D // (N - D) + 1; mm = max(m, cc)
        A = N * mm - D * (mm + 1); B = D * (mm + 1); T = 2; n = 0
        if s.cfg['TWJ'] and cc > 2: T = 2**(cc.bit_length() - 1 + (s.mut == 'TWJ'))   # 2^log2(cc) <= cc; smaller T have no z
        while True:
            s.tick('tw'); n += 1
            if T * A > B: break
            den = N * T - D * (1 + T)
            if den > 0 and (D * (1 + T)) % den == 0:
                z = D * (1 + T) // den
                if z != T and z >= m and T >= m and gcd(z, T) == 1 and gcd(z * T, P) == 1:
                    s.survive('TW', sorted(ch + (z, T)))
            T *= 2
        s.loopmax('tw', n)
    # ------------------------------------------------------------------ DEF states
    def dnode(s, j, P, m, D, r, y0, ch=()):
        if s.guide is not None and not set(ch) <= s.guide: return
        if s.cut is not None and ('D', j, P, m, D, r, y0) in s.cut: return
        if s.rec is not None:
            i = len(s.rec); s.rec.append(None); st0 = s.steps; par = s.cur; s.cur = i
            s.dnode_(j, P, m, D, r, y0, ch)
            s.cur = par; s.rec[i] = (par, ('D', j, P, m, D, r, y0), s.steps - st0, list(ch))
        else:
            s.dnode_(j, P, m, D, r, y0, ch)
    def ispow(s, y, r):
        while y % r == 0: s.tick('pw'); y //= r
        return y == 1
    def dnode_(s, j, P, m, D, r, y0, ch):
        s.tick('dnode'); N = 2 * P; cfg = s.cfg
        if N <= D: return                                           # rule RATIO
        if j == 0:                                                  # rule D0: y = D / (N - D)
            if D % (N - D) == 0:
                y = D // (N - D)
                if y >= y0 + (s.mut == 'D0') and gcd(y, P) == 1 and s.ispow(y, r): s.survive('D0', sorted(ch + (y,)))
            return
        if (m + 1)**j * (y0 + 1) * D < N * m**j * y0: return        # rule DFEAS
        if s.mut == 'DFEAS' and (m + 1)**j * D < N * m**j: return
        if cfg['V2'] and P % 2 == 0 and N % (2**(j + 1 + (s.mut == 'DV2')) * low2(D)) != 0: return     # rule V2 (j + 1 odd parts)
        if j == 1: return s.d1(P, m, D, r, y0, ch)                  # rule D1
        if cfg['DTW'] and j == 2 and P % 2 == 1 and r != 2:         # rule DTW
            cc = D // (N - D) + 1; mm = max(m, cc)
            A = N * mm * y0 - D * (mm + 1) * (y0 + 1)
            if s.mut == 'DTW': return s.dtw(P, m, D, r, y0, cc, N * mm - D * (mm + 1), D * (mm + 1), ch)
            if A > 0: return s.dtw(P, m, D, r, y0, cc, A, D * (mm + 1) * (y0 + 1), ch)
        if cfg['DPV'] and j <= cfg['PVJ']:
            c = D // (N - D) + 1
            Lp = (j * c - m) // 2 if j * c > m else 0
            if Lp > cfg['LPMIN']:
                E = D // gcd(D, N)
                q, nf = s.factor(E, r, y0)
                if cfg['OM'] and nf > j - (s.mut == 'DOM'): return                     # rule OM (primes other than r)
                if q and cfg['DPVW'] * s.npow(q, m, s.zbound(j, N, D, m, y0)) < Lp:
                    return s.dpivot(j, P, m, D, r, y0, q, ch)       # rule DPV
        st = 2
        if cfg['STR'] and j == 2 and (P % 2 == 0 or r == 2):        # rule STRIDE (both other parts odd)
            Z = s.zbound(2, N, D, m, y0)
            if P % 2 == 0:
                L2 = low2(N); M = L2 // gcd(L2, D)
            else:
                M = 2 * y0 // gcd(2 * y0, D)
            st = max(2, s.stride(M, Z))
        s.dplain(j, P, m, D, r, y0, ch, st)                         # rule DPLAIN
    def dchild(s, j, P, D, r, y0, x, mn, ch):
        N = 2 * P
        if s.mut == 'DCHILD' and (x + 1) * (y0 + 1) * D >= N * x * y0: return
        if gcd(x, P) == 1 and x % r != 0 and (x + 1) * D < N * x and s.gvok(P * x, D * (x + 1)):
            s.dnode(j - 1, P * x, mn, D * (x + 1), r, y0, ch + (x,))
    def dplain(s, j, P, m, D, r, y0, ch, st=2):
        N = 2 * P; Ny = N * y0; Dy = D * (y0 + 1)
        if s.mut == 'DPLAIN': Ny = N; Dy = D
        x = m + (st - 1 - m % st); n = 0                            # first x >= m with st | x + 1
        while True:                                                 # smallest other part odd
            s.tick('dlp%d%s' % (j, 'o' if P % 2 else 'e')); n += 1
            if (x + 1)**j * Dy < Ny * x**j: break
            s.dchild(j, P, D, r, y0, x, x + 1, ch); x += st
        s.loopmax('dlp', n)
        if P % 2 == 1 and r != 2:                                   # smallest other part the power of two
            T = 2; n = 0
            while True:
                s.tick('dT%d' % j); n += 1
                if (T + 1)**j * Dy < Ny * T**j: break
                if T >= m: s.dchild(j, P, D, r, y0, T, T + 1, ch)
                T *= 2
            s.loopmax('dT', n)
    def dtw(s, P, m, D, r, y0, cc, A, B, ch):
        """P odd, r odd, others = the power of two T and an odd z: loop T, the child is a DEF state with j = 1"""
        T = 2; n = 0
        if s.cfg['TWJ'] and cc > 2: T = 2**(cc.bit_length() - 1)
        while True:
            s.tick('dtw'); n += 1
            if T * A > B: break
            if T >= m: s.dchild(2, P, D, r, y0, T, m, ch)
            T *= 2
        s.loopmax('dtw', n)
    def dpivot(s, j, P, m, D, r, y0, q, ch):
        Wb = s.zbound(j, 2 * P, D, m, y0); x = q; n = 0
        if s.mut == 'DPV': Wb = D
        while True:
            s.tick('dpv%d' % j); n += 1
            if x > Wb: break
            if x >= m: s.dchild(j, P, D, r, y0, x, m, ch)
            x *= q
        s.loopmax('dpv', n)
    def d1(s, P, m, D, r, y0, ch):
        """one other part x >= m and the deferred y = y0 * r^i:  D (1+x) (1+y) = N x y"""
        N = 2 * P; cfg = s.cfg
        c = D // (N - D) + 1; lo = max(m, c)                        # x >= c since (N-D) x > D
        if y0 * (N - D) > D:
            X = D * (1 + y0) // (y0 * (N - D) - D)                  # y >= y0 forces x <= X
            if s.mut == 'D1X': X = D * y0 // (y0 * (N - D) - D) - 1
            if X < lo: return
            if P % 2 == 1 and r != 2:                               # rule D1T: x is the power of two
                T = 2; n = 0
                if cfg['TWJ'] and lo > 2: T = 2**(lo.bit_length() - 1 + (s.mut == 'D1T'))
                while True:
                    s.tick('d1T'); n += 1
                    if T > X: break
                    if T >= lo: s.d1test(P, D, r, y0, T, ch)
                    T *= 2
                s.loopmax('d1T', n); return
            Eo = D // gcd(D, N)                                     # rule D1X: x is a multiple of Eo
            if s.mut == 'D1E': Eo *= 3
            elif cfg['D1E']:
                Eo //= gcd(Eo, y0)
                while Eo % r == 0: s.tick('strip'); Eo //= r
            else: Eo = 1
            t = (lo + Eo - 1) // Eo
            if X // Eo <= t + cfg['D1K']:
                n = 0
                while True:
                    s.tick('d1x'); n += 1
                    if Eo * t > X: break
                    s.d1test(P, D, r, y0, Eo * t, ch); t += 1
                s.loopmax('d1x', n); return
        Yb = D * (1 + c) if cfg['YT'] else W(2, D)                  # rule D1Y: enumerate y = y0 * r^i <= Yb
        if s.mut == 'D1Y': Yb = D
        y = y0; n = 0
        while True:
            s.tick('d1y'); n += 1
            if y > Yb: break
            den = (N - D) * y - D
            if den > 0 and (D * (1 + y)) % den == 0:
                x = D * (1 + y) // den
                if x >= m and gcd(x, P) == 1 and gcd(x, y) == 1: s.survive('D1Y', sorted(ch + (x, y)))
            y *= r
        s.loopmax('d1y', n)
    def d1test(s, P, D, r, y0, x, ch):
        N = 2 * P
        den = (N - D) * x - D
        if den > 0 and (D * (1 + x)) % den == 0:
            y = D * (1 + x) // den
            if y >= y0 and gcd(x, P) == 1 and gcd(y, P * x) == 1 and s.ispow(y, r):
                s.survive('D1X', sorted(ch + (x, y)))

def run(k, cfg=None, cap=None):
    s = Search(cfg); s.cap = cap
    s.node(k, 1, 2, 1)
    return s

# ---------------------------------------------------------------------- chunk frontier
def frontier(k, cfg=None, big=250000, small=300):
    """Deterministic frontier: run the search recording the cost of every state; a state is EXPANDED when its
    subtree costs more than `big`; a child of an expanded state is a FRONTIER state (one kernel theorem) when
    its subtree costs more than `small`, otherwise it stays inline in the top search.
    Returns (frontier list, top cost) where top cost = total - sum of frontier subtree costs."""
    s = Search(cfg); s.rec = []; s.cur = -1
    s.node(k, 1, 2, 1)
    rec = s.rec
    expanded = [False] * len(rec); fr = []
    for i, (par, st, cost, ch) in enumerate(rec):       # parents precede children in rec
        if par == -1 or expanded[par]:
            if cost > big: expanded[i] = True
            elif cost > small: fr.append((st, cost, ch))
    top = s.steps - sum(c for _, c, _ in fr)
    return s, fr, top

def state_json(st, cost, ch):
    d = {'mode': 'STD' if st[0] == 'S' else 'DEF', 'j': st[1], 'P': str(st[2]), 'm': str(st[3]), 'D': str(st[4]),
         'steps': cost, 'chosen': [str(x) for x in ch]}
    if st[0] == 'D': d['r'] = str(st[5]); d['y0'] = str(st[6])
    return d

if __name__ == '__main__':
    k = int(sys.argv[1])
    cfg = None
    for a in sys.argv[2:]:
        if a.startswith('{'): cfg = eval(a)
    if '--frontier' in sys.argv:
        s, fr, top = frontier(k, cfg)
        print('k', k, 'total steps', s.steps, 'frontier states', len(fr), 'top steps', top,
              'largest chunk', max([c for _, c, _ in fr], default=0))
        # check: the top search with the frontier states cut off costs exactly `top`
        t = Search(cfg); t.cut = set(st for st, _, _ in fr); t.node(k, 1, 2, 1)
        print('top search re-run with cuts:', t.steps, 'survivors', t.nsurv)
        out = {'k': k, 'total_steps': s.steps, 'top_steps': t.steps, 'config': s.cfg,
               'chunks': [state_json(*x) for x in fr]}
        json.dump(out, open('chunks.json' if k == 10 else 'chunks%d.json' % k, 'w'), indent=0)
    else:
        s = run(k, cfg)
    print('k', k, 'total steps', s.steps)
    print('per-key', dict(sorted(s.lv.items())))
    print('longest loops', dict(sorted(s.maxloop.items())))
    print('survivors', s.nsurv)
    for x in s.survivors[:20]: print('  SURVIVOR', x)
