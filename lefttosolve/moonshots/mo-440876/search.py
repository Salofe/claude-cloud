#!/usr/bin/env python3
"""mo-440876 search program (10 Dec 2026).

G = W_n = free product of n copies of C2, letters 0..n-1 (shown as a, b, c, ...).
A list of involutions (reflections) is VALID for g when its product is g and its members are pairwise
non-conjugate in the subgroup H they generate (equivalently: they are a free-product basis of H).

Decision procedure for 'the cyclically reduced word w has a valid list' (function basis_product):
  (i)  FULL case: w is the product of a basis of W_supp(w); tested by greedy Whitehead descent with partial
       conjugations (peak reduction, Collins-Zieschang) down to length |supp(w)|;
  (ii) REGION case: choose a nonempty set K of kept positions whose letters multiply to 1 (a closed walk in the
       Cayley tree) such that no deleted letter sits on a wall crossed by the kept walk; the deleted letters,
       read as mirrors (walls), give a shorter cyclically reduced 'bounce word' in the reflection group of the
       region; recurse on it.
  w is IRREDUCIBLE when no region (K nonempty) exists at all.

Usage:  search.py scan <n> <Lmax>      enumerate words up to symmetry, print statistics
        search.py verify               all checks for the counterexample ababcdbadcdc (Lean-style formulation)
"""
import sys, itertools, collections, time
sys.setrecursionlimit(10000)
ALPHA = 'abcdefghijklmnopqrstuvwxyz'

def show(w):
    return ''.join(ALPHA[x] if x < 26 else '(%d)' % x for x in w)

def red(w):
    st = []
    for x in w:
        if st and st[-1] == x: st.pop()
        else: st.append(x)
    return tuple(st)

def cyc_reduce(w):
    st = list(red(w)); i = 0; j = len(st) - 1
    while j - i >= 1 and st[i] == st[j]:
        i += 1; j -= 1
    return tuple(st[i:j + 1])

def relabel(w):
    m = {}; out = []
    for x in w:
        if x not in m: m[x] = len(m)
        out.append(m[x])
    return tuple(out)

def canon(w):
    w = tuple(w); n = len(w)
    if n == 0: return w
    best = None
    for v in (w, w[::-1]):
        for r in range(n):
            c = relabel(v[r:] + v[:r])
            if best is None or c < best: best = c
    return best

def whitehead_min(w):
    """greedy descent by partial conjugations y -> x y x (y in D); returns a word of minimal cyclic length"""
    w = tuple(w); improved = True
    while improved:
        improved = False
        letters = sorted(set(w))
        if len(w) == len(letters): return w
        for x in letters:
            others = [y for y in letters if y != x]
            for mask in range(1, 1 << len(others)):
                D = {others[i] for i in range(len(others)) if mask >> i & 1}
                v = []
                for y in w:
                    if y in D: v.extend((x, y, x))
                    else: v.append(y)
                v = cyc_reduce(v)
                if len(v) < len(w):
                    w = v; improved = True; break
            if improved: break
    return w

def regions(w):
    """yield (mask of kept positions, bounce word) for all valid regions with K nonempty"""
    m = len(w)
    for mask in range(1, 1 << m):
        st = []; edges = set(); walls = []
        for i in range(m):
            x = w[i]
            if mask >> i & 1:
                if st and st[-1] == x: st.pop()
                else:
                    st.append(x); edges.add(tuple(st))
            else:
                wl = tuple(st) + (x,)
                walls.append(wl[:-1] if len(wl) >= 2 and wl[-1] == wl[-2] else wl)
        if st: continue
        if any(e in edges for e in walls): continue
        yield mask, tuple(walls)

memo = {}
def basis_product(w):
    w = canon(w)
    if w in memo: return memo[w]
    k = len(set(w)); res = None
    if len(w) == k: res = ('coxeter',)
    elif len(whitehead_min(w)) == k: res = ('full',)
    else:
        for mask, bw in regions(w):
            if basis_product(bw):
                res = ('region', mask, bw); break
    memo[w] = res
    return res

def has_billiard(w):
    """distinct-mirror billiard of NOTES.md item 3 (every mirror hit at most once)"""
    if len(set(w)) == len(w): return True
    return any(len(set(bw)) == len(bw) for _, bw in regions(w))

def minimal_deletion_stats(w):
    """(number of minimal deletion sets, how many of them are valid distinct-mirror billiards)"""
    m = len(w); best = None; sets = []
    for mask in range(1 << m):          # mask = kept positions
        if red(tuple(w[i] for i in range(m) if mask >> i & 1)) != (): continue
        d = m - bin(mask).count('1')
        if best is None or d < best: best = d; sets = [mask]
        elif d == best: sets.append(mask)
    good = 0
    for mask in sets:
        st = []; edges = set(); walls = []
        for i in range(m):
            x = w[i]
            if mask >> i & 1:
                if st and st[-1] == x: st.pop()
                else: st.append(x); edges.add(tuple(st))
            else:
                wl = tuple(st) + (x,)
                walls.append(wl[:-1] if len(wl) >= 2 and wl[-1] == wl[-2] else wl)
        if not any(e in edges for e in walls) and len(set(walls)) == len(walls): good += 1
    return len(sets), good

def words(n, L):
    seen = set()
    def rec(pre):
        if len(pre) == L:
            if pre[0] != pre[-1]: seen.add(canon(pre))
            return
        for x in range(min(n, max(pre) + 2)):
            if x != pre[-1]: rec(pre + (x,))
    rec((0,))
    return sorted(seen)

def scan(n, Lmax):
    for L in range(2, Lmax + 1):
        ws = words(n, L); fails = []; nobill = []; irr = []; mins = 0; mingood = 0; allgood = 0; somegood = 0
        for w in ws:
            if L <= 13:
                a, b = minimal_deletion_stats(w); mins += a; mingood += b; allgood += (a == b); somegood += (b > 0)
            if not basis_product(w): fails.append(w)
            if not has_billiard(w): nobill.append(w)
            if not any(True for _ in regions(w)): irr.append(w)
        print('n=%d L=%d classes=%d basis_products=%d distinct_mirror_billiards=%d irreducible=%d' %
              (n, L, len(ws), len(ws) - len(fails), len(ws) - len(nobill), len(irr)), flush=True)
        if L <= 13: print('   minimal deletion sets: %d, valid billiards among them: %d; classes with all minimal sets valid: %d, with at least one valid: %d' % (mins, mingood, allgood, somegood))
        if fails: print('   NO VALID LIST:', [show(w) for w in fails])
        if nobill: print('   no distinct-mirror billiard (first 8):', [show(w) for w in nobill[:8]])
        if irr: print('   irreducible (first 8):', [(show(w), 'full basis' if basis_product(w) else 'NOT a basis product') for w in irr[:8]])

# ---------------------------------------------------------------- counterexample checks
W = tuple('abcd'.index(c) for c in 'ababcdbadcdc')

def lean_style_check(w):
    """Lemma C in the form used by the Lean plan: letters are processed from the right end.
    beta_j = True means bounce.  K_j = kept letters at positions >= j (increasing order).
    wallword_j = reverse(K_{j+1}) + [x_j] + K_{j+1}.
    Every beta must satisfy: all bounce, or red(K_1) != [], or some bounce wall equals some inside wall."""
    m = len(w); stats = collections.Counter()
    for mask in range(1 << m):           # bit j set = inside (kept)
        if mask == 0: stats['all bounce'] += 1; continue
        K = [None] * (m + 2); K[m + 1] = ()
        for j in range(m, 0, -1):
            K[j] = ((w[j - 1],) + K[j + 1]) if mask >> (j - 1) & 1 else K[j + 1]
        if red(K[1]) != ():
            stats['kept word not trivial'] += 1; continue
        wall = {j: red(K[j + 1][::-1] + (w[j - 1],) + K[j + 1]) for j in range(1, m + 1)}
        inside = {wall[j] for j in range(1, m + 1) if mask >> (j - 1) & 1}
        if any(wall[j] in inside for j in range(1, m + 1) if not mask >> (j - 1) & 1):
            stats['bounce wall = inside wall'] += 1; continue
        stats['UNREFUTED'] += 1
    return stats

def perm_mul(p, q):      # Lean convention: (p * q) i = p (q i)
    return tuple(p[q[i]] for i in range(len(p)))
def perm_word(word, gens):
    r = tuple(range(len(gens[0])))
    for x in word: r = perm_mul(r, gens[x])
    return r
def sign(p):
    s = 1
    for i in range(len(p)):
        for j in range(i):
            if p[j] > p[i]: s = -s
    return s

def mulw(*ws):
    out = []
    for v in ws:
        for x in v:
            if out and out[-1] == x: out.pop()
            else: out.append(x)
    return tuple(out)

def is_basis(ts):
    """independent test (Nielsen reduction of walls in the tree): reflections given as reduced palindromes"""
    ts = list(ts)
    if len(set(ts)) < len(ts): return False
    changed = True
    while changed:
        changed = False
        for i in range(len(ts)):
            for j in range(len(ts)):
                if i != j:
                    c = mulw(ts[i], ts[j], ts[i])
                    if len(c) < len(ts[j]):
                        ts[j] = c; changed = True
                        if len(set(ts)) < len(ts): return False
    return True

def hurwitz_bfs(w, maxnodes):
    m = len(w); start = set()
    for mask in range(1 << m):
        kept = []; ts = []
        for i in range(m):
            if mask >> i & 1:
                p = mulw(tuple(kept)); ts.append(mulw(p, (w[i],), p[::-1]))
            else: kept.append(w[i])
        if mulw(tuple(kept)) == (): start.add(tuple(ts))
    seen = set(start); dq = collections.deque(start)
    while dq and len(seen) < maxnodes:
        ts = dq.popleft()
        if is_basis(ts): return len(start), len(seen), ts
        for i in range(len(ts) - 1):
            a, b = ts[i], ts[i + 1]
            for new in ((b, mulw(b, a, b)), (mulw(a, b, a), a)):
                nt = ts[:i] + new + ts[i + 2:]
                if nt not in seen: seen.add(nt); dq.append(nt)
    return len(start), len(seen), None

def verify():
    print('counterexample candidate w =', show(W), '= u^2 v^-1 u^-1 v^2 with u = ab, v = dc; n = 4')
    print('decision procedure:', basis_product(W), '(None = no valid list); whitehead_min length',
          len(whitehead_min(W)), '; regions:', sum(1 for _ in regions(W)))
    st = lean_style_check(W)
    print('Lemma C (Lean-style, 4096 bounce/inside patterns):', dict(st))
    assert st['UNREFUTED'] == 0 and st['all bounce'] == 1
    # S_4 certificate for the full case
    A, B, C, D = (0, 1, 3, 2), (0, 2, 1, 3), (0, 1, 3, 2), (3, 1, 2, 0)
    g = [A, B, C, D]
    assert all(perm_mul(p, p) == (0, 1, 2, 3) and sign(p) == -1 for p in g)
    assert perm_word(W, g) == (0, 1, 2, 3)
    x, z = perm_word((0, 1), g), perm_word((2, 3), g)
    assert perm_mul(x, z) != perm_mul(z, x)
    print('S_4 certificate: rho(a)=(2 3), rho(b)=(1 2), rho(c)=(2 3), rho(d)=(0 3): all odd involutions, rho(w)=1,',
          'rho(ab)=%s and rho(cd)=%s do not commute' % (x, z))
    # optional S_5 representation separating all nontrivial kept words from 1 (alternative to normal forms)
    T = [(3, 1, 2, 0, 4), (0, 3, 2, 1, 4), (1, 0, 2, 4, 3), (0, 1, 3, 2, 4)]
    kept = set()
    for mask in range(1, 1 << 12):
        k = red(tuple(W[i] for i in range(12) if mask >> i & 1))
        if k: kept.add(k)
    assert all(perm_mul(p, p) == (0, 1, 2, 3, 4) for p in T)
    assert all(perm_word(k, T) != (0, 1, 2, 3, 4) for k in kept)
    print('S_5 separation: theta(a)=(0 3), theta(b)=(1 3), theta(c)=(0 1)(3 4), theta(d)=(2 3) maps all',
          len(kept), 'nontrivial reduced kept words to non-identity permutations')
    # independent cross-checks (no theory): Hurwitz orbit BFS with Nielsen basis test
    for s in ['abacad', 'ababcbad', 'ababcbacdc', 'abcabcabc']:
        r = hurwitz_bfs(tuple('abcd'.index(c) for c in s), 20000)
        print('control %s: start factorizations %d, explored %d, valid list %s' %
              (s, r[0], r[1], [show(t) for t in r[2]] if r[2] else None))
    t0 = time.time(); r = hurwitz_bfs(W, 300000)
    print('target %s: start factorizations %d, explored %d Hurwitz-equivalent factorizations, valid list %s (%.0f s)' %
          (show(W), r[0], r[1], r[2], time.time() - t0))

if __name__ == '__main__':
    if len(sys.argv) >= 4 and sys.argv[1] == 'scan': scan(int(sys.argv[2]), int(sys.argv[3]))
    elif len(sys.argv) >= 2 and sys.argv[1] == 'verify': verify()
    else: print(__doc__)
