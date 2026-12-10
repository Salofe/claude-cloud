#!/usr/bin/env python3
# review1_verify.py -- referee's independent exact verifier for "no monostable simplex in dimension nine".
#
# Written from the CLAIM only (NOTES.md), sharing no code with sdp.py / certs.py / validate.py.
# Default run is pure Python (integers and fractions.Fraction only, no floating point decides anything):
#     nice -n 15 python3 -I review1_verify.py            (about 3 to 6 minutes, one core)
# Optional floating point cross-check with a different solver than the authors used (needs cvxpy + SCS):
#     nice -n 15 python3 -I review1_verify.py --sdp
#
# Sections
#   L1  Lemma 1 (stability criterion) tested exactly against two independent geometric computations:
#         (D) projection of the centroid by a KKT system, weights inside the facet;
#         (A) facet area vectors from generalized cross products, Minkowski relation, outward orientation.
#       Includes constructed boundary cases (projection exactly on the relative boundary of a facet).
#   L2  Lemma 2: strict norm increase along every falling option, at least one stable facet,
#       pattern set = plane trees: Dyck words vs brute force over all 9! increasing parent arrays vs
#       the literal condition of NOTES.md vs certs10.json; 719 shapes; exhaustive and random relabelling.
#   L3  Lemma 3 / certificates: every certificate checked by four exact tests in three coordinate systems.
#   C   Controls: an explicit integer 10-simplex that IS monostable (direct exact geometry), its falling tree,
#       and the proof that no certificate can exist for that 11-node pattern (the method does not over-prove).
import sys, json, os, random, math, itertools
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
RNG = random.Random(20261210)
FAIL = []
def check(cond, msg):
    if not cond:
        FAIL.append(msg); print('  FAIL:', msg)
    return cond

# ----------------------------------------------------------------------------- exact linear algebra
def det(M):
    n = len(M); A = [[Fr(x) for x in r] for r in M]; s = Fr(1)
    for k in range(n):
        piv = next((r for r in range(k, n) if A[r][k] != 0), None)
        if piv is None: return Fr(0)
        if piv != k: A[k], A[piv] = A[piv], A[k]; s = -s
        s *= A[k][k]
        for r in range(k + 1, n):
            if A[r][k] != 0:
                f = A[r][k] / A[k][k]
                for c in range(k + 1, n): A[r][c] -= f * A[k][c]
    return s

def int_det(M):
    # Bareiss with row pivoting, exact for integer matrices
    n = len(M); A = [r[:] for r in M]; sign = 1; prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((r for r in range(k + 1, n) if A[r][k] != 0), None)
            if sw is None: return 0
            A[k], A[sw] = A[sw], A[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]

def solve(A, b):
    # unique solution of a square system over Q, or None if singular
    n = len(A); M = [[Fr(x) for x in A[i]] + [Fr(b[i])] for i in range(n)]
    for k in range(n):
        piv = next((r for r in range(k, n) if M[r][k] != 0), None)
        if piv is None: return None
        M[k], M[piv] = M[piv], M[k]
        pk = M[k][k]; M[k] = [x / pk for x in M[k]]
        for r in range(n):
            if r != k and M[r][k] != 0:
                f = M[r][k]; M[r] = [x - f * z for x, z in zip(M[r], M[k])]
    return [M[i][n] for i in range(n)]

def inverse(A):
    n = len(A); M = [[Fr(x) for x in A[i]] + [Fr(int(i == j)) for j in range(n)] for i in range(n)]
    for k in range(n):
        piv = next((r for r in range(k, n) if M[r][k] != 0), None)
        if piv is None: return None
        M[k], M[piv] = M[piv], M[k]
        pk = M[k][k]; M[k] = [x / pk for x in M[k]]
        for r in range(n):
            if r != k and M[r][k] != 0:
                f = M[r][k]; M[r] = [x - f * z for x, z in zip(M[r], M[k])]
    return [row[n:] for row in M]

def dot(a, b): return sum(x * z for x, z in zip(a, b))

# ----------------------------------------------------------------------------- L1: geometry
def gradients(V):
    # barycentric coordinate functions lambda_i(x) = <g_i, x> + c_i with lambda_i(v_j) = delta_ij
    n = len(V); d = n - 1
    X = inverse([list(V[j]) + [1] for j in range(n)])       # column i of X is (g_i, c_i)
    if X is None: return None
    g = [[X[r][i] for r in range(d)] for i in range(n)]; c = [X[d][i] for i in range(n)]
    return g, c

def direct_weights(V, i):
    # (D) weights mu_k (k != i, sum 1) of the orthogonal projection of the centroid onto aff(facet i),
    # from the KKT system of  min |G - sum mu_k v_k|^2  s.t. sum mu_k = 1.
    n = len(V); d = n - 1
    G = [sum(V[j][c] for j in range(n)) / Fr(n) for c in range(d)]
    idx = [k for k in range(n) if k != i]
    K = [[dot(V[a], V[b]) for b in idx] + [1] for a in idx] + [[1] * d + [0]]
    rhs = [dot(V[a], G) for a in idx] + [1]
    sol = solve(K, rhs)
    mu = dict(zip(idx, sol[:d]))
    p = [sum(mu[k] * V[k][c] for k in idx) for c in range(d)]
    r = [G[c] - p[c] for c in range(d)]
    for a in idx:                                           # G - p is orthogonal to the facet directions
        assert dot(r, [V[a][c] - V[idx[0]][c] for c in range(d)]) == 0
    return mu

def lean_stable(V, i):
    # literal transcription of StableFacet in lean/statement.lean:  exists w with w_i = 0, w_j > 0 (j != i),
    # sum_j w_j = 1 and  sum_c (G_c - sum_l w_l v_l c) (v_j c - v_k c) = 0  for all j, k != i.
    # For affinely independent vertices the equalities determine w uniquely, so the predicate holds iff that w is positive.
    n = len(V); d = n - 1
    G = [sum(V[l][c] for l in range(n)) / Fr(n) for c in range(d)]
    idx = [k for k in range(n) if k != i]; k0 = idx[-1]
    rows = []; rhs = []
    for j in idx[:-1]:
        e = [V[j][c] - V[k0][c] for c in range(d)]
        rows.append([dot(V[l], e) for l in idx]); rhs.append(dot(G, e))
    rows.append([1] * d); rhs.append(1)
    w = solve(rows, rhs)
    assert w is not None                                    # uniqueness of w
    r = [G[c] - sum(w[t] * V[l][c] for t, l in enumerate(idx)) for c in range(d)]
    for j in idx:
        for k in idx: assert sum(r[c] * (V[j][c] - V[k][c]) for c in range(d)) == 0
    return all(x > 0 for x in w)

def area_vectors(V):
    # (A) outward area vectors: generalized cross product of the edge vectors of facet i, scaled so that
    # |N_i| = (d-1)! * area(facet i); orientation fixed by <N_i, v_i - f_0> < 0.
    n = len(V); d = n - 1; out = []
    for i in range(n):
        idx = [k for k in range(n) if k != i]
        E = [[V[k][c] - V[idx[0]][c] for c in range(d)] for k in idx[1:]]    # (d-1) x d
        N = [(-1) ** c * det([[row[cc] for cc in range(d) if cc != c] for row in E]) for c in range(d)]
        s = dot(N, [V[i][c] - V[idx[0]][c] for c in range(d)])
        assert s != 0
        if s > 0: N = [-x for x in N]
        out.append(N)
    return out

def analyse(V, want_area=True):
    n = len(V); d = n - 1
    gc = gradients(V)
    if gc is None: return None
    g, c = gc
    Gm = [[dot(g[i], g[j]) for j in range(n)] for i in range(n)]
    ok = True
    ok &= all(sum(g[i][cc] for i in range(n)) == 0 for cc in range(d))               # sum g_i = 0
    ok &= all(Gm[i][i] > 0 for i in range(n))                                        # g_i != 0
    ok &= all(g[i] != g[j] for i in range(n) for j in range(i))                      # pairwise different
    Gc = [sum(V[j][cc] for j in range(n)) / Fr(n) for cc in range(d)]
    ok &= all(dot(g[i], Gc) + c[i] == Fr(1, n) for i in range(n))                    # lambda_i(G) = 1/(d+1)
    st_gram = [all(Gm[i][j] < Gm[i][i] for j in range(n) if j != i) for i in range(n)]
    st_dir = []; mus = []
    st_lean = [lean_stable(V, i) for i in range(n)]
    for i in range(n):
        mu = direct_weights(V, i); mus.append(mu)
        st_dir.append(all(x > 0 for x in mu.values()))
        # the formula in the proof of Lemma 1, exactly
        ok &= all(mu[j] == (Gm[i][i] - Gm[i][j]) / (n * Gm[i][i]) for j in mu)
    st_area = None
    if want_area:
        N = area_vectors(V)
        ok &= all(sum(N[i][cc] for i in range(n)) == 0 for cc in range(d))           # Minkowski
        vol = abs(det([[V[k][cc] - V[0][cc] for cc in range(d)] for k in range(1, n)]))   # d! * volume
        ok &= all([vol * x for x in g[i]] == [-x for x in N[i]] for i in range(n))   # N_i = - d! Vol g_i
        st_area = [all(dot(N[i], N[j]) < dot(N[i], N[i]) for j in range(n) if j != i) for i in range(n)]
    # Lemma 2 ingredients: every falling option strictly increases the norm; a facet of maximal norm is stable
    for i in range(n):
        for j in range(n):
            if j != i and Gm[i][j] >= Gm[i][i]: ok &= Gm[j][j] > Gm[i][i]
    mx = max(Gm[i][i] for i in range(n))
    ok &= all(st_gram[i] for i in range(n) if Gm[i][i] == mx)
    ok &= st_lean == st_dir                                  # the Lean predicate is the direct geometric test
    return dict(ok=ok, gram=st_gram, direct=st_dir, area=st_area, lean=st_lean, G=Gm, mu=mus, g=g)

def random_simplex(d, kind):
    while True:
        V = [[RNG.randint(-12, 12) for _ in range(d)] for _ in range(d + 1)]
        if kind == 1:
            for v in V: v[0] *= 9                    # elongated
        if kind == 2:
            for k, v in enumerate(V): v[k % d] += 40 * (k % 3)   # skew
        if det([[V[k][c] - V[0][c] for c in range(d)] for k in range(1, d + 1)]) != 0: return V

def section_L1(quick):
    print('L1. Lemma 1 against direct geometry (exact rational arithmetic)')
    tot = mism = 0; minstab = {}
    plan = {2: 400, 3: 400, 4: 300, 5: 200, 6: 150, 7: 100, 8: 80, 9: 120, 10: 40}
    if quick: plan = {d: max(10, k // 10) for d, k in plan.items()}
    for d, cnt in plan.items():
        for t in range(cnt):
            V = random_simplex(d, t % 3)
            R = analyse(V, want_area=(d <= 7 or t % 4 == 0))
            tot += 1
            bad = (not R['ok']) or R['gram'] != R['direct'] or (R['area'] is not None and R['area'] != R['gram'])
            mism += bad
            k = sum(R['direct']); minstab[d] = min(minstab.get(d, 99), k)
    check(mism == 0, 'Lemma 1 mismatch on random simplices')
    print('  random integer simplices: %d, mismatches (Gram criterion vs KKT projection vs Lean predicate vs area vectors, and all identities): %d' % (tot, mism))
    print('  least number of stable facets seen, by dimension:', minstab)
    check(all(minstab[d] >= 2 for d in minstab if d <= 9), 'a simplex with one stable facet in d <= 9 was found')
    # boundary cases: <g_0, g_1> = |g_0|^2 exactly, so the projection onto facet 0 has weight 0 at vertex 1
    nb = bad = 0
    for d in range(2, 10):
        for _ in range(3 if quick else 12):
            while True:
                g = [None] * (d + 1)
                for i in [0] + list(range(2, d + 1)): g[i] = [Fr(RNG.randint(-6, 6)) for _ in range(d)]
                n0 = dot(g[0], g[0])
                if n0 == 0: continue
                s = [sum(g[i][c] for i in range(2, d + 1)) for c in range(d)]
                al = (-2 * n0 - dot(g[0], s)) / n0
                g[2] = [g[2][c] + al * g[0][c] for c in range(d)]
                g[1] = [-sum(g[i][c] for i in range(d + 1) if i != 1) for c in range(d)]
                A = [g[i] + [Fr(1, d + 1)] for i in range(d + 1)]
                X = inverse(A)
                if X is None: continue
                V = [[X[c][j] for c in range(d)] for j in range(d + 1)]
                break
            R = analyse(V, want_area=(d <= 6))
            nb += 1
            good = R['ok'] and R['G'][0][1] == R['G'][0][0] and R['mu'][0][1] == 0
            good &= (R['gram'][0] is False) and (R['direct'][0] is False) and R['gram'] == R['direct']
            good &= (R['area'] is None or R['area'] == R['gram'])
            # the facet is unstable ONLY because of the boundary: all other weights of the projection positive?
            bad += (not good)
    check(bad == 0, 'boundary case mismatch')
    print('  constructed boundary cases (projection exactly on the relative boundary): %d, mismatches: %d' % (nb, bad))

# ----------------------------------------------------------------------------- L2: patterns
def dyck_patterns(n):
    # plane trees with n nodes from balanced bracket words with n-1 pairs; returns parent tuples (None for the root)
    out = []
    def rec(word, o, c):
        if o == n - 1 and c == n - 1:
            par = [None]; st = [0]
            for ch in word:
                if ch == '(':
                    par.append(st[-1]); st.append(len(par) - 1)
                else: st.pop()
            out.append(tuple(par)); return
        if o < n - 1: rec(word + '(', o + 1, c)
        if c < o: rec(word + ')', o, c + 1)
    rec('', 0, 0)
    return out

def dfs_is_identity(par):
    n = len(par); ch = [[] for _ in range(n)]
    for i in range(1, n): ch[par[i]].append(i)
    order = []; st = [0]
    while st:
        u = st.pop(); order.append(u); st.extend(reversed(ch[u]))
    return order == list(range(n))

def literal_condition(par):
    # NOTES.md: par(i) < i and par(i) is an ancestor-or-self of i-1
    for i in range(1, len(par)):
        if not (0 <= par[i] < i): return False
        a = i - 1
        while a is not None and a != par[i]: a = par[a]
        if a is None: return False
    return True

def preorder_relabel(parent, root, rng=None):
    n = len(parent); ch = [[] for _ in range(n)]
    for v in range(n):
        if v != root: ch[parent[v]].append(v)
    new = {}; st = [root]
    while st:
        u = st.pop(); new[u] = len(new)
        cs = ch[u][:]
        if rng: rng.shuffle(cs)
        else: cs.reverse()
        st.extend(cs)
    if len(new) != n: return None, None                     # not a tree towards root
    pat = [None] * n
    for v in range(n):
        if v != root: pat[new[v]] = new[parent[v]]
    return tuple(pat), new

def canon(par):
    n = len(par); ch = [[] for _ in range(n)]
    for i in range(1, n): ch[par[i]].append(i)
    def enc(u): return '(' + ''.join(sorted(enc(c) for c in ch[u])) + ')'
    return enc(0)

def a000081(N):
    a = [0, 1]
    for n in range(1, N):
        s = 0
        for k in range(1, n + 1):
            s += sum(dd * a[dd] for dd in range(1, k + 1) if k % dd == 0) * a[n - k + 1]
        a.append(s // n)
    return a

def prufer_tree(n, rng):
    seq = [rng.randrange(n) for _ in range(n - 2)]
    deg = [1] * n
    for x in seq: deg[x] += 1
    adj = [[] for _ in range(n)]
    for x in seq:
        leaf = min(v for v in range(n) if deg[v] == 1)
        adj[leaf].append(x); adj[x].append(leaf); deg[leaf] -= 1; deg[x] -= 1
    u, w = [v for v in range(n) if deg[v] == 1]
    adj[u].append(w); adj[w].append(u)
    root = rng.randrange(n); parent = [None] * n; seen = {root}; st = [root]
    while st:
        x = st.pop()
        for z in adj[x]:
            if z not in seen: seen.add(z); parent[z] = x; st.append(z)
    return parent, root

def lean_gen(n):
    # transcription of parentOf / ancAux / anc / gen from lean/Interface.lean (lists, newest position first)
    def parentOf(p, k):
        t = max(0, len(p) - k)
        return p[t] if t < len(p) else 0
    def ancAux(p, fuel, k):
        if fuel == 0 or k == 0: return [0]
        return [k] + ancAux(p, fuel - 1, parentOf(p, k))
    def anc(p): return ancAux(p, len(p), len(p))
    L = [[]]
    for _ in range(n): L = [[a] + p for p in L for a in anc(p)]
    return [tuple([None] + [parentOf(p, k) for k in range(1, len(p) + 1)]) for p in L]

def section_L2(certs, quick):
    print('L2. Pattern set and relabelling')
    n = 10
    P1 = dyck_patterns(n)
    S1 = set(P1)
    cat = math.comb(18, 9) // 10
    check(len(P1) == len(S1) == cat == 4862, 'Dyck enumeration does not give Catalan(9) = 4862')
    print('  Dyck-word enumeration: %d patterns, distinct %d, Catalan(9) = %d' % (len(P1), len(S1), cat))
    # brute force over all increasing parent arrays (9! of them)
    S2 = set(); S3 = set(); nall = 0; notin = 0
    for tail in itertools.product(*[range(i) for i in range(1, n)]):
        par = (None,) + tail; nall += 1
        a = dfs_is_identity(par); b = literal_condition(par)
        if a: S2.add(par)
        if b: S3.add(par)
        # exhaustive relabelling test: ANY increasing parent array (= any falling map after sorting the facets
        # by decreasing norm) is carried into the pattern set by a preorder relabelling
        pat, new = preorder_relabel(par, 0)
        if pat not in S1: notin += 1
    check(nall == math.factorial(9), 'brute force count')
    check(S2 == S1 and S3 == S1, 'brute force pattern sets differ from the Dyck set')
    check(notin == 0, 'an increasing parent array is not carried into the pattern set')
    print('  brute force over all %d increasing parent arrays: DFS-identity set %d, literal NOTES condition set %d, both equal Dyck set: %s'
          % (nall, len(S2), len(S3), S2 == S1 and S3 == S1))
    print('  all %d increasing parent arrays relabel (preorder) into the pattern set: %s' % (nall, notin == 0))
    # the certificate file
    C = [tuple(None if x == -1 else x for x in e['par']) for e in certs]
    check(len(C) == 4862 and len(set(C)) == 4862, 'certs10.json: wrong number of patterns or duplicates')
    check(set(C) == S1, 'certs10.json pattern set differs from the independent enumeration')
    check(all(e['par'][0] == -1 and len(e['par']) == 10 for e in certs), 'certs10.json: malformed par')
    print('  certs10.json: %d entries, %d distinct, missing %d, extra %d'
          % (len(C), len(set(C)), len(S1 - set(C)), len(set(C) - S1)))
    LG = lean_gen(9)
    check(len(LG) == 4862 and set(LG) == S1, 'transcription of gen 9 (Interface.lean) differs from the pattern set')
    print('  transcription of `gen 9` from lean/Interface.lean: %d lists, as a set equal to the pattern set: %s' % (len(LG), set(LG) == S1))
    shapes = {canon(p) for p in S1}
    a = a000081(11)
    check(len(shapes) == a[10] == 719, 'number of shapes is not A000081(10) = 719')
    print('  unlabelled rooted trees covered: %d; A000081(10) by the Euler transform recurrence: %d' % (len(shapes), a[10]))
    # small cases exhaustively: every labelled rooted tree on m nodes (all parent maps, any root)
    for m in (4, 5, 6):
        Sm = set(dyck_patterns(m)); trees = bad = 0
        for root in range(m):
            others = [v for v in range(m) if v != root]
            for img in itertools.product(range(m), repeat=m - 1):
                parent = [None] * m
                for v, w in zip(others, img): parent[v] = w
                if any(parent[v] == v for v in others): continue
                pat, new = preorder_relabel(parent, root)
                if pat is None: continue                    # has a cycle
                trees += 1
                if pat not in Sm: bad += 1
        check(trees == m ** (m - 1) and bad == 0, 'exhaustive small case m=%d' % m)
        print('  m = %d: all %d labelled rooted trees (= m^(m-1)) relabel into the %d patterns: %s' % (m, trees, len(Sm), bad == 0))
    # random labelled rooted trees on 10 nodes
    N = 20000 if quick else 150000; bad = 0; seen = set()
    for t in range(N):
        if t % 2 == 0:
            parent, root = prufer_tree(n, RNG)              # uniform labelled tree, uniform root
        else:
            order = list(range(n)); RNG.shuffle(order)      # order = facets by decreasing norm; parent is earlier
            root = order[0]; parent = [None] * n
            for k in range(1, n): parent[order[k]] = order[RNG.randrange(k)]
        pat, new = preorder_relabel(parent, root, RNG)
        okk = pat in S1 and new[root] == 0 and all(pat[new[v]] == new[parent[v]] for v in range(n) if v != root)
        bad += (not okk); seen.add(pat)
    check(bad == 0, 'random labelled tree not relabelled into the pattern set')
    print('  random labelled rooted trees on 10 nodes: %d, outside the pattern set: %d (distinct patterns hit: %d)' % (N, bad, len(seen)))
    return S1

# ----------------------------------------------------------------------------- L3: certificates
def twoQ(par, y):
    # symmetric integer matrix of 2 q_y on R^n, straight from q_y(x) = sum_{i>=1} y_i x_i (x_i - x_par(i))
    n = len(par); Q = [[0] * n for _ in range(n)]
    for i in range(1, n):
        p = par[i]; Q[i][i] += 2 * y[i - 1]; Q[i][p] -= y[i - 1]; Q[p][i] -= y[i - 1]
    return Q

def q_direct(par, y, x):
    return sum(y[i - 1] * x[i] * (x[i] - x[par[i]]) for i in range(1, len(par)))

def congruence(Q, B):
    # B: list of column vectors; returns B^T Q B
    QB = [[sum(Q[r][c] * b[c] for c in range(len(Q))) for r in range(len(Q))] for b in B]
    return [[sum(a[r] * QB[j][r] for r in range(len(Q))) for j in range(len(B))] for a in B]

def ldl_positive(A):
    # exact LDL^T without pivoting; positive definite iff all pivots positive. Also re-multiplies L D L^T.
    n = len(A); W = [[Fr(x) for x in r] for r in A]; L = [[Fr(0)] * n for _ in range(n)]; D = []
    for k in range(n):
        dk = W[k][k]
        if dk <= 0: return False, None
        D.append(dk)
        for i in range(k, n): L[i][k] = W[i][k] / dk
        for i in range(k + 1, n):
            for j in range(k + 1, n): W[i][j] -= L[i][k] * W[k][j]
    for i in range(n):
        for j in range(n):
            if sum(L[i][k] * D[k] * L[j][k] for k in range(n)) != A[i][j]: return False, None
    return True, D

def charpoly_all_roots_positive(A):
    # Faddeev-LeVerrier over Z; a real symmetric matrix is positive definite iff the coefficients of its
    # characteristic polynomial strictly alternate in sign.
    n = len(A); I = [[int(i == j) for j in range(n)] for i in range(n)]
    M = [r[:] for r in I]; coeffs = [1]
    for k in range(1, n + 1):
        AM = [[sum(A[i][t] * M[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        tr = sum(AM[i][i] for i in range(n))
        assert tr % k == 0
        ck = -tr // k; coeffs.append(ck)
        M = [[AM[i][j] + ck * I[i][j] for j in range(n)] for i in range(n)]
    return all((coeffs[k] > 0) if k % 2 == 0 else (coeffs[k] < 0) for k in range(n + 1))

def bordered_minors_negative(Q):
    # classical bordered-Hessian test for definiteness of x^T Q x on the hyperplane sum x = 0 (one constraint):
    # the leading principal minors of orders 3..n+1 of [[0, 1^T], [1, Q]] must all be negative.
    n = len(Q); H = [[0] + [1] * n] + [[1] + Q[i][:] for i in range(n)]
    return all(int_det([row[:m] for row in H[:m]]) < 0 for m in range(3, n + 2))

def section_L3(certs, quick, n=10, label='L3. Certificates, 10 facets (four exact tests, three coordinate systems)'):
    print(label)
    pats = set(dyck_patterns(n))
    got = [tuple(None if x == -1 else x for x in e['par']) for e in certs]
    check(len(got) == len(set(got)) == len(pats) and set(got) == pats, 'certificate file does not cover the pattern set exactly (n=%d)' % n)
    Bdiff = [[int(r == k) - int(r == k + 1) for r in range(n)] for k in range(n - 1)]       # e_k - e_{k+1}
    Blast = [[int(r == k) - int(r == n - 1) for r in range(n)] for k in range(n - 1)]       # e_k - e_9
    bad = 0; maxy = 0; miny = 10 ** 9; zero_y = 0; minpiv = None; worst = None
    for idx, e in enumerate(certs):
        par = [None if x == -1 else x for x in e['par']]; y = e['y']
        good = len(y) == n - 1 and all(isinstance(v, int) and not isinstance(v, bool) and v >= 0 for v in y)
        if not good: bad += 1; continue
        maxy = max(maxy, max(y)); miny = min(miny, min(y)); zero_y += sum(v == 0 for v in y)
        Q = twoQ(par, y)
        A1 = congruence(Q, Bdiff); A2 = congruence(Q, Blast)
        t1, D1 = ldl_positive(A1)                    # explicit sum of squares in the difference basis
        t2, D2 = ldl_positive(A2)                    # and in a second basis
        t3 = charpoly_all_roots_positive(A1)         # eigenvalue test
        t4 = bordered_minors_negative(Q)             # basis-free test on the 10 x 10 form
        good = t1 and t2 and t3 and t4
        # the matrix really is the stated form, and the form is positive at random points of the hyperplane
        for _ in range(3):
            x = [RNG.randint(-9, 9) for _ in range(n - 1)]; x.append(-sum(x))
            v = q_direct(par, y, x)
            good &= sum(x[i] * Q[i][j] * x[j] for i in range(n) for j in range(n)) == 2 * v
            good &= (v > 0) or all(t == 0 for t in x)
        # Lemma 3 identity with vectors: sum_i y_i (|g_i|^2 - <g_i, g_par(i)>) = sum over coordinates of q_y
        g = [[RNG.randint(-5, 5) for _ in range(4)] for _ in range(n - 1)]
        g.append([-sum(r[c] for r in g) for c in range(4)])
        lhs = sum(y[i - 1] * (dot(g[i], g[i]) - dot(g[i], g[par[i]])) for i in range(1, n))
        rhs = sum(q_direct(par, y, [g[i][c] for i in range(n)]) for c in range(4))
        good &= lhs == rhs and (lhs > 0 or all(all(t == 0 for t in r) for r in g))
        if not good: bad += 1
        elif t1:
            # scale-free margin: smallest pivot ratio is not canonical; record det / (sum y)^9 as a tightness proxy
            m = Fr(int_det(A1), sum(y) ** (n - 1))
            if minpiv is None or m < minpiv: minpiv = m; worst = e['par']
        if quick and idx > 300: break
    check(bad == 0, 'a certificate failed an exact test')
    print('  certificates checked: %d, failures: %d' % (len(certs) if not quick else 302, bad))
    print('  y range: min %d, max %d, zeros %d (y_i >= 0 is all Lemma 3 needs)' % (miny, maxy, zero_y))
    print('  tightest (smallest det of the restricted form / (sum y)^(n-1)): %.3e at par = %s' % (float(minpiv), worst))

# ----------------------------------------------------------------------------- C: controls
# An integer 10-simplex (11 vertices in Z^10). Found by the referee with a separate floating point SDP for the
# 11-node pattern "root with two chains of five" and rounded; nothing about how it was found is used below.
SIMPLEX10 = [[0, -4875, -18460, -1, 0, -7739, 5061, 0, 0, -1040], [-2039, 976, 29856, -24129, 6155, 4860, -2593, -1659, 862, -223], [-18522, 23237, -10662, 21888, -289, 15841, -9488, -3603, 697, 79], [28687, -24509, -6649, 10782, -2532, 6110, -16100, -10785, 453, 196], [7361, -4598, -2933, 5003, 1548, 6184, 29113, 33049, 259, 233], [-1990, 7331, -383, -5074, -34373, -29126, -3462, 2016, 127, 235], [2039, 976, 29855, 24131, -6156, 4859, -2593, 1659, -862, -223], [18523, 23237, -10661, -21888, 288, 15841, -9488, 3603, -697, 79], [-28688, -24508, -6648, -10782, 2531, 6111, -16100, 10785, -453, 196], [-7362, -4598, -2933, -5003, -1549, 6184, 29114, -33049, -259, 233], [1991, 7331, -383, 5073, 34375, -29124, -3462, -2016, -127, 235]]

def section_C():
    print('C.  Control: an explicit monostable 10-simplex (exact), and why the method cannot certify 11 facets')
    V = [[Fr(x) for x in v] for v in SIMPLEX10]; n = len(V)
    R = analyse(V, want_area=True)
    check(R['ok'] and R['gram'] == R['direct'] == R['area'] == R['lean'], 'control: criteria disagree')
    check(sum(R['lean']) == 1, 'control: the transcription of StableFacet does not hold for exactly one facet')
    k = sum(R['direct'])
    print('  stable facets by direct exact geometry: %s (count %d); Gram criterion, area vectors and the transcription of the Lean predicate agree: %s'
          % ([i for i in range(n) if R['direct'][i]], k, R['gram'] == R['direct'] == R['area'] == R['lean']))
    check(k == 1, 'control simplex is not monostable')
    if k != 1: return
    root = R['direct'].index(True)
    # falling map from the DIRECT geometry: towards the vertex with the most negative weight of the projection
    parent = [None] * n
    for i in range(n):
        if i != root:
            j = min(R['mu'][i], key=lambda t: R['mu'][i][t]); assert R['mu'][i][j] <= 0; parent[i] = j
    pat, new = preorder_relabel(parent, root)
    check(pat is not None, 'control: falling map is not a tree')
    S11 = set(dyck_patterns(11))
    check(pat in S11 and len(S11) == math.comb(20, 10) // 11, 'control: pattern not among the 16796 patterns on 11 nodes')
    W = [R['G'][i][i] - R['G'][i][parent[i]] for i in range(n) if i != root]
    check(all(w < 0 for w in W), 'control: Gram inequality direction')
    print('  falling map (direct geometry) is a tree, preorder pattern %s is one of the %d patterns on 11 nodes' % (list(pat), len(S11)))
    print('  |g_i|^2 - <g_i, g_par(i)> < 0 for all 10 non-root facets: %s -> sum_i y_i(...) < 0 for every y >= 0, y != 0,'
          % all(w < 0 for w in W))
    print('  so q_y is not positive on the hyperplane for ANY y: no certificate exists for this pattern (as it must be).')

# ----------------------------------------------------------------------------- optional floating point cross-check
def section_sdp(S1):
    import numpy as np, cvxpy as cp
    print('S.  Floating point cross-check (SCS, primal Gram formulation, one pattern per shape)')
    reps = {}
    for p in sorted(S1, key=lambda t: tuple(-1 if x is None else x for x in t)):
        reps.setdefault(canon(p), p)
    best = (-9, None); n = 10; pos = 0
    for sh, par in reps.items():
        X = cp.Variable((n, n), symmetric=True); s = cp.Variable()
        cons = [X >> 0, cp.sum(X, axis=1) == 0, cp.trace(X) == 1] + [X[i, par[i]] - X[i, i] >= s for i in range(1, n)]
        pr = cp.Problem(cp.Maximize(s), cons); pr.solve(solver='SCS', eps=1e-8, max_iters=100000)
        if s.value > best[0]: best = (float(s.value), par)
        pos += s.value > -1e-6
    print('  shapes solved: %d, with optimum > -1e-6: %d, largest optimum %.6e at %s' % (len(reps), pos, best[0], best[1]))
    check(pos == 0, 'SDP cross-check found a (numerically) feasible pattern')

if __name__ == '__main__':
    quick = '--quick' in sys.argv
    certs = json.load(open(os.path.join(HERE, 'certs10.json')))
    section_L1(quick)
    S1 = section_L2(certs, quick)
    section_L3(certs, quick)
    p9 = os.path.join(HERE, 'certs9.json')
    if os.path.exists(p9) and not quick:
        section_L3(json.load(open(p9)), quick, n=9, label='L3b. Bonus: certs9.json, 9 facets (d = 8, the known Dawson-Finbow case)')
    section_C()
    if '--sdp' in sys.argv: section_sdp(S1)
    print('RESULT:', 'ALL CHECKS PASSED' if not FAIL else 'FAILURES: %s' % FAIL)
    sys.exit(0 if not FAIL else 1)
