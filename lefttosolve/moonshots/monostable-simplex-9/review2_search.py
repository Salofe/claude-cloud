#!/usr/bin/env python3
# Review 2 (adversarial numerics): direct search for a monostable d-simplex in vertex coordinates.
#
# Independent of the Gram / falling-tree reformulation of NOTES.md: the objective is evaluated from the
# geometric definition.  For a simplex with vertices V (n = d+1 rows in R^d) and centroid G, for every facet i
# (opposite vertex i) we compute the orthogonal projection of G onto the affine hull of the facet as the
# minimiser of |G - sum_l w_l v_l|^2 subject to sum_l w_l = 1, w_i = 0 (KKT system of the facet), and read off
# the barycentric coordinates w_{i,l} of the foot inside the facet.  m_i = min_l w_{i,l};  facet i is stable iff
# m_i > 0.  F(V) = second largest m_i.  The simplex is monostable iff F(V) <= 0 (one facet is always stable).
#
# Usage:
#   python3 review2_search.py selftest
#   python3 review2_search.py search <d> <seconds> <seed> <out.jsonl> [mode]     mode = random | spiral | mixed
#   python3 review2_search.py exact <file.json>          exact rational check of a simplex {"V": [[...],...]}
import sys, json, time, math
import numpy as np
from fractions import Fraction
from scipy.optimize import minimize

# ----------------------------------------------------------------------------------------------- direct geometry
def facet_weights(V):
    """Direct evaluation.  Returns W (n x n): W[i, l] = barycentric coordinate (w.r.t. vertex l) of the orthogonal
    projection of the centroid onto the affine hull of the facet opposite vertex i;  W[i, i] = 0.
    Stable route: least squares on the edge vectors of the facet (no Gram matrix)."""
    V = np.asarray(V, dtype=float); n, d = V.shape; G = V.mean(axis=0); W = np.zeros((n, n))
    for i in range(n):
        idx = [l for l in range(n) if l != i]
        F = V[idx]
        B = (F[1:] - F[0]).T                               # d x (d-1): edge vectors from the first facet vertex
        coef, *_ = np.linalg.lstsq(B, G - F[0], rcond=None)
        W[i, idx[0]] = 1.0 - coef.sum(); W[i, idx[1:]] = coef
    return W

def margins(W):
    n = len(W); return np.array([min(W[i, l] for l in range(n) if l != i) for i in range(n)])

def second_largest(m):
    s = np.sort(m); return s[-2]

def stable_count(V, tol=0.0):
    return int((margins(facet_weights(V)) > tol).sum())

def exact_facet_weights(Vq):
    """Exact rational version of facet_weights.  Vq: list of n lists of d Fractions.  Solves the normal equations
    (edge Gram matrix) of every facet by exact Gaussian elimination."""
    n = len(Vq); d = len(Vq[0]); G = [sum(Vq[k][c] for k in range(n)) / n for c in range(d)]
    W = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        idx = [l for l in range(n) if l != i]; F = [Vq[l] for l in idx]
        E = [[F[k][c] - F[0][c] for c in range(d)] for k in range(1, d)]          # d-1 edge vectors
        rhs = [sum(E[k][c] * (G[c] - F[0][c]) for c in range(d)) for k in range(d - 1)]
        A = [[sum(E[a][c] * E[b][c] for c in range(d)) for b in range(d - 1)] + [rhs[a]] for a in range(d - 1)]
        m = d - 1
        for col in range(m):                                                       # exact Gauss-Jordan
            piv = next(r for r in range(col, m) if A[r][col] != 0)
            A[col], A[piv] = A[piv], A[col]
            pv = A[col][col]; A[col] = [x / pv for x in A[col]]
            for r in range(m):
                if r != col and A[r][col] != 0:
                    f = A[r][col]; A[r] = [x - f * y for x, y in zip(A[r], A[col])]
        coef = [A[k][m] for k in range(m)]
        # check: residual orthogonal to every edge (exact) -> it is the orthogonal projection
        P = [F[0][c] + sum(coef[k] * E[k][c] for k in range(m)) for c in range(d)]
        for k in range(m):
            assert sum((G[c] - P[c]) * E[k][c] for c in range(d)) == 0
        W[i][idx[0]] = 1 - sum(coef)
        for k in range(m): W[i][idx[k + 1]] = coef[k]
    return W

def exact_report(Vq):
    n = len(Vq); d = len(Vq[0])
    # affine independence: exact determinant of edge matrix
    M = [[Vq[k][c] - Vq[0][c] for c in range(d)] for k in range(1, n)]
    det = Fraction(1); A = [r[:] for r in M]
    for col in range(d):
        piv = next((r for r in range(col, d) if A[r][col] != 0), None)
        if piv is None: det = Fraction(0); break
        if piv != col: A[col], A[piv] = A[piv], A[col]; det = -det
        det *= A[col][col]
        for r in range(col + 1, d):
            f = A[r][col] / A[col][col]
            if f != 0: A[r] = [x - f * y for x, y in zip(A[r], A[col])]
    W = exact_facet_weights(Vq)
    mins = [min(W[i][l] for l in range(n) if l != i) for i in range(n)]
    stable = [mi > 0 for mi in mins]
    arg = [min((W[i][l], l) for l in range(n) if l != i)[1] for i in range(n)]
    return {'det_nonzero': det != 0, 'stable': stable, 'n_stable': sum(stable),
            'min_weight': [float(x) for x in mins], 'falls_to': arg, 'W': W}

# ------------------------------------------------------------------------------- fast objective for the optimiser
class Fast:
    """Same quantity as facet_weights, vectorised: bordered Gram (KKT) system of each facet, with an adjoint
    gradient.  Smoothed objective: softmax_{i != r} softmin_l w_{i,l} with temperature tau (r = facet with the
    largest margin)."""
    def __init__(self, d):
        self.d = d; self.n = n = d + 1
        self.IDX = np.array([[l for l in range(n) if l != i] for i in range(n)])     # n x d
        self.rows = self.IDX[:, :, None]; self.cols = self.IDX[:, None, :]
    def weights(self, V):
        n, d = self.n, self.d
        X = V - V.mean(axis=0)
        Gm = X @ X.T
        K = np.zeros((n, n, n))
        K[:, :d, :d] = Gm[self.rows, self.cols]; K[:, :d, d] = 1.0; K[:, d, :d] = 1.0
        Kinv = np.linalg.inv(K)
        w = Kinv[:, :d, d]                                   # n x d : weights of facet i on vertices IDX[i]
        return X, Kinv, w
    def F(self, V):
        X, Kinv, w = self.weights(V); m = w.min(axis=1); return np.sort(m)[-2]
    def smooth(self, x, tau):
        n, d = self.n, self.d
        V = x.reshape(n, d)
        X, Kinv, w = self.weights(V)
        a = -w / tau; amax = a.max(axis=1, keepdims=True)
        e = np.exp(a - amax); se = e.sum(axis=1, keepdims=True)
        s = -tau * (amax[:, 0] + np.log(se[:, 0]))          # softmin over l
        pl = e / se                                         # d s_i / d w_il
        r = int(np.argmax(s)); mask = np.ones(n, bool); mask[r] = False
        b = s / tau; bmax = b[mask].max(); eb = np.where(mask, np.exp(b - bmax), 0.0); sb = eb.sum()
        val = tau * (bmax + math.log(sb)); pi = eb / sb     # d val / d s_i
        c = pi[:, None] * pl                                # n x d : d val / d w_il
        z = np.einsum('iab,ib->ia', Kinv[:, :d, :d], c)     # adjoint (first d components)
        p = np.einsum('il,ilc->ic', w, X[self.IDX])         # foot points   (n x d)
        q = np.einsum('il,ilc->ic', z, X[self.IDX])
        gX = np.zeros((n, d))
        contrib = -(z[:, :, None] * p[:, None, :] + w[:, :, None] * q[:, None, :])   # n x d x d
        np.add.at(gX, self.IDX.ravel(), contrib.reshape(n * d, d))
        gV = gX - gX.mean(axis=0)
        return val, gV.ravel()

def normalise(V):
    X = V - V.mean(axis=0); return X / np.abs(X).max()

def anneal(fast, V0, taus, maxiter=400):
    x = normalise(V0).ravel()
    for tau in taus:
        res = minimize(fast.smooth, x, args=(tau,), jac=True, method='L-BFGS-B',
                       options={'maxiter': maxiter, 'maxcor': 20, 'ftol': 1e-15, 'gtol': 1e-12})
        x = res.x
        if not np.all(np.isfinite(x)): return None
        x = normalise(x.reshape(fast.n, fast.d)).ravel()
    return x.reshape(fast.n, fast.d)

# ------------------------------------------------------------------------------------------------ starting points
def simplex_from_face_vectors(Gv):
    """Gv: n x d vectors with sum zero and rank d (gradients of the barycentric coordinates / minus area vectors).
    Returns vertices V with grad lambda_i = Gv[i]:  Gv[i] . (v_j - v_k) = delta_ij - delta_ik."""
    n, d = Gv.shape
    A = np.hstack([Gv, np.ones((n, 1))])                     # rows (g_i, 1); A^{-T} gives centred vertices
    Ainv = np.linalg.inv(A)
    return Ainv[:d, :].T.copy()                              # n x d  (rows: vertices, centroid 0)

def conway_points(alphas):
    """Conway spiral in the plane: P_0 = (0,1), angle O P_i P_{i-1} = 90 degrees, central angles alphas."""
    pts = [(0.0, 1.0)]; r = 1.0; th = 0.0
    for a in alphas:
        r *= math.cos(a); th += a
        pts.append((r * math.sin(th), r * math.cos(th)))
    return pts

def spiral_start(d, rng, n_left=None, eps=None):
    """Simplex whose face vectors are a perturbed (generally asymmetric) double Conway spiral: n_left + n_right = d
    arms sharing the apex P_0, random exponential central angles, then a random out-of-plane perturbation."""
    n = d + 1
    if n_left is None: n_left = int(rng.integers(0, d // 2 + 1))
    n_right = d - n_left
    pts = [(0.0, 1.0)]
    for cnt, sign in ((n_right, 1.0), (n_left, -1.0)):
        if cnt == 0: continue
        b = rng.uniform(1.15, 2.0)
        w = np.array([b ** (-i) for i in range(cnt)] + [b ** (-(cnt - 1))]) * np.exp(rng.normal(0, 0.05, cnt + 1))
        al = w / w.sum() * math.pi * rng.uniform(0.9, 1.0)
        for (x, z) in conway_points(al[:cnt])[1:]: pts.append((sign * x, z))
    P = np.array(pts); P = P - P.mean(axis=0)                # balanced planar face vectors (n x 2)
    Gv = np.zeros((n, d)); Gv[:, :2] = P
    if eps is None: eps = 10 ** rng.uniform(-3, -0.7)
    Gv += eps * rng.normal(size=(n, d)); Gv -= Gv.mean(axis=0)
    return simplex_from_face_vectors(Gv)

def random_start(d, rng):
    n = d + 1; kind = rng.integers(0, 4)
    if kind == 0:                                            # isotropic Gaussian
        return rng.normal(size=(n, d))
    if kind == 1:                                            # anisotropic Gaussian (needles and slabs)
        return rng.normal(size=(n, d)) * np.exp(rng.normal(0, 1.5, size=(1, d)))
    if kind == 2:                                            # random face vectors with a wide range of facet areas
        Gv = rng.normal(size=(n, d)) * np.exp(rng.normal(0, 1.0, size=(n, 1))); Gv -= Gv.mean(axis=0)
        return simplex_from_face_vectors(Gv)
    t = np.sort(rng.uniform(0, 1, n))                        # points on a perturbed moment-like curve
    V = np.array([[tt ** (k + 1) for k in range(d)] for tt in t]) * np.exp(rng.normal(0, 1.0, size=(1, d)))
    return V + 0.05 * rng.normal(size=(n, d))

# ------------------------------------------------------------------------------------------------------- search
TAUS = [3e-2, 1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 3e-6, 1e-6]

def one_restart(fast, V0, rng, kicks=6):
    V = anneal(fast, V0, TAUS)
    if V is None: return None
    best = fast.F(V); bestV = V
    for k in range(kicks):                                   # basin hopping: kick, re-anneal from a warm temperature
        sig = 10 ** rng.uniform(-2.5, -0.8)
        Vk = bestV * (1 + sig * rng.normal(size=bestV.shape)) + sig * 0.1 * rng.normal(size=bestV.shape)
        Vn = anneal(fast, Vk, TAUS[3:])
        if Vn is None: continue
        f = fast.F(Vn)
        if f < best: best, bestV = f, Vn
    return best, bestV

def search(d, seconds, seed, out, mode='mixed'):
    rng = np.random.default_rng(seed); fast = Fast(d); t0 = time.time(); k = 0
    with open(out, 'a') as fh:
        while time.time() - t0 < seconds:
            if mode == 'random': kind = 'random'
            elif mode == 'spiral': kind = 'spiral'
            else: kind = 'random' if k % 2 == 0 else 'spiral'
            V0 = random_start(d, rng) if kind == 'random' else spiral_start(d, rng)
            k += 1
            try:
                res = one_restart(fast, V0, rng)
            except np.linalg.LinAlgError:
                res = None
            if res is None: continue
            f, V = res
            W = facet_weights(V); m = margins(W)             # independent (least squares) re-evaluation
            rec = {'d': d, 'seed': seed, 'k': k, 'kind': kind, 'F_fast': float(f), 'F_lstsq': float(second_largest(m)),
                   'n_stable': int((m > 0).sum()), 'cond': float(np.linalg.cond(V - V.mean(axis=0))),
                   'V': [[float(x) for x in row] for row in V]}
            fh.write(json.dumps(rec) + '\n'); fh.flush()
    print('done d', d, 'seed', seed, 'restarts', k, 'secs', round(time.time() - t0, 1))

# ----------------------------------------------------------------------------------------------------- self test
def selftest():
    rng = np.random.default_rng(0)
    # (a) fast weights == least-squares weights == exact weights
    for d in (3, 6, 9, 10):
        fast = Fast(d); worst = 0.0
        for _ in range(50):
            V = rng.normal(size=(d + 1, d)) * np.exp(rng.normal(0, 1, size=(1, d)))
            X, Kinv, w = fast.weights(V); W = facet_weights(V)
            w2 = np.array([W[i, fast.IDX[i]] for i in range(d + 1)])
            worst = max(worst, np.abs(w - w2).max())
        V = np.round(rng.normal(size=(d + 1, d)), 3)
        Wq = exact_facet_weights([[Fraction(str(x)) for x in row] for row in V]); W = facet_weights(V)
        ex = max(abs(float(Wq[i][l]) - W[i, l]) for i in range(d + 1) for l in range(d + 1))
        print('d', d, 'max |fast - lstsq|', worst, ' max |exact - lstsq|', ex)
    # (b) gradient check
    d = 9; fast = Fast(d); V = rng.normal(size=(d + 1, d)); x = V.ravel()
    for tau in (1e-1, 1e-2, 1e-3):
        f0, g = fast.smooth(x, tau); num = np.zeros_like(g); h = 1e-6
        for j in range(len(x)):
            xp = x.copy(); xp[j] += h; xm = x.copy(); xm[j] -= h
            num[j] = (fast.smooth(xp, tau)[0] - fast.smooth(xm, tau)[0]) / (2 * h)
        print('tau', tau, 'grad err', np.abs(num - g).max(), 'grad norm', np.abs(g).max())
    # (c) elementary geometry: regular simplex has all facets stable; a right-angled "corner" tetrahedron etc.
    for d in (2, 3, 5):
        V = np.eye(d + 1)[:, :d] * 1.0; V[d] = (1 - math.sqrt(d + 1)) / d   # regular simplex
        print('regular d', d, 'stable facets', stable_count(V), 'of', d + 1)
    T = np.array([[0, 0.0], [10, 0], [9.5, 1.0]])            # obtuse triangle: stable on the long side and on one more
    print('obtuse triangle margins', margins(facet_weights(T)))
    t0 = time.time(); fast = Fast(9); x = rng.normal(size=90)
    for _ in range(2000): fast.smooth(x, 1e-3)
    print('eval+grad per call (us)', (time.time() - t0) / 2000 * 1e6)

if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'selftest': selftest()
    elif cmd == 'search':
        d = int(sys.argv[2]); secs = float(sys.argv[3]); seed = int(sys.argv[4]); out = sys.argv[5]
        mode = sys.argv[6] if len(sys.argv) > 6 else 'mixed'
        search(d, secs, seed, out, mode)
    elif cmd == 'exact':
        V = json.load(open(sys.argv[2]))['V']
        Vq = [[Fraction(x) if isinstance(x, (int, str)) else Fraction(float(x)) for x in row] for row in V]
        rep = exact_report(Vq); rep.pop('W'); print(json.dumps(rep))
