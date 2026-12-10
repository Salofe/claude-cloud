#!/usr/bin/env python3
# Review 2 (adversarial numerics): direct search for a monostable d-simplex in vertex coordinates.
#
# The objective is evaluated from the geometric definition, not from the Gram / falling-tree reformulation of
# NOTES.md.  For a simplex with vertices V (n = d+1 rows in R^d) and centroid G, for every facet i (opposite
# vertex i) we compute the orthogonal projection p_i of G onto the affine hull of the facet as the minimiser of
# |G - sum_l w_l v_l|^2 subject to sum_l w_l = 1, w_i = 0, and read off the barycentric coordinates w_{i,l} of the
# foot inside the facet and the distance rho_i = |G - p_i|.   m_i = min_l w_{i,l};  facet i is stable iff m_i > 0.
#   F(V) = second largest m_i.   The simplex is monostable iff F(V) <= 0 (the facet nearest to G is always stable).
#
# Objectives handed to the optimiser (all computed from w and rho only):
#   'T'    ordered, weighted:  T(V) = max_{i>=1} min_{l<i} n w_{i,l} rho_i^-2 / sum_k rho_k^-2.
#          T <= 0 implies F <= 0 (monostable) whatever the labelling, because min_{l<i} w_il >= m_i.  Conversely a
#          monostable simplex, relabelled by increasing rho, has T <= 0 if a body only rolls onto a facet that is
#          nearer to G (lower potential energy; checked numerically in `selftest`).  The weights make T bounded and
#          keep it away from 0 on flat degenerate simplices (where the unweighted, unordered F tends to 0+).
#   'H'    unordered hinge:  H(V) = sum_{i != r} max(0, m_i + eps)^2, r = argmax m_i, no labelling assumption at all.
#          H = 0 iff every facet but one is unstable with margin eps.
#
# Usage:
#   python3 review2_search.py selftest
#   python3 review2_search.py search <d> <seconds> <seed> <out.jsonl> <obj: T|H> <mode: random|spiral|mixed>
#   python3 review2_search.py exact <file.json>          exact rational check of a simplex {"V": [[...],...]}
import sys, json, time, math
import numpy as np
from fractions import Fraction
from scipy.optimize import minimize

# ----------------------------------------------------------------------------------------------- direct geometry
def facet_weights(V):
    """Direct evaluation (least squares on the edge vectors of each facet, no Gram matrix).
    Returns W (n x n) and rho (n):  W[i, l] = barycentric coordinate (vertex l) of the orthogonal projection of the
    centroid onto the affine hull of the facet opposite vertex i (W[i, i] = 0); rho[i] = distance centroid-facet i."""
    V = np.asarray(V, dtype=float); n, d = V.shape; G = V.mean(axis=0); W = np.zeros((n, n)); rho = np.zeros(n)
    for i in range(n):
        idx = [l for l in range(n) if l != i]
        F = V[idx]
        B = (F[1:] - F[0]).T                               # d x (d-1): edge vectors from the first facet vertex
        coef, *_ = np.linalg.lstsq(B, G - F[0], rcond=None)
        W[i, idx[0]] = 1.0 - coef.sum(); W[i, idx[1:]] = coef
        rho[i] = np.linalg.norm(G - F[0] - B @ coef)
    return W, rho

def margins(W):
    n = len(W); return np.array([min(W[i, l] for l in range(n) if l != i) for i in range(n)])

def second_largest(m):
    return np.sort(m)[-2]

def T_value(W, rho):
    """ordered weighted objective for the labelling as given"""
    n = len(W); a = rho ** -2.0; S = a.sum()
    return max(min(W[i, l] for l in range(i)) * n * a[i] / S for i in range(1, n))

def relabel_by_distance(V):
    W, rho = facet_weights(V); return V[np.argsort(rho)]

def exact_facet_weights(Vq):
    """Exact rational version of facet_weights.  Vq: list of n lists of d Fractions.  Solves the normal equations
    (edge Gram matrix) of every facet by exact Gauss-Jordan elimination and checks the orthogonality exactly."""
    n = len(Vq); d = len(Vq[0]); G = [sum(Vq[k][c] for k in range(n)) / n for c in range(d)]
    W = [[Fraction(0)] * n for _ in range(n)]; rho2 = []
    for i in range(n):
        idx = [l for l in range(n) if l != i]; F = [Vq[l] for l in idx]
        E = [[F[k][c] - F[0][c] for c in range(d)] for k in range(1, d)]          # d-1 edge vectors
        rhs = [sum(E[k][c] * (G[c] - F[0][c]) for c in range(d)) for k in range(d - 1)]
        A = [[sum(E[a][c] * E[b][c] for c in range(d)) for b in range(d - 1)] + [rhs[a]] for a in range(d - 1)]
        m = d - 1
        for col in range(m):
            piv = next(r for r in range(col, m) if A[r][col] != 0)
            A[col], A[piv] = A[piv], A[col]
            pv = A[col][col]; A[col] = [x / pv for x in A[col]]
            for r in range(m):
                if r != col and A[r][col] != 0:
                    f = A[r][col]; A[r] = [x - f * y for x, y in zip(A[r], A[col])]
        coef = [A[k][m] for k in range(m)]
        P = [F[0][c] + sum(coef[k] * E[k][c] for k in range(m)) for c in range(d)]
        for k in range(m):                                  # G - P orthogonal to the facet: P is the projection
            assert sum((G[c] - P[c]) * E[k][c] for c in range(d)) == 0
        W[i][idx[0]] = 1 - sum(coef)
        for k in range(m): W[i][idx[k + 1]] = coef[k]
        rho2.append(sum((G[c] - P[c]) ** 2 for c in range(d)))
    return W, rho2

def exact_report(Vq):
    n = len(Vq); d = len(Vq[0])
    A = [[Vq[k][c] - Vq[0][c] for c in range(d)] for k in range(1, n)]; det = Fraction(1)
    for col in range(d):                                    # exact determinant of the edge matrix
        piv = next((r for r in range(col, d) if A[r][col] != 0), None)
        if piv is None: det = Fraction(0); break
        if piv != col: A[col], A[piv] = A[piv], A[col]; det = -det
        det *= A[col][col]
        for r in range(col + 1, d):
            f = A[r][col] / A[col][col]
            if f != 0: A[r] = [x - f * y for x, y in zip(A[r], A[col])]
    W, rho2 = exact_facet_weights(Vq)
    mins = [min(W[i][l] for l in range(n) if l != i) for i in range(n)]
    arg = [min((W[i][l], l) for l in range(n) if l != i)[1] for i in range(n)]
    stable = [mi > 0 for mi in mins]
    return {'affinely_independent': det != 0, 'stable': stable, 'n_stable': sum(stable),
            'min_weight': [float(x) for x in mins], 'falls_to': [None if stable[i] else arg[i] for i in range(n)],
            'rho2': [float(x) for x in rho2]}

# ------------------------------------------------------------------------------- fast objective for the optimiser
class Fast:
    """Same quantities as facet_weights, vectorised: bordered Gram (KKT) system of each facet
         [ X_F X_F^T  1 ] [w ]   [0]
         [ 1^T        0 ] [mu] = [1]      (X = vertices minus centroid; then rho_i^2 = -mu_i),
    with an adjoint gradient of a smoothed objective (softmin over l, softmax over i, temperature tau)."""
    def __init__(self, d, obj='T', eps=2e-5):
        self.d = d; self.n = n = d + 1; self.obj = obj; self.eps = eps
        self.IDX = np.array([[l for l in range(n) if l != i] for i in range(n)])     # n x d
        self.rows = self.IDX[:, :, None]; self.cols = self.IDX[:, None, :]
        self.allowed = self.IDX < np.arange(n)[:, None]                              # ordered: l < i
    def solve(self, V):
        n, d = self.n, self.d
        X = V - V.mean(axis=0)
        Gm = X @ X.T
        K = np.zeros((n, n, n))
        K[:, :d, :d] = Gm[self.rows, self.cols]; K[:, :d, d] = 1.0; K[:, d, :d] = 1.0
        Kinv = np.linalg.inv(K)
        return X, Kinv, Kinv[:, :d, d], Kinv[:, d, d]        # w (n x d, columns IDX[i]), mu (n)
    def values(self, V):
        """(F, T, H) without smoothing, from the fast route"""
        X, Kinv, w, mu = self.solve(V); n = self.n
        m = w.min(axis=1); F = np.sort(m)[-2]
        a = -1.0 / mu; S = a.sum()
        u = np.where(self.allowed, w, np.inf).min(axis=1)[1:] * n * a[1:] / S
        r = int(np.argmax(m)); h = np.maximum(m + self.eps, 0.0); h[r] = 0.0
        return F, u.max(), float((h ** 2).sum())
    def smooth(self, x, tau):
        n, d = self.n, self.d
        V = x.reshape(n, d)
        X, Kinv, w, mu = self.solve(V)
        c = np.zeros((n, n))                                 # d val / d (w_i, mu_i)
        if self.obj == 'T':
            a = -1.0 / mu; S = a.sum(); u = n * w * a[:, None] / S
            arg = np.where(self.allowed, -u / tau, -np.inf); arg[0, :] = 0.0
            amax = arg.max(axis=1, keepdims=True); e = np.exp(arg - amax); se = e.sum(axis=1, keepdims=True)
            s = -tau * (amax[:, 0] + np.log(se[:, 0])); pl = e / se           # softmin over allowed l
            b = s[1:] / tau; bmax = b.max(); eb = np.exp(b - bmax); sb = eb.sum()
            val = tau * (bmax + math.log(sb)); pi = np.zeros(n); pi[1:] = eb / sb
            P = pi[:, None] * pl                                              # d val / d u_il   (row 0 is zero)
            c[:, :d] = P * (n * a[:, None] / S)
            lin = (P * u).sum()
            dval_da = (P * w).sum(axis=1) * n / S - lin / S
            c[:, d] = dval_da * a * a                                         # d a / d mu = 1/mu^2 = a^2
        else:                                                                 # 'H': unordered hinge
            arg = -w / tau; amax = arg.max(axis=1, keepdims=True); e = np.exp(arg - amax)
            se = e.sum(axis=1, keepdims=True)
            s = -tau * (amax[:, 0] + np.log(se[:, 0])); pl = e / se
            r = int(np.argmax(s)); h = np.maximum(s + self.eps, 0.0); h[r] = 0.0
            val = float((h ** 2).sum()) * 1e4
            c[:, :d] = (2e4 * h)[:, None] * pl
        z = np.einsum('iab,ib->ia', Kinv[:, :d, :], c)       # adjoint (first d components)
        XF = X[self.IDX]
        p = np.einsum('il,ilc->ic', w, XF); q = np.einsum('il,ilc->ic', z, XF)
        contrib = -(z[:, :, None] * p[:, None, :] + w[:, :, None] * q[:, None, :])   # n x d x d
        gX = np.zeros((n, d)); np.add.at(gX, self.IDX.ravel(), contrib.reshape(n * d, d))
        gV = gX - gX.mean(axis=0)
        return val, gV.ravel()

def normalise(V):
    X = V - V.mean(axis=0); return X / np.abs(X).max()

def anneal(fast, V0, taus, maxiter=300):
    x = normalise(V0).ravel()
    for tau in taus:
        try:
            res = minimize(fast.smooth, x, args=(tau,), jac=True, method='L-BFGS-B',
                           options={'maxiter': maxiter, 'maxcor': 20, 'ftol': 1e-14, 'gtol': 1e-11})
        except (np.linalg.LinAlgError, FloatingPointError, ValueError):
            break
        if not np.all(np.isfinite(res.x)): break
        x = normalise(res.x.reshape(fast.n, fast.d)).ravel()
    return x.reshape(fast.n, fast.d)

# ------------------------------------------------------------------------------------------------ starting points
def simplex_from_face_vectors(Gv):
    """Gv: n x d vectors with sum zero and rank d (to be the gradients of the barycentric coordinates, i.e. minus
    the area vectors up to a factor).  Returns vertices V (centroid 0) with Gv[i].(v_j - v_k) = delta_ij - delta_ik."""
    n, d = Gv.shape
    A = np.hstack([Gv, np.ones((n, 1))])
    return np.linalg.inv(A)[:d, :].T.copy()

def conway_points(alphas):
    """Conway spiral in the plane: P_0 = (0,1), angle O P_i P_{i-1} = 90 degrees, central angles alphas (radians)."""
    pts = [(0.0, 1.0)]; r = 1.0; th = 0.0
    for a in alphas:
        r *= math.cos(a); th += a
        pts.append((r * math.sin(th), r * math.cos(th)))
    return pts

def spiral_start(d, rng, n_left=None, eps=None):
    """Simplex whose face vectors are a perturbed (generally asymmetric) double Conway spiral with n_left + n_right
    = d points besides the apex, random near-exponential central angles, plus a random out-of-plane perturbation."""
    n = d + 1
    if n_left is None: n_left = int(rng.integers(0, d // 2 + 1))
    n_right = d - n_left
    pts = [(0.0, 1.0)]
    for cnt, sign in ((n_right, 1.0), (n_left, -1.0)):
        if cnt == 0: continue
        b = rng.uniform(1.15, 2.0)
        wts = np.array([b ** (-i) for i in range(cnt)] + [b ** (-(cnt - 1))]) * np.exp(rng.normal(0, 0.05, cnt + 1))
        al = wts / wts.sum() * math.pi * rng.uniform(0.9, 1.0)
        for (x, z) in conway_points(al[:cnt])[1:]: pts.append((sign * x, z))
    P = np.array(pts); P = P - P.mean(axis=0)                # balanced planar face vectors (n x 2)
    Gv = np.zeros((n, d)); Gv[:, :2] = P
    if eps is None: eps = 10 ** rng.uniform(-2.5, -0.7)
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
TAUS = {'T': [1e-1, 3e-2, 1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 3e-6, 1e-6],
        'H': [3e-2, 1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 3e-6]}

def one_restart(fast, V0, rng, kicks=5):
    taus = TAUS[fast.obj]; k = {'T': 1, 'H': 2}[fast.obj]
    V = anneal(fast, relabel_by_distance(V0), taus)
    best = fast.values(V)[k]; bestV = V
    for _ in range(kicks):                                   # basin hopping: kick, relabel, re-anneal warm
        sig = 10 ** rng.uniform(-2.5, -0.8)
        Vk = bestV * (1 + sig * rng.normal(size=bestV.shape))
        if rng.random() < 0.5: Vk = relabel_by_distance(Vk)
        Vn = anneal(fast, Vk, taus[4:])
        f = fast.values(Vn)[k]
        if np.isfinite(f) and f < best: best, bestV = f, Vn
    return best, bestV

def search(d, seconds, seed, out, obj='T', mode='mixed'):
    rng = np.random.default_rng(seed); fast = Fast(d, obj); t0 = time.time(); k = 0
    with open(out, 'a') as fh:
        while time.time() - t0 < seconds:
            kind = mode if mode in ('random', 'spiral') else ('random' if k % 2 == 0 else 'spiral')
            V0 = random_start(d, rng) if kind == 'random' else spiral_start(d, rng)
            k += 1
            try:
                f, V = one_restart(fast, V0, rng)
                W, rho = facet_weights(V); m = margins(W)    # independent (least squares) re-evaluation
            except (np.linalg.LinAlgError, FloatingPointError, ValueError):
                continue
            rec = {'d': d, 'seed': seed, 'k': k, 'kind': kind, 'obj': obj, 'best_fast': float(f),
                   'F': float(second_largest(m)), 'T': float(T_value(W, rho)), 'n_stable': int((m > 0).sum()),
                   'cond': float(np.linalg.cond(V - V.mean(axis=0))), 'V': [[float(x) for x in row] for row in V]}
            fh.write(json.dumps(rec) + '\n'); fh.flush()
    print('done d', d, 'obj', obj, 'mode', mode, 'seed', seed, 'restarts', k, 'secs', round(time.time() - t0, 1))

# ----------------------------------------------------------------------------------------------------- self test
def selftest():
    rng = np.random.default_rng(0)
    # (a) fast weights == least-squares weights == exact weights
    for d in (3, 6, 9, 10):
        fast = Fast(d); worst = 0.0; worst_r = 0.0
        for _ in range(50):
            V = rng.normal(size=(d + 1, d)) * np.exp(rng.normal(0, 1, size=(1, d)))
            X, Kinv, w, mu = fast.solve(V); W, rho = facet_weights(V)
            w2 = np.array([W[i, fast.IDX[i]] for i in range(d + 1)])
            worst = max(worst, np.abs(w - w2).max()); worst_r = max(worst_r, np.abs(np.sqrt(-mu) / rho - 1).max())
        V = np.round(rng.normal(size=(d + 1, d)), 3)
        Wq, r2 = exact_facet_weights([[Fraction(str(x)) for x in row] for row in V]); W, rho = facet_weights(V)
        ex = max(abs(float(Wq[i][l]) - W[i, l]) for i in range(d + 1) for l in range(d + 1))
        print('d', d, 'max |fast - lstsq|', worst, 'rho rel err', worst_r, ' max |exact - lstsq|', ex)
    # (b) gradient check
    for obj in ('T', 'H'):
        d = 9; fast = Fast(d, obj, eps=0.05); V = rng.normal(size=(d + 1, d)); x = V.ravel()
        for tau in (1e-1, 1e-2, 1e-3):
            f0, g = fast.smooth(x, tau); num = np.zeros_like(g); h = 1e-6
            for j in range(len(x)):
                xp = x.copy(); xp[j] += h; xm = x.copy(); xm[j] -= h
                num[j] = (fast.smooth(xp, tau)[0] - fast.smooth(xm, tau)[0]) / (2 * h)
            print(obj, 'tau', tau, 'grad err', np.abs(num - g).max(), 'grad norm', np.abs(g).max())
    # (c) elementary geometry
    for d in (2, 3, 5):
        V = np.eye(d + 1)[:, :d] * 1.0; V[d] = (1 - math.sqrt(d + 1)) / d   # regular simplex
        print('regular d', d, 'stable facets', int((margins(facet_weights(V)[0]) > 0).sum()), 'of', d + 1)
    T = np.array([[0, 0.0], [10, 0], [9.5, 1.0]])
    print('obtuse triangle margins', margins(facet_weights(T)[0]))
    # (d) rolling lowers the centre of mass: w_il <= 0 implies rho_l < rho_i  (direct numerical check)
    viol = 0; cases = 0
    for d in (2, 3, 5, 8, 9, 10):
        for _ in range(3000):
            V = random_start(d, rng) if rng.random() < 0.7 else spiral_start(d, rng)
            W, rho = facet_weights(V)
            for i in range(d + 1):
                for l in range(d + 1):
                    if l != i and W[i, l] <= 0:
                        cases += 1; viol += not (rho[l] < rho[i])
    print('pairs with w_il <= 0:', cases, ' violations of rho_l < rho_i:', viol)
    t0 = time.time(); fast = Fast(9); x = rng.normal(size=90)
    for _ in range(2000): fast.smooth(x, 1e-3)
    print('eval+grad per call (us)', (time.time() - t0) / 2000 * 1e6)

if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'selftest': selftest()
    elif cmd == 'search':
        d = int(sys.argv[2]); secs = float(sys.argv[3]); seed = int(sys.argv[4]); out = sys.argv[5]
        obj = sys.argv[6] if len(sys.argv) > 6 else 'T'; mode = sys.argv[7] if len(sys.argv) > 7 else 'mixed'
        search(d, secs, seed, out, obj, mode)
    elif cmd == 'exact':
        V = json.load(open(sys.argv[2]))['V']
        Vq = [[Fraction(x) if isinstance(x, (int, str)) else Fraction(float(x)) for x in row] for row in V]
        print(json.dumps(exact_report(Vq)))
