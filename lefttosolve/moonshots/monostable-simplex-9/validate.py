# (1) random simplices: direct stability test (projection of centroid in relative interior) vs Gram criterion on area vectors
# (2) d = 10: build a simplex from the SDP solution and test monostability directly
import numpy as np, sys
from sdp import solve
rng = np.random.default_rng(1)
def direct_stable(V):
    # V: (d+1) x d vertices. returns list of bools: facet i (opposite vertex i) stable
    n, d = V.shape; G = V.mean(axis=0); out = []
    for i in range(n):
        F = np.delete(V, i, axis=0)           # d points spanning the facet hyperplane
        B = (F[1:] - F[0]).T                  # d x (d-1)
        coef, *_ = np.linalg.lstsq(B, G - F[0], rcond=None)
        lam = np.concatenate([[1 - coef.sum()], coef])   # barycentric coords of projection within facet
        out.append(bool(np.all(lam > 1e-12)))
    return out
def area_vectors(V):
    # outward normals scaled by facet area (up to a common factor): a_i = -grad(lambda_i) scaled; use a_i ∝ -grad lambda_i
    n, d = V.shape
    A = np.hstack([V, np.ones((n, 1))])       # lambda_i(x) = g_i.x + c_i with [g_i c_i] rows of inv(A).T
    Ainv = np.linalg.inv(A)                   # columns: Ainv[:, i] = (g_i, c_i)
    g = Ainv[:d, :].T                         # n x d gradients; |g_i| = 1/H_i ∝ A_i ; outward normal = -g_i/|g_i|
    return -g
def gram_stable(a):
    M = a @ a.T; n = len(M)
    return [bool(all(M[i, j] < M[i, i] - 1e-12 for j in range(n) if j != i)) for i in range(n)]
bad = 0; tot = 0; hist = {}
for d in [2, 3, 4, 6, 9, 10]:
    for _ in range(4000):
        V = rng.normal(size=(d + 1, d)) * rng.uniform(0.2, 3, size=(1, d))
        if rng.random() < 0.5: V[:, 0] *= 8      # elongated ones give fewer stable facets
        s1 = direct_stable(V); s2 = gram_stable(area_vectors(V)); tot += 1
        if s1 != s2: bad += 1
        hist[(d, sum(s1))] = hist.get((d, sum(s1)), 0) + 1
print('random simplices', tot, 'mismatches', bad)
print('min number of stable facets seen per d:', {d: min(k for (dd, k) in hist if dd == d) for d in [2, 3, 4, 6, 9, 10]})
# (2) d=10 from the SDP
par = [-1, 0, 1, 2, 3, 3, 0, 6, 7, 8, 8]
t, M = solve(par); n = len(par)
w, U = np.linalg.eigh(M); print('d=10 SDP t', t, 'eigs', np.round(w, 6))
M2 = M + 2e-4 * (np.eye(n) - np.ones((n, n)) / n)     # make rank exactly 10, keeps margins > 0
w, U = np.linalg.eigh(M2); a = U[:, 1:] * np.sqrt(w[1:])   # n x 10 vectors, sum zero
print('sum a', np.abs(a.sum(axis=0)).max())
V = np.array([np.linalg.solve(np.delete(a, k, axis=0), np.ones(n - 1)) for k in range(n)])
print('d=10 direct stable facets:', direct_stable(V), 'gram:', gram_stable(area_vectors(V)))
