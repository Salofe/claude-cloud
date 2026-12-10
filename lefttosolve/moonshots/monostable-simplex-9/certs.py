# Exact infeasibility certificates for every preorder-labeled (plane) rooted tree with n nodes.
# Pattern: par[i] < i for i = 1..n-1 with the preorder property (par[i] is an ancestor-or-self of i-1).
# Certificate: integers y_1..y_{n-1} >= 0 such that q_y(x) = sum_i y_i x_i (x_i - x_par[i]) is positive definite on sum x = 0.
# Exact check: substitute x_0 = -(x_1+...+x_{n-1}); 2*matrix is an integer symmetric (n-1)x(n-1) matrix B; all leading minors > 0 (Bareiss).
import sys, json, time, numpy as np, cvxpy as cp
from fractions import Fraction

def plane_trees(n):
    # all preorder parent arrays
    def rec(par, path):
        i = len(par)
        if i == n: yield par[:]; return
        for k in range(len(path)):          # attach i to path[k] (ancestor-or-self of i-1)
            p = path[k]
            yield from rec(par + [p], path[:k + 1] + [i])
    yield from rec([-1], [0])

def form_matrix(par, y):
    # returns integer matrix B = 2 * Gram matrix of q_y restricted to x_0 = -sum(x_1..), variables x_1..x_{n-1}
    n = len(par); m = n - 1
    B = [[0] * m for _ in range(m)]
    for i in range(1, n):
        yi = y[i - 1]; p = par[i]
        B[i - 1][i - 1] += 2 * yi                 # y_i x_i^2
        if p != 0:
            B[i - 1][p - 1] -= yi; B[p - 1][i - 1] -= yi      # - y_i x_i x_p
        else:
            for k in range(1, n):                 # - y_i x_i x_0 = + y_i x_i sum_k x_k
                B[i - 1][k - 1] += yi; B[k - 1][i - 1] += yi
    return B

def minors_positive(B):
    m = len(B); A = [row[:] for row in B]; prev = 1
    for k in range(m):
        if A[k][k] <= 0: return False
        for i in range(k + 1, m):
            for j in range(k + 1, m):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev   # exact (Bareiss)
        prev = A[k][k]
    return True

def dual(par):
    n = len(par)
    M = cp.Variable((n, n), PSD=True); t = cp.Variable()
    cons = [M @ np.ones(n) == 0, cp.trace(M) == 1]
    ineq = [M[i, par[i]] - M[i, i] >= t for i in range(1, n)]
    pr = cp.Problem(cp.Maximize(t), cons + ineq); pr.solve(solver='CLARABEL')
    return t.value, np.array([float(c.dual_value) for c in ineq])

if __name__ == '__main__':
    n = int(sys.argv[1]); out = []; worst = -9.0; t0 = time.time(); scales = {}
    for par in plane_trees(n):
        tv, y = dual(par); y = np.maximum(y, 0); y = y / y.sum()
        ok = False
        for S in [20, 50, 100, 300, 1000, 3000, 10**4, 10**5, 10**6]:
            yi = [int(round(v * S)) for v in y]
            if minors_positive(form_matrix(par, yi)): ok = True; break
        if not ok: print('NO CERT', par, tv); sys.exit(1)
        scales[S] = scales.get(S, 0) + 1; worst = max(worst, float(tv))
        out.append({'par': par, 'y': yi, 't': float(tv)})
    json.dump(out, open('certs%d.json' % n, 'w'))
    print('n', n, 'plane trees', len(out), 'all certified exactly; max t*', worst, 'scales', scales, 'secs', round(time.time() - t0, 1))
