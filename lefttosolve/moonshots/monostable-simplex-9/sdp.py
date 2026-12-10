# Monostable simplex with n = d+1 facets: area vectors a_0..a_{n-1} in R^d, sum 0, rank d.
# Facet i is unstable iff exists j != i with a_i.a_j >= |a_i|^2. Pattern: parent map j(i) for i >= 1 (rooted tree, root 0).
# SDP per pattern: maximize t s.t. M PSD, M 1 = 0, tr M = 1, M[i,par[i]] - M[i,i] >= t (i >= 1).  t* > 0 <=> exists.
import sys, time, numpy as np, cvxpy as cp

def rooted_trees(n):
    # Beyer-Hedetniemi: all unlabeled rooted trees with n nodes as level sequences
    L = list(range(n))
    while True:
        yield L[:]
        p = n - 1
        while p > 0 and L[p] == 1: p -= 1
        if p == 0: return
        q = p - 1
        while L[q] != L[p] - 1: q -= 1
        for i in range(p, n): L[i] = L[i - (p - q)]

def parents(L):
    par = [-1] * len(L); stack = []
    for i, l in enumerate(L):
        while len(stack) > l: stack.pop()
        if stack: par[i] = stack[-1]
        stack.append(i)
    return par

def solve(par, solver='CLARABEL'):
    n = len(par)
    M = cp.Variable((n, n), PSD=True); t = cp.Variable()
    cons = [M @ np.ones(n) == 0, cp.trace(M) == 1]
    for i in range(1, n): cons.append(M[i, par[i]] - M[i, i] >= t)
    pr = cp.Problem(cp.Maximize(t), cons)
    pr.solve(solver=solver)
    return t.value, M.value

if __name__ == '__main__':
    n = int(sys.argv[1]); best = (-9, None); cnt = 0; pos = 0; t0 = time.time()
    res = []
    for L in rooted_trees(n):
        par = parents(L); cnt += 1
        tv, M = solve(par)
        res.append((tv, par))
        if tv > 1e-7: pos += 1
        if tv > best[0]: best = (tv, par)
    res.sort(key=lambda x: -x[0])
    print('n', n, 'trees', cnt, 'feasible(t>1e-7)', pos, 'best t', best[0], 'par', best[1], 'secs', round(time.time() - t0, 1))
    for tv, par in res[:8]: print('  %.6e' % tv, par)
    print('  worst %.6e' % res[-1][0], res[-1][1])
