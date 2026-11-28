# max number of perfect squares among 18 consecutive terms of an arithmetic progression D0 + delta*i
import math
best = {}
res = []
for delta in range(1, 4001):
    # squares s^2, window start D0 = s0^2 (WLOG first term in window is a square)
    bestd = 0; arg = None
    smax = int(math.isqrt(17 * delta)) + delta  # s0 beyond delta/2.. gaps exceed window quickly
    for s0 in range(0, min(smax, 3 * delta) + 1):
        D0 = s0 * s0
        cnt = 0; idx = []
        s = s0
        while s * s <= D0 + 17 * delta:
            if (s * s - D0) % delta == 0:
                cnt += 1; idx.append((s * s - D0) // delta)
            s += 1
        if cnt > bestd:
            bestd = cnt; arg = (s0, idx)
    res.append((bestd, delta, arg))
res.sort(reverse=True)
for r in res[:15]:
    print(r)
