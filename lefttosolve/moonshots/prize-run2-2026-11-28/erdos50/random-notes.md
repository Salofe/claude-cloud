# Erdős 50, strategy RANDOM POINT: notes and results (28 Nov 2026)

STATUS: PARTIAL. No complete proof of either answer. What is below:
- Section 2: lemmas and one theorem with complete proofs (elementary, plus one cited theorem on primes in short
  intervals for Proposition 6). These are safe to build on.
- Section 3: a structural description of the local density that is HEURISTIC (marked as such).
- Section 4: what the random-point strategy gives, where exactly it stops, and the missing lemma.
- Section 5: numerics. Section 6: if someone resumes.

Main proved statement about the assigned strategy (Theorem 5): for EVERY product measure on prime configurations
with P(p chosen) <= s/p (s any constant), the left upper derivative of F at the random point is +infinity almost
surely. So a plain product measure with bounded tilt can never produce a point with finite derivative; the random
point must come from a measure with unbounded tilt or with conditioning on the jumps.

## 1. Setup and notation
Primes p; lam_p = -log(1 - 1/p), so 1/p < lam_p < 1/(p-1). eps_p independent Bernoulli(1/p);
Y = sum_p eps_p lam_p (finite a.s. since sum lam_p / p < infinity); nu = law of Y; F(y) = P(Y <= y).
For squarefree m: s_m = sum_{p | m} lam_p = log(m/phi(m)); P+(m) = largest prime factor (P+(1) = 1, lam_1 := +infinity).
M(Q) = prod_{p <= Q} (1 - 1/p). T_Q = sum_{p > Q} eps_p lam_p, G_Q(r) = P(T_Q <= r),
F_Q(r) := M(Q) G_Q(r) = P(Y <= r and eps_p = 0 for all p <= Q), F_Q(r) = 0 for r < 0. Note F_1 = F.
The question: is there y > 0 with F'(y) finite and positive (equivalent to the question for phi(n)/n at x = e^{-y}).

Standard inputs used: Chebyshev pi(x) <= 2x/log x; Mertens (sum_{p<=x} 1/p = loglog x + B + O(1/log x),
sum_{p<=x} log p / p = log x + O(1), M(x) = e^{-gamma}/log x (1 + O(1/log x))); Bertrand; and for Proposition 6
only: Huxley's theorem, pi(x+z) - pi(x) = (1 + o(1)) z/log x uniformly for x^theta <= z <= x, any fixed
theta > 7/12 (Huxley 1972; Heath-Brown, J. reine angew. Math. 389 (1988) gives it down to x^{7/12 - o(1)}).

## 2. Proved statements

### Lemma 1 (exact decompositions)
(a) For every Q >= 1 and reals a < b:
    F(b) - F(a) = sum over squarefree m with P+(m) <= Q of (1/phi(m)) [F_Q(b - s_m) - F_Q(a - s_m)].
(b) F_Q(r) = F(r) for 0 <= r < lam_Q.
(c) (first crossing) for y >= 0, h > 0:
    nu((y, y+h]) = sum over squarefree m with s_m <= y, and primes q > P+(m) with y - s_m < lam_q <= y + h - s_m,
                   of (1/phi(mq)) F_q(y + h - s_m - lam_q).
Proof. (a) Condition on (eps_p)_{p <= Q}. The event {eps_p = 1 exactly for p | m, p <= Q} has probability
prod_{p|m} (1/p) prod_{p<=Q, p not | m} (1 - 1/p) = M(Q)/phi(m), and on it Y = s_m + T_Q with T_Q independent.
(b) If eps_p = 1 for some p <= Q then Y >= lam_p >= lam_Q > r. (c) On {y < Y <= y+h} let q be the least chosen
prime at which the partial sum (primes in increasing order) exceeds y, and m the product of the chosen primes
below q. Then s_m <= y < s_m + lam_q and Y = s_{mq} + T_q. Distinct (m, q) give disjoint events, of probability
(M(q)/phi(mq)) G_q(y + h - s_{mq}). QED

### Lemma 2 (the spike function F near 0)
For 0 < r < log 2 let Q_r = max{p : lam_p > r}. Then
    M(Q_r) (1 - 16/log Q_r) <= F(r) <= M(Q_r),
hence F(r) = (e^{-gamma}/log(1/r)) (1 + O(1/log(1/r))) as r -> 0, and F(r) >= c_2/log(2/r) for 0 < r <= 1.
Proof. Put Q = Q_r. By Lemma 1(b), F(r) = M(Q) G_Q(r) <= M(Q). The next prime Q+ satisfies lam_{Q+} <= r and
Q+ <= 2Q, so r >= 1/(2Q). E T_Q = sum_{p>Q} lam_p/p <= 2 sum_{p>Q} 1/p^2 <= 2 int_Q^inf 2 pi(x) x^{-3} dx
<= 8/(Q log Q). Markov: P(T_Q > r) <= 16/log Q. Also log(1/r) = log Q + O(1) because Q - 1 < 1/r < 2Q.
Positivity for all r is clear (F(r) >= M(N) G_N(r) > 0 for N large). QED
Remark (not needed): the true error is O(1/log^2): T_Q > r needs two chosen primes q1 < q2 with
1/q1 + 1/q2 > about 1/Q. Numerics in Section 5 agree (deficit 0.8 percent at r = 2^-13).

### Lemma 3 (spike at every kernel)
For squarefree m with P = P+(m) and every delta > 0:
    F(s_m + delta) - F(s_m) >= F(min(delta, lam_P / 2)) / phi(m).
Proof. Lemma 1(a) with Q = P; all terms are >= 0 (F_P is nondecreasing); the term of m itself is
(1/phi(m)) (F_P(delta) - F_P(0)), F_P(0) = M(P) prod_{p>P}(1 - 1/p) = 0, and F_P(delta) >= F_P(min(delta, lam_P/2))
= F(min(delta, lam_P/2)) by Lemma 1(b). QED
In particular the right derivative of F at every kernel s_m is +infinity.

### Proposition 4 (necessary condition (*))
Suppose F'(y) exists and is finite. Then y is not a kernel and, for every C > 0, only finitely many squarefree k
satisfy 0 < t_k := |y - s_k| < 1/2 and t_k phi(k) log(1/t_k) <= C.
Proof. Let D = F'(y) and suppose infinitely many such k. Only finitely many k have phi(k) <= Phi, so phi(k) -> inf
and t_k <= C/(phi(k) log 2) -> 0 along them. Fix eps in (0,1). With P = P+(k) we have lam_P/2 >= 1/(2P) >=
1/(4 phi(k)) >= t_k log(1/t_k)/(4C) >= t_k (log 2)/(4C). So min(eps t_k, lam_P/2) >= c_1 t_k, c_1 = min(eps, log2/(4C)),
and by Lemmas 3 and 2, for k large,
    F(s_k + eps t_k) - F(s_k) >= c_2 / (phi(k) log(2/(c_1 t_k))) >= c_2 / (2 phi(k) log(1/t_k)) >= c_2 t_k / (2C).
If s_k = y - t_k the left side is F(y - (1-eps) t_k) - F(y - t_k) = D eps t_k + o(t_k); if s_k = y + t_k it is
F(y + (1+eps) t_k) - F(y + t_k) = D eps t_k + o(t_k). So c_2/(2C) <= D eps + o(1). Choosing eps < c_2/(4C(D+1))
gives a contradiction. QED

### Theorem 5 (plain product measures with bounded tilt never work)
Let a_p in [0,1] with a_p <= s/p for all p (s > 0 a constant) and sum_p a_p = infinity. Let zeta_p be independent
Bernoulli(a_p), S = {p : zeta_p = 1}, Z = sum_p zeta_p lam_p, m_n = product of the primes of S up to n,
t_n = Z - s_{m_n} = sum_{p in S, p > n} lam_p. Then almost surely
    liminf_n t_n phi(m_n) log(1/t_n) = 0   and   limsup_{t -> 0+} (F(Z) - F(Z - t))/t = +infinity.
In particular F has no finite derivative at Z, almost surely. (The case a_p = 1/p is Z = Y, i.e. nu itself.)
Proof. S is infinite a.s. (Borel-Cantelli II), so t_n > 0, t_n -> 0. Put L = 4s + 2, tau_n = t_n phi(m_n) log(1/t_n).
For x large consider the three events, which depend on disjoint sets of primes and are independent:
  E1 = {log m_x <= 4 s log x}: E log m_x = sum_{p<=x} a_p log p <= s (log x + O(1)) <= 2 s log x, so P(E1) >= 1/2.
  E2 = {zeta_p = 0 for x < p <= x^L}: P(E2) >= prod (1 - s/p) >= exp(-2s sum_{x<p<=x^L} 1/p) >= L^{-2s}/2.
  E3 = {sum_{p > x^L} zeta_p lam_p <= x^{-L}}: the mean is <= 8s/(x^L L log x), so P(E3) >= 1/2.
On E1 and E2 and E3: 0 < t_x <= x^{-L}, phi(m_x) <= x^{4s}, and since u log(1/u) increases on (0, 1/e),
tau_x <= x^{4s-L} L log x = x^{-2} L log x -> 0. Hence P(tau_n <= eta) >= g := L^{-2s}/8 for every eta > 0 and all
large n, so P(tau_n <= eta infinitely often) >= g, and P(liminf tau_n = 0) >= g > 0. Changing zeta_p for finitely
many p <= P_0 leaves t_n unchanged for n >= P_0 and multiplies phi(m_n) by a bounded factor, so {liminf tau_n = 0}
is a tail event; by Kolmogorov's 0-1 law it has probability 1.
Derivative: along a subsequence with tau_n -> 0 we have t_n <= 1/(4 phi(m_n)) eventually (otherwise
tau_n > log(1/t_n)/4 -> infinity), so min(t_n, lam_P/2) = t_n with P = P+(m_n) (as lam_P/2 >= 1/(4 phi(m_n))), and
Lemma 3 with Lemma 2 gives (F(Z) - F(Z - t_n))/t_n >= c_2/(phi(m_n) t_n log(2/t_n)) >= c_2/(2 tau_n) -> infinity. QED
Remark. The same proof with Borel-Cantelli over independent blocks (heuristically) covers tilts s(p) -> infinity as
long as sum over loglog-scales u of s(u) (4 s(u))^{-2 s(u)} diverges, i.e. s(u) up to about log u / (2 loglog u),
u = loglog p. Not written out; only the bounded case is proved.

### Proposition 6 (crossing weight of one parent in the regular range)
For a parent at distance t from y define the crossing weight
    c_h(t) := sum over primes q with t < lam_q <= t + h of F(t + h - lam_q)/(q - 1).
Fix theta in (7/12, 1) and eps in (0, 1/2). Then, uniformly for t^{2-theta} <= h <= eps t, as t -> 0,
    c_h(t) = (1 + O(eps) + o(1)) I_h / (t log(1/t)),   I_h := int_0^h F(u) du = (1 + O(1/log(1/h))) e^{-gamma} h / log(1/h).
Proof. lam_q in (t, t+h] iff q in [a, b), a = 1/(1 - e^{-(t+h)}), b = 1/(1 - e^{-t}); b = (1 + O(t))/t and
b - a = (1 + O(eps)) h/t^2 >= (1/2) b^{theta}. Cut (t, t+h] into N equal pieces J_i = (t + (i-1)h/N, t + ih/N]; the
matching q-intervals have length (1 + O(eps)) h/(N t^2) >= b^{theta'} for a fixed theta' in (7/12, theta) once t is
small, so by Huxley's theorem each contains (1 + o(1) + O(eps)) h/(N t^2 log(1/t)) primes. For lam_q in J_i,
F(h (N-i)/N) <= F(t + h - lam_q) <= F(h (N-i+1)/N) and 1/(q-1) = t (1 + O(eps)). Summing over i,
    c_h(t) = (1 + O(eps) + o(1)) (1/(t log(1/t))) (I_h + O(h F(h)/N)),
and h F(h) <= 2 I_h (1 + o(1)) because F is nondecreasing and F(h/2) ~ F(h). Let N -> infinity slowly. The formula
for I_h follows from Lemma 2 by integrating. QED

### Corollary 7 (rigorous lower bound: the regular part of the right increment)
Fix theta in (7/12,1), eps in (0,1/2). For y > 0 and h > 0 let Reg(y, h) be the set of squarefree m with s_m < y,
t_m := y - s_m, t_m^{2-theta} <= h <= eps t_m, and lam_{P+(m)} > t_m + h. Then as h -> 0
    F(y + h) - F(y) >= (1 - O(eps) - o(1)) (e^{-gamma} h / log(1/h)) sum_{m in Reg(y,h)} 1/(phi(m) t_m log(1/t_m)).
Proof. Keep in Lemma 1(c) only the terms with m in Reg(y,h). For such m and q in the sum, q > P+(m) holds
automatically (lam_q <= t_m + h < lam_{P+(m)}), and the argument u = t_m + h - lam_q of F_q lies in [0, h) with
h <= eps t_m < lam_q, so F_q(u) = F(u) by Lemma 1(b). The inner sum is c_h(t_m); apply Proposition 6. QED
Remarks. (i) With Brun-Titchmarsh instead of Huxley one gets a matching UPPER bound, up to a constant factor, for
the terms with h >= t_m^{2 - delta}. (ii) Nothing of this kind is available for parents with t_m > h^{1/2}: there
the q-interval has length < 1.

### Lemma 8 (how much of the mass is "sporadic", in Lebesgue mean; exact)
For a configuration and a level 0 <= y < Y let q(y) be the first-crossing prime of Lemma 1(c). For X >= 2, h > 0:
    int_0^inf P(y < Y <= y + h, q(y) <= X) dy = E[ max(0, min(Y_X, h - T_X)) ],   Y_X := Y - T_X,
while int_0^inf P(y < Y <= y+h) dy = E min(Y, h). Consequently, for X = h^{-a} with fixed a in (0,1), the share of
the Lebesgue-averaged mass of h-windows that is produced by crossing primes q <= h^{-a} tends to a as h -> 0.
Proof. q(y) <= X iff y < Y_X. So the y-set is [max(0, Y - h), Y) intersected with [0, Y_X), of length
max(0, Y_X - max(0, Y-h)) = max(0, min(Y_X, h - T_X)). Y_X and T_X are independent; P(Y_X < h) <= M(X) + o(1)... more
simply E max(0, h - T_X) = h int_0^1 G_X(uh) du and G_X(r) = F(r)/M(X) = (log X/log(1/r))(1 + O(1/log X)) for
r < lam_X by Lemmas 1(b) and 2, which gives a h (1 + o(1)); the correction from {Y_X < h} is O(h P(Y_X < h)) = o(h)
(nu_X has no mass near 0 except the atom M(X) at 0, and nu is continuous). E min(Y,h) = h (1 - o(1)). QED
Meaning: for the scale h, a share 1/2 of the mass (on average over y) comes from kernels k = m q whose crossing
prime is below h^{-1/2}, where "q in an interval of length h q^2 < 1" is a yes/no event; the share for which the
asymptotic prime number theorem in short intervals applies (q >= h^{-12/17}) is only 5/17.

## 3. Structure of the local density (HEURISTIC, not proved)
H1 (parent measure). For y put A_y := sum over squarefree m with s_m < y and lam_{P+(m)} > y - s_m of
   delta_{y - s_m}/phi(m) (the "eligible parents" seen from y). Lemma 1(c) says
   nu((y, y+h]) = int c_h(t; P) dA_y(t) exactly (with c_h using F_q; for t >= h/eps it is the c_h of Prop. 6).
   If nu has density about d_t(y) at scale t at distance t to the left of y, then dA_y(t) is about
   e^{gamma} log(1/t) d_t(y) dt, and Proposition 6 turns into
       D_R(y, h) := nu((y, y+h])/h  ~  (1/log(1/h)) int_h^1 d_t(y) dt/t  +  O(d/log(1/h)).
   So the right density at scale h = 2^-k is a Cesaro mean over the k dyadic shells to the LEFT of y:
       D_k ~ (1/k) sum_{j <= k} X_j,   X_j = density of nu on (y - 2^-j, y - 2^-j-1].
   (The left density nu((y-h, y])/h is governed by the same shells, with y - h in place of y.)
   Only the shells with j > 0.71 k are covered by Corollary 7; shells j < k/2 are sporadic (Lemma 8).
H2 (increments). D_{k+1} - D_k ~ (X_{k+1} - D_k)/k. The shell density X_j is heavy-tailed: a kernel of height
   phi(m) = lambda 2^j / j^2 at distance about 2^-j changes X_j by about 1/lambda (the spike of m has mass
   e^{-gamma} log 2 / (phi(m) log^2(1/t)) on (t, 2t]), and a kernel of height lambda 2^j / j at distance
   2^{-j(1+c)} changes the density at scale 2^-j by about 1/lambda. Condition (*) (Proposition 4) says exactly that
   all such lambda must tend to infinity along the scales. So at a point of differentiability each scale is a sum of
   MANY small kernel contributions, each o(1/k) of the density; the typical relative change per dyadic scale is
   O(1/k) (numerics: median k |log D_{k+1}/D_k| about 1.4), but a positive limit needs the shells to keep the
   density X_j ~ D, which at Lebesgue-typical points they do not (there the median of D_k decays like 1.5/k for
   k <= 13).
H3 (cost). At a Lebesgue-typical point the number of kernels of height lambda 2^j/j in shell j is Poisson-like
   with mean of order lambda/j. A point of differentiability needs about lambda times a constant of them in every
   shell (so that the heavy 56 percent of the mean, which typical points lack, is replaced by many light kernels).
   Per shell this has probability about (C/j)^{lambda}; over j <= k: exp(-lambda k log k (1+o(1))). So the admissible
   points at scale h = 2^-k form a set of Lebesgue measure about exp(-Lambda_k k log k) with Lambda_k -> infinity:
   much smaller than any power of h.
