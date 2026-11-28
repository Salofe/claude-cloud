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
max(0, Y_X - max(0, Y-h)) = max(0, min(Y_X, h - T_X)) (if Y >= h then h - T_X <= Y_X; if Y < h then Y_X < h - T_X).
Y_X and T_X are independent, and Y_X is either 0 or >= lam_X > 1/X = h^a > h, so P(Y_X < h) = M(X). Hence
    (1 - M(X)) E max(0, h - T_X) <= E max(0, min(Y_X, h - T_X)) <= E max(0, h - T_X).
E max(0, h - T_X) = int_0^h G_X(r) dr = h int_0^1 G_X(uh) du, and for r < lam_X, G_X(r) = F(r)/M(X) =
(log X/log(1/r))(1 + O(1/log X)) by Lemmas 1(b), 2 and Mertens. With log X = a log(1/h) the integrand is
a log(1/h)/(log(1/h) + log(1/u)) (1 + o(1)), so the integral tends to a (dominated convergence).
Finally h (1 - F(h)) <= E min(Y, h) <= h. QED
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

## 4. The random-point strategy: what it gives and where it stops

### 4.1 Plain product measures (PROVED: Theorem 5)
For zeta_p ~ Bernoulli(a_p), a_p <= s/p, the point Z has left upper derivative +infinity a.s. The mechanism is the
own chain: with probability bounded below at every scale, the truncation kernel m of Z at n is followed by a gap up
to n^{4s+2}, and then Z sits at distance t <= n^{-4s-2} from a kernel of height <= n^{4s}.
Heuristic refinement (not proved): with tilt s, log m_n / log(next prime) is asymptotically a Dickman-type variable
Delta_s (sum of the points of a Poisson process of intensity s dv/v on (0,1)), and P(Delta_s < 1) =
e^{-gamma s}/Gamma(s+1): 0.56 for s = 1, 0.158 for s = 2, 0.004 for s = 4. At each scale h this is the proportion of
points whose own truncation alone has spike density >> 1. This matches the numerics (Section 5): for s = 1 the median
density grows with k, for s = 2 the median is flat but the 90 percent quantile grows, for s = 4 neither does.

### 4.2 Conditioning on bounded jumps (definition; own chain harmless: PROVED, trivial)
Chain measure pi_{s,beta}: start from a kernel m_0, and given m_i with largest prime p_i choose p_{i+1} among the
primes in (p_i, phi(m_i)^beta] with probability proportional to (s/p) prod_{p_i < p' < p} (1 - s/p'), 0 < beta < 1
(well defined once phi(m_0)^beta > 2 P+(m_0) and P+(m_0) >= 1 + 2^{1/beta}: then phi(m_i)^beta > 2 p_i for all i).
For every such Z and every h in [1/p_{i+1}, 1/p_i): in Lemma 1(a) with Q = p_i the term of the own truncation m_i
in nu((Z - h, Z + h]) is at most M(p_i)/phi(m_i) <= phi(m_i)^{-1} <= p_{i+1}^{-1/beta} <= h^{1/beta} = o(h).
So the own chain is harmless, and (*) holds along the own chain. This removes the obstruction of Theorem 5 but
says nothing about all the other kernels near Z, which carry the mass.

### 4.3 Moments via the product structure: what is computable and what is not
(a) First moment under a product measure, untruncated: E nu((Z, Z+h]) = P(0 < Y - Z <= h) is at least
    P(Y and Z agree on all p <= 1/h) times a constant, i.e. >= c (log 1/h)^{-(1+s)} >> h (own chain again; easy,
    not written out). So untruncated moments are useless, as stated in CONTEXT.
(b) Truncating by the first prime r where Y and Z disagree keeps a product structure beyond r, and reduces the
    first moment to a local limit statement at the single point +-lam_r for the difference of the two tails beyond r.
    For r >= h^{-12/17} this is Proposition 6 again (one further large prime is averaged by Huxley); for
    r < h^{-1/2} it is the same sporadic question as before. In Lebesgue mean the split is exactly Lemma 8.
    So the first-moment computation along any random point reproduces: regular share 5/17 computable, rest open.
(c) Second moments / Fourier (SKETCH, not proved). The characteristic function is explicit,
    E e^{i xi Y} = prod_p (1 - (1 - e^{i xi lam_p})/p), and Vinogradov-type bounds for sum_{P < p <= 2P} e(xi/p)
    save a power P^{-delta(A)} for P^{1+eps} <= |xi| <= P^A. This should give: the part of nu made of
    configurations with at least r_0(A) primes in a band (h^{-c}, h^{-1/2}] has, in L^2(Lebesgue), the same density
    at scale h as at scale h^{c'} up to a relative error h^{c delta}. But |E e^{i xi Y}| itself only decays like
    C/log|xi| on average and returns close to its maximum at rare xi (nu is singular), so no pointwise statement.
(d) THE OBSTRUCTION. Any L^2(Lebesgue) statement has exceptional sets of measure at best a power of h, say
    h^{c delta} = exp(-c delta k log 2) at scale h = 2^-k. The admissible points at scale h (those with the right
    kernel-rich environment at all coarser scales, H3) form a set of Lebesgue measure about exp(-Lambda k log k).
    Chebyshev plus a union bound over scales therefore fails by a factor log k in the exponent: the exceptional set
    could contain every admissible point. To transfer L^2 information to admissible points one needs the L^2 theory
    with respect to a measure carried by the admissible set. For product measures that is Theorem 5 (own chain);
    for the conditioned measures of 4.2 the Fourier transform is no longer a product, and the second moment
    P(Y, Y' in (Z, Z+h]) is again dominated by pairs Y, Y' that share all their primes up to about 1/h (for nu such
    pairs have probability about C/log^2(1/h), cf. CONTEXT), so it needs the same truncation, i.e. the pair correlation of kernels at distance
    < h near Z, which is the original problem one level up.
(e) A stationary random construction cannot converge anyway. For any measure whose law is invariant in the
    loglog-scale (fixed s, fixed beta), the increments of log D_k over an e-fold of k are identically distributed
    and not degenerate (numerics: std 0.75-0.9 per two dyadic scales, not decreasing in k), so D_k(Z) does not
    converge a.s.; the hoped-for "critical parameter" gives at best a stationary sequence. Convergence needs a
    non-stationary, scale-by-scale steered construction with thresholds Lambda_k -> infinity (H2, H3), and its
    analysis needs pointwise control of the sporadic part at every stage.

### 4.4 The missing lemma (exact statement)
For an interval I = (a, a+h] write nu(I) = Reg(I) + Spor(I), where, with a_0 := 12/17 + eps_0 fixed,
    Spor(I) := sum over squarefree m with s_m <= a and primes q with P+(m) < q <= h^{-a_0},
               a - s_m < lam_q <= a + h - s_m, of F_q(a + h - s_m - lam_q)/phi(mq),
and Reg(I) is the same sum over q > h^{-a_0}.
MISSING LEMMA (ML). There exist y > 0 and D in (0, infinity) such that, as h -> 0+, for I = (y, y+h] and I = (y-h, y]:
   (ML1) Spor(I) = (a_0 D + o(1)) h;
   (ML2) Reg(I) = ((1 - a_0) D + o(1)) h.
ML implies F'(y) = D trivially (nu(I) = Reg(I) + Spor(I)), and conversely F'(y) = D gives the sum of ML1 and ML2;
so by itself ML is a restatement of the goal. The content is which half is within reach:
 - ML2 is reduced by Corollary 7 (plus a Brun-Titchmarsh bound for the parents with t_m < h/eps, not written out)
   to a statement about the parent measure A_a at distances t in (h, h^{a_0}) at relative resolution eps:
   A_a((t, (1+eps)t]) = (eps D e^{gamma} + o(1)) t log(1/t). That is information from COARSER scales (it follows
   from nu(J) ~ D |J| for intervals J of length eps t at distance t, up to the comparison of nu with nu_{1/t}).
 - ML1 asks, at one point and for every small h, for the asymptotic weighted number of kernels k = mq in an interval
   of length h whose crossing prime q is below h^{-12/17}, in particular (share 1/2 in the mean, Lemma 8) of
   kernels for which q is confined to an interval of length < 1. No averaging over q is available; the only
   averaging is over the parents m, i.e. over many kernels at distance about 1/q from y, at resolution h << 1/q^2.
   I know no technique that gives this at an individual point of a Lebesgue-null set. An L^2(Lebesgue) version is
   plausible by 4.3(c) but does not transfer (4.3(d)).
The conjectural answer (points with positive finite derivative exist) is unchanged; nothing here supports the
opposite answer either. A disproof route would need a rigidity statement such as: under (*), Spor(I) <=
(a_0 - c) D h infinitely often; I found no mechanism for that (in the mean Spor has exactly the share a_0).

## 5. Numerics (grid CDF of nu_W, W = 1e5, step 1e-6; scripts random_t1.py, random_t2.py, random_t3.py in this folder)
1. Lemma 2: F_W(r)/M(Q_r) at r = 0.9 * 2^-j: 0.974 (j=6), 0.985 (8), 0.988 (10), 0.991 (12), 0.992 (13). Consistent
   with 1 - O(1/log^2(1/r)).
2. Lebesgue-random y in [0.4, 1.6] (200000 points), right density D_R at h = 2^-k: mean 0.49-0.57 (constant);
   median * k = 1.40, 1.41, 1.51, 1.52, 1.54, 1.52, 1.50, 1.54 for k = 6..13; 10 percent quantile about 0.02-0.03;
   P(D_R > 10) about 0.5 percent at every k >= 7 (heavy tail carrying the mean).
3. Product-measure points Z (zeta_p ~ Bernoulli(min(1, s/p)), p <= 1e5, 20000 samples), symmetric density at
   k = 5, 7, 9, 11, 13:  s = 1 (k = 4..13): median 0.81, 0.90, 1.30, 1.82, 2.62, 3.22 (grows);
   s = 2: median 0.39, 0.42, 0.37, 0.36, 0.35, upper quartile 0.80 -> 1.56 (grows);
   s = 3: median 0.12, 0.12, 0.083, 0.075, 0.078;  s = 8: density 0 at all sampled points.
   Restricted to points whose own truncation is light at that scale (own spike density < 0.05), medians:
   s = 1.5: 0.33, 0.29, 0.30, 0.33, 0.33;  s = 2: 0.22, 0.18, 0.20, 0.20, 0.19;
   s = 2.5: 0.124, 0.126, 0.124, 0.110, 0.110;  s = 3: 0.068, 0.064, 0.062, 0.064, 0.064.
   So for every fixed tilt between 1.5 and 3 the DISTRIBUTION of the density is nearly scale-invariant once the own
   chain is removed; there is no sharp critical tilt, the level decreases smoothly in s.
4. Pointwise behaviour (points light at all scales 5..13; s = 2: 2515 points, s = 3: 6994 points): increments of
   log D_R over two dyadic scales have median absolute value 0.39, 0.36, 0.28, 0.24 (k = 5->7, ..., 11->13),
   i.e. about 2.8/k, but standard deviation 0.75-0.88 not decreasing (heavy tails); median |log D_R - log D_L| =
   0.99 (k=5) ... 0.27 (k=13); the spread of the 18 values (two sides, nine scales) has median 1.9 and 1 percent
   quantile 1.1, the same as for Lebesgue-random points (1.98 and 1.12). No ensemble shows pointwise convergence
   for k <= 13, and the tilted ensembles are not flatter than Lebesgue points. The asymptotic regime is out of reach.
5. Proposition 6 (random_t4.py, primes to 2e7, F(u) replaced by M(Q_u)): ratio c_h(t) / (I_h/(t log(1/t))) =
   0.978 (t=1e-4, h=1e-5, 101 primes), 0.993 (t=1e-4, h=3e-6), 0.964 (t=1e-5, h=1e-6), 1.004 (t=1e-5, h=1e-7),
   0.978 (t=2e-6, h=1e-7): equal to 1 up to O(h/t), as stated. In the sporadic direction (t=1e-3, h=1e-5,
   h/t^2 = 10, two primes) the ratio is 1.31: the formula fails there, as expected.

## 6. If someone resumes
- Safe to use: Lemmas 1-3, Proposition 4, Theorem 5, Proposition 6, Corollary 7, Lemma 8 (Section 2).
- Do not spend time on: plain product measures with bounded tilt (Theorem 5); untruncated moments; a fixed-parameter
  (stationary) random construction (4.3(e)); numerics at k <= 13 as evidence of convergence.
- The real target is ML1 (4.4). Possible lines: (i) write out the L^2(Lebesgue) statement of 4.3(c) with a precise
  Vinogradov-type bound, then look for a measure on admissible points (4.2 with slowly varying s and beta, or a
  scale-by-scale steered measure) for which the second moment can be bounded by the Lebesgue one with a loss
  smaller than the power saving: the loss to beat is exp(Lambda k log k) against h^{-c delta} (4.3(d)), so the
  construction must make kernel-rich environments cheap, e.g. by producing them structurally (clusters m q q' ...
  around a few medium kernels) instead of selecting them by rarity. (ii) Extend Theorem 5 to growing tilts with
  conditional Borel-Cantelli (the threshold should be s(u) about log u/(2 loglog u), u = loglog p). (iii) Prove the
  refined Lemma 2 (error 1/log^2) and the near-parent bound needed to make ML2 a consequence of coarser scales.
- Literature used for statements only: Erdős, Amer. J. Math. 61 (1939) (singularity); Schoenberg 1928 (existence of
  the distribution); Huxley, Invent. Math. 15 (1972) and Heath-Brown, J. reine angew. Math. 389 (1988) (primes in
  short intervals); Baker-Harman-Pintz 2001 (exponent 0.525, lower bounds only); Montgomery-Vaughan 1973
  (Brun-Titchmarsh); Jessen-Wintner 1935 (pure type of infinite convolutions). None was consulted online in this
  run; the citations are from memory and should be checked before publication.
