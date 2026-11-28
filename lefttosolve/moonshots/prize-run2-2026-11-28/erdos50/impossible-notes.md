# Erdős 50: adversarial attempt to prove Erdős's expected answer ("no point with positive finite derivative")

Researcher role: try to prove that the distribution function of phi(n)/n has NO point with a positive finite
derivative, and so test the "such points exist" heuristic of CONTEXT.md adversarially.
Date: 28 Nov 2026. Self-contained. Labels: [PROVED] = complete proof written below; [OUTLINE] = every step
identified and checked, epsilons not all written; [HEURISTIC] = not a proof; [NUMERIC] = computation.

## 0. Verdict

STATUS: PARTIAL. I have no proof of either answer. Nothing below settles the problem.

What is proved (Section 2):
- Lemma 1 (tail estimates), Lemma 2 (spike lemma with explicit constant), Lemma 3 (two exact decompositions).
- Theorem 1 (truncation normal form) [PROVED]: F'(y) = D if and only if the truncated atomic measures nu_Q are
  asymptotically flat with density D at their own resolution 1/Q on both sides of y. In kernel language:
  sum of 1/phi(m) over squarefree m with P+(m) <= Q and y < s_m <= y + R/Q is ~ e^gamma D R log(Q)/Q for
  every fixed R > 0 (same on the left). This removes the infinite tail from the problem completely.
- Corollary 1 [PROVED]: necessary condition (*) (no kernel k with t_k phi(k) log(1/t_k) bounded).
- Corollary 2 [PROVED]: at a point with F'(y) = D > 0 every window (y, y+1/Q] contains a number of
  Q-smooth kernels that tends to infinity, none of which carries a positive proportion of the window.
- Proposition 3 [OUTLINE]: sub-resolution flatness. If F'(y) = D then also Q nu_P((y, y+1/Q]) -> D for
  P = Q^theta, every fixed theta in (12/17, 1]. So the largest prime factor of the kernels in the window is
  log-uniform on [Q^{12/17}, Q] with respect to the weights 1/phi.

What the adversarial analysis found (Section 3, heuristic):
- A genuine downward drift exists. In a homogeneous mean-field model of the exact largest-prime recursion,
  points with no heavy kernels have density decaying like 1/log(1/h) with a Dickman height profile; the
  stationary equation (constant density) has no solution. This is the best candidate mechanism for Erdős's
  answer that I found, and it explains the observed c/k decay at Lebesgue-typical points.
- The drift does not give a proof. It is a statement about averages; the dyadic density is an exact martingale
  under Lebesgue measure, so in every cell one half gains what the other loses, the required compensation
  (relative size about 1/log(1/h) per e-fold of scale) is of the size of the natural fluctuations, and
  differentiability only asks for o(1) flatness. Every one of the mechanisms (a)-(d) reduces to the same
  missing input: the distribution of the kernels s_m at the scale of their mean spacing.
- Barrier [PROVED, Section 3.3]: two models with the same convolution structure and the same 1/j mass per
  dyadic scale have opposite answers (Poissonised continuous model: every y > 0 has a positive finite
  derivative; lacunary model: no point has one). So no argument using only self-similarity, one-sided spikes
  and the size of the per-scale weights can decide the question. The arithmetic of {lam_p} must enter.

My assessment: Erdős's expected answer is probably FALSE (such points probably exist), in agreement with
CONTEXT.md, but for a sharper reason than "sum 1/k diverges, sum 1/k^2 converges": see 3.1. The exact missing
lemmas for both directions are stated in Section 5.

## 1. Setup

p, q denote primes. lam_p = -log(1 - 1/p), so 1/p < lam_p < 1/(p-1) <= 2/p. eps_p independent Bernoulli(1/p).
Y = sum_p eps_p lam_p (converges a.s. because sum_p lam_p/p < infinity), nu = law of Y, F(y) = nu((-inf, y]).
nu is continuous (Lévy's criterion for infinite convolutions of discrete laws: sum_p (1 - max atom) = sum 1/p
= infinity) and f(c) = P(Y > -log c), so f has a positive finite derivative at x in (0,1) iff F has one at
y = -log x in (0, infinity). For squarefree m ("kernel"): s_m = sum_{p|m} lam_p = log(m/phi(m)), P+(m) = largest
prime factor (P+(1) = 1). For real Q >= 2: Y_Q = sum_{p <= Q} eps_p lam_p, T_Q = sum_{p > Q} eps_p lam_p
(independent, Y = Y_Q + T_Q, T_Q >= 0), nu_Q = law of Y_Q, M(Q) = prod_{p <= Q} (1 - 1/p), G_Q(r) = P(T_Q <= r).

    nu_Q = sum over squarefree m with P+(m) <= Q of (M(Q)/phi(m)) delta_{s_m}.                      (1.1)

(The hit set equals the prime set of m with probability prod_{p|m} (1/p) prod_{p<=Q, p∤m} (1-1/p) = M(Q)/phi(m).)
Mertens: M(x) = (e^{-gamma}/log x)(1 + O(1/log x)); explicitly M(x) > e^{-gamma}/(log x (1 + 1/log^2 x)) for
x > 1 (Rosser-Schoenfeld 1962, (3.30)), hence M(x) >= 0.36/log x for x >= 4.

## 2. Rigorous results

### Lemma 1 (tail). For Q >= 2 and r > 0:
(a) for every R >= Q: G_Q(r) >= (M(R)/M(Q)) (1 - 2/(R r)). In particular G_Q(r) >= M(max(Q, 4/r))/(2 M(Q)).
(b) G_Q(r) <= prod_{Q < p < 1/r} (1 - 1/p).
(c) P(T_Q >= u) <= exp(2 - uQ/2) for all u >= 0.
(d) for each fixed eta > 0: G_Q(eta/Q) -> 1 as Q -> infinity.

Proof. E T_R = sum_{p>R} lam_p/p <= sum_{n > floor(R)} 1/(n(n-1)) = 1/floor(R) <= 2/R.
(a) {T_Q <= r} contains {no p in (Q,R] is hit} ∩ {T_R <= r}; the events are independent, the first has
probability M(R)/M(Q), the second at least 1 - E T_R/r by Markov. Take R = max(Q, 4/r) for the last claim.
(b) If some p in (Q, 1/r) is hit then T_Q >= lam_p > 1/p > r.
(c) With theta = Q/2 and p > Q: theta lam_p < theta * 2/Q = 1, and e^x - 1 <= 2x on [0,1], so
log E exp(theta T_Q) <= sum_{p>Q} (e^{theta lam_p} - 1)/p <= 2 theta E T_Q <= 2 theta * 2/Q = 2. Markov.
(d) By (a) with R = KQ/eta: G_Q(eta/Q) >= (M(KQ/eta)/M(Q)) (1 - 2/K), and M(KQ/eta)/M(Q) -> 1 by Mertens.
Let Q -> infinity, then K -> infinity. ∎

### Lemma 2 (spike lemma) [PROVED]. For squarefree m and 0 < delta <= 1:
    nu([s_m, s_m + delta]) >= M(Q)/(2 phi(m)) >= 0.18/(phi(m) log Q),   Q = max(P+(m), 4/delta).
Proof. {Y_Q = s_m} ∩ {T_Q <= delta} is contained in {Y in [s_m, s_m+delta]}; by (1.1) and Lemma 1(a) (where
max(Q, 4/delta) = Q) its probability is (M(Q)/phi(m)) G_Q(delta) >= M(Q)/(2 phi(m)); Q >= 4 and Mertens. ∎
[NUMERIC] phi(m) log(4/delta) nu([s_m, s_m+delta]) lies in [0.35, 0.75] for m in {2,3,6,5,30,77,210,13} and
delta in {1e-2,...,3e-5} (script sanity.py). Known in the literature in sharper form: Erdős 1974
(modulus of continuity), Tenenbaum-Toulmonde 2006 (asymptotic expansion of the spike at phi/n = 1, and the
statement that the local behaviour at any point is governed by the behaviour at 1).

### Lemma 3 (exact decompositions) [PROVED].
(i) Crossing formula. For y >= 0, h > 0:
    nu((y, y+h]) = sum over squarefree k = m q, q = P+(k), with s_m <= y < s_k <= y+h of
                   (M(q)/phi(k)) G_q(y + h - s_k).
(ii) Largest-prime identity. For 2 <= P < Q and every Borel set W:
    nu_Q(W) = (M(Q)/M(P)) nu_P(W) + sum_{P < q <= Q} (1/q)(M(Q)/M(q)) nu_{q-}(W - lam_q),
where nu_{q-} is the law of sum_{p < q} eps_p lam_p.
Proof. (i) Almost surely infinitely many primes are hit. List the hit primes increasingly; Y > y iff some
partial sum exceeds y; let q be the first hit prime at which it does and m the product of the hit primes
below q. The event {hit set below q = primes of m, q hit, T_q <= y + h - s_k} has probability
(M(q-)/phi(m)) (1/q) G_q(y+h-s_k) = (M(q)/phi(k)) G_q(y+h-s_k); the events are disjoint and exhaust {y<Y<=y+h}.
(ii) Condition on the largest hit prime q in (P,Q] (probability (1/q) M(Q)/M(q); none: M(Q)/M(P)). ∎

### Theorem 1 (truncation normal form) [PROVED]. Let y > 0 and D in [0, infinity). Equivalent:
(i) F'(y) = D.
(ii) (a) for every fixed R > 0:  Q nu_Q((y, y + R/Q]) -> R D  and  Q nu_Q((y - R/Q, y]) -> R D  (Q -> infinity);
     (b) there are C, r_0 > 0, Q_0 with nu_Q((y - r, y + r]) <= C r for all Q >= Q_0 and 1/Q <= r <= r_0.
Equivalently (by (1.1) and Mertens), (a) says: for every fixed R > 0,
    sum of 1/phi(m) over squarefree m, P+(m) <= Q, y < s_m <= y + R/Q   =  (e^gamma D R + o(1)) log(Q)/Q,
and the same for y - R/Q < s_m <= y.

Proof. Write B(a,b) = nu((a,b]). (i) means B(y,y+h)/h -> D and B(y-h,y)/h -> D; it implies
    B(a,b) = D (b-a) + o(max(|a-y|,|b-y|))  as a, b -> y.                                         (2.1)

(i) => (ii). Upper bounds. For an interval J = (a,b] and eta > 0, {Y_Q in J} ∩ {T_Q <= eta/Q} is contained in
{Y in (a, b + eta/Q]}, so
    nu_Q(J) <= B(a, b + eta/Q)/G_Q(eta/Q).                                                         (2.2)
With eta = 1, G_Q(1/Q) >= M(4Q)/(2M(Q)) >= 1/4 for large Q, so (2.1), (2.2) give (b) (r_0 from (2.1)).
With J = (y, y+R/Q] and fixed eta, (2.1), (2.2) and Lemma 1(d) give limsup Q nu_Q(J) <= D(R + eta); let eta -> 0.
Same for J = (y - R/Q, y]: B(y - R/Q, y + eta/Q) = (D(R+eta) + o(1))/Q.
Lower bounds. Let J = (a, b] be (y, y+R/Q] or (y-R/Q, y]. If Y in J then either Y_Q in J or Y_Q <= a. So
    B(a,b) <= nu_Q(J) + E_2,   E_2 = P(Y_Q <= a, Y_Q + T_Q in J).
Fix eta in (0,1) and an integer L >= 2 and split according to the position of Y_Q:
 - Y_Q in (a - eta/Q, a]: probability <= nu_Q((a - eta/Q, a]) <= (2 D eta + o(1))/Q by (2.2), (2.1), Lemma 1(d).
 - Y_Q in (a - L/Q, a - eta/Q]: then T_Q > eta/Q; by independence the probability is at most
   (1 - G_Q(eta/Q)) nu_Q((a - L/Q, a]) = o(1) * O(L/Q) = o(1/Q) by Lemma 1(d) and (b).
 - Y_Q in (a - (i+1)/Q, a - i/Q], i >= L, (i+1)/Q <= r_0/2: then T_Q > i/Q, probability <= e^{2 - i/2} by
   Lemma 1(c). With S_i = nu_Q((a - i/Q, a]) <= C' i/Q (from (b)), summation by parts gives
   sum_{i>=L} (S_{i+1} - S_i) e^{2-i/2} <= C'' L e^{-L/2}/Q.
 - Y_Q <= a - r_0/2 + 1/Q: then T_Q > r_0/2 - 1/Q, probability <= e^{3 - r_0 Q/4} = o(1/Q).
Hence Q nu_Q(J) >= Q B(a,b) - 2 D eta - C'' L e^{-L/2} - o(1) = D R - 2 D eta - C'' L e^{-L/2} - o(1).
Let Q -> infinity, then eta -> 0, L -> infinity. This proves (a).

(ii) => (i). Let h -> 0 and Q = 1/h. Right side. Lower bound: {Y_Q in (y, y+(1-eta)h]} ∩ {T_Q <= eta h} is
contained in {Y in (y, y+h]}, so B(y,y+h) >= nu_Q((y, y+(1-eta)/Q]) G_Q(eta/Q) = (D(1-eta) + o(1)) h by (a)
(R = 1-eta) and Lemma 1(d). Upper bound: B(y,y+h) <= nu_Q((y,y+h]) + E_2 with E_2 as above (a = y), and the
same four-way split, now using (a) with R = eta for the first piece and (b) for the others, gives
E_2 <= (D eta + C'' L e^{-L/2} + o(1)) h. So B(y,y+h)/h -> D. Left side: the same with J = (y-h, y]:
lower bound nu_Q((y-h, y-eta h]) G_Q(eta/Q) = (D(1-eta) + o(1)) h (difference of (a) for R = 1 and R = eta);
upper bound nu_Q((y-h,y]) + E_2 with a = y-h, whose first piece is nu_Q((y-(1+eta)h, y-h]) = (D eta + o(1)) h
(difference of (a) for R = 1+eta and R = 1). ∎

Remarks. 1. I believe (b) is redundant (it should follow from (a) by a bootstrap on the union bound
nu_Q(J) <= nu_{Q/R}(J) + sum_{Q/R < p <= Q} (1/(p-1)) nu_Q(J - lam_p)), but I did not write this out; (b) is
kept as a hypothesis. Only the direction (i) => (ii) is used below.
2. [NUMERIC] nu_Q((y,y+R/Q])/nu((y,y+R/Q]) at 4000 random y: 5%/50%/95% quantiles 0.75/0.99/1.10 for Q = 4096,
R = 1 and 0.94/1.00/1.04 for R = 4 (sanity.py); the spread shrinks slowly with Q, as Lemma 1(d) predicts
(error terms of relative size log(1/eta)/log Q).

### Corollary 1 (necessary condition (*)) [PROVED]. If F'(y) = D is finite, then
    pi_k := t_k phi(k) log(1/t_k) -> infinity  along squarefree k with t_k = |y - s_k| -> 0, t_k > 0.
If only limsup_{h->0} nu((y-h,y+h))/h <= C < infinity, then liminf pi_k >= c_0/C for an absolute c_0 > 0.
Proof. Let t = t_k, fix eta in (0,1], and put J = [s_k, s_k + eta t]. Both endpoints of J are within 2t of
y, so nu(J) <= D eta t + o(t) by (2.1). By Lemma 2, nu(J) >= 0.18/(phi(k) log max(P+(k), 4/(eta t))). Hence
    phi(k) t log max(P+(k), 4/(eta t)) >= 0.18/(D eta + o(1)).                                    (2.3)
If P+(k) <= 1/t^2 the logarithm in (2.3) is at most 3 log(1/t) for small t, so pi_k >= 0.06/(D eta + o(1)).
If P+(k) > 1/t^2 then phi(k) >= P+(k) - 1 >= 1/t^2 - 1 and pi_k >= (1/t - t) log(1/t) -> infinity.
So liminf pi_k >= 0.06/(D eta) for every eta in (0,1], i.e. pi_k -> infinity. Bounded version: take eta = 1
and use nu(J) <= nu((y-2t, y+2t)) <= (C + o(1)) 2t in place of (2.1); this gives c_0 = 0.03. ∎

### Corollary 2 (many kernels, none dominant) [PROVED]. Let F'(y) = D > 0. Let n(Q) be the number of
squarefree m with P+(m) <= Q and y < s_m <= y + 1/Q. Then n(Q) -> infinity, and the largest single weight
max 1/phi(m) over these m is o(log(Q)/Q), i.e. o(1) times the total weight.
Proof. For such m, t_m <= 1/Q and (*) gives 1/phi(m) = o(t_m log(1/t_m)) = o(log(Q)/Q) uniformly (x log(1/x)
is increasing near 0). The total weight is (e^gamma D + o(1)) log(Q)/Q by Theorem 1. ∎

### Proposition 3 (sub-resolution flatness) [OUTLINE]. Let F'(y) = D in [0, infinity) and 12/17 < theta <= 1.
Then Q nu_P((y, y+1/Q]) -> D for P = Q^theta (also on the left). Equivalently the weight of the kernels in
(y, y+1/Q] with P+(m) in (Q^theta, Q] is (e^gamma D (1-theta) + o(1)) log(Q)/Q.
Outline. Lemma 3(ii) with W = (y, y+1/Q]. Cut (P, Q] into blocks (X, X(1+1/L)]. For q in a block the
weight (1/q) M(Q)/M(q) is (1+O(1/L))(log X)/(X log Q). nu_{q-} may be replaced by nu_X at relative cost
O(1/(L log X)) (union bound over a second hit in the block, bounded with Brun-Titchmarsh). Then
sum_{q in block} nu_X(W - lam_q) = integral of nu_X(dz) #{q in block: lam_q in (y-z, y-z+1/Q]}; the inner
count is the number of primes in an interval of length (1+o(1)) X^2/Q >= X^{7/12+eps}, which is
(1+o(1)) X^2/(Q log X) by Huxley's theorem (this is where theta > 12/17 is used), uniformly in z, for z in
J_X = (y - lam_X, y - lam_{X(1+1/L)}] up to boundary layers of length 1/Q. By (2.1), (2.2) and the lower-bound
argument of Theorem 1, nu_X(J_X) = (D + o(1)) |J_X| = (D + o(1))/(L X) for fixed L. Summing the L log(Q/P)
blocks: the sum in Lemma 3(ii) is (D (1-theta) + o(1))/Q. Since Q nu_Q(W) -> D (Theorem 1) and
M(Q)/M(P) -> theta, the claim follows. ∎ (Under a Cramér-type hypothesis on primes in intervals of length
x^eps the range becomes theta > 1/2. Below Q^{1/2} the windows W - lam_q are sparse and no theorem applies.)

## 3. Adversarial analysis of the four mechanisms

Vocabulary for this section (all [HEURISTIC] unless marked). Fix y, a window W = (y, y+h], Q = 1/h,
u = log Q. A kernel m in W with P+(m) <= Q has "class" x = phi(m) h and carries the share
e^{-gamma}/(x D u) of the window's mass D h (by (1.1) and Mertens). (*) says exactly: no kernel of class
x <= C/u, for every C eventually, i.e. every single share tends to 0. Theorem 1 says: the shares add up to 1.

### 3.1 (a) Does positivity of the density force a heavy kernel? The drift, and why it is not a proof

The mean-field recursion. Let B(u, l) = Q * (nu_Q-mass of W carried by kernels with log phi(m) >= l).
Lemma 3(ii), applied to kernels of log-height >= l (parents then have log-height >= l - log q), gives exactly
    nu_Q^{>= l}(W) = sum_{q <= Q} (1/q)(M(Q)/M(q)) nu_{q-}^{>= l - log q}(W - lam_q).
ASSUME (MF) that the windows W - lam_q, q in (e^{u'}, e^{u'+du'}], sample the measure nu_{q-} in the region at
distance e^{-u'} to the left of y as a uniform sample would, and that this region has the same height
statistics as y's own window at scale e^{-u'}. Since sum over those q of (1/q) M(Q)/M(q) = du'/u, this gives
    B(u, l) = (1/u) * integral_0^u B(u', l - u') du'.                                             (MF)
"No heavy kernels" ((*) in crude form) is the boundary condition B(u', l') = D(u') := B(u', -inf) for l' <= u'.
Differentiating D(u) = B(u,u): D'(u) = -beta(u,u), where beta(u, l) dl is the density carried by kernels of
log-height in dl: the density only ever loses the kernels sitting at the height threshold. Self-similar
solutions B = u^{-kappa} T(l/u), T = 1 on (-inf, 1], satisfy b T'(b) = (1-kappa) T(b) - T(b-1) for b > 1.
- kappa = 1: T = Dickman's rho. So mean-field typical points have density c/log(1/h) and Dickman height
  profile. This matches (i) the measured median density 1.6/k = 1.1/ln(1/h) at Lebesgue-random points
  (CONTEXT fact 7), and (ii) the theory of integers with dense prime factors / phi-practical numbers
  (count ~ c x/log x): a configuration whose own chain p_1 < p_2 < ... never has p_{i+1} > phi(p_1...p_i)
  is exactly a configuration that is never a (*)-violator for its own point, and the nu-probability of
  that up to Q is of order 1/log Q.
- kappa = 0 (constant density): the profile density tau = -T' must satisfy b tau(b) = integral_{b-1}^b tau,
  which with tau = 0 on [0,1) forces tau = 0 identically (Gronwall on [1,2), then inductively). The only
  stationary solution of b tau(b) = integral_{b-1}^{b} tau is tau = e^{-gamma} rho on [0, infinity), i.e. the
  unconditioned profile, in which 56% (= e^{-gamma} * integral_0^1 rho) of the mass sits on kernels of height
  below Q: heavy kernels with shares of order one, forbidden by Corollary 1.
So: IN THE MEAN-FIELD MODEL, F'(y) = D > 0 IS IMPOSSIBLE. This is the strongest form of Erdős's expectation
I could produce. It is a real effect, not an artefact: relative to (MF) a differentiability point needs
an extra kappa/u of mass per e-fold of scale, at every scale, forever.

Why this does not prove anything.
1. (MF) is rigorous only for q >= Q^{12/17+eps} (Proposition 3); there it holds with total height statistics,
   and it accounts for 29% of the window's mass. For q < Q^{1/2} the windows W - lam_q are a sparse subset
   (a fraction q^2/(Q log q)) of the region they sample, and whether they catch more or less than their
   share of the atoms of nu_q is precisely a statement about kernels at the scale of their spacing.
   Proposition 3 shows that at a differentiability point they must catch MORE than a uniform sample would:
   the Q^theta-smooth kernels in (y, y+1/Q] all have height >= Q/(C log Q), yet they must carry the same
   nu_{Q^theta}-density D as the whole 1/Q^theta-neighbourhood, whose mass also sits on lower kernels.
2. The deficit is a statement about averages over sub-windows; y's window is one special sub-window.
   The dyadic density d_k(y) = 2^k nu(I_k(y)) is an exact martingale under Lebesgue measure: the two
   halves of a cell have densities d(1+xi), d(1-xi). The mean-field loss is the mean of -xi d over the
   halves that do NOT contain a kernel about to become heavy; it is balanced exactly by the halves that do.
3. Cost versus entropy [HEURISTIC, Poisson model for kernel positions]. The loss per binary level is the mean
   share of one dyadic height class, about 0.39/u. It can be offset by kernels just above the allowed
   threshold: kernels of share about eps occur naturally in a fraction about 1/(eps u) of the cells of a
   level; a path that meets them at about twice the natural rate (and leaves each before its share exceeds
   eps) is stationary. The large-deviation cost of doubling the rate of events of probability p is about
   0.39 p = O(1/(eps u)) nats per level, against ln 2 nats of entropy per level. So the surviving set should
   be non-empty, of full dimension, with the number of surviving cells at level k about 2^k k^{-c/eps}.
   (I first believed the cost was constant per level, or even u^{-cC} per level if the compensation had to
   come from kernels at the (*)-threshold of level C; both were bookkeeping errors: the compensation needed
   per level is only of relative size 1/u, which one kernel of class about 1, or a rare kernel of share eps,
   provides.)
4. Flatness (needed for a derivative, not only for nested-interval densities) asks that all cells of size
   2^{-k-L} within 2^{L-k} of y have density D(1+o(1)), L -> infinity slowly. In the Poisson model the relative
   fluctuation between neighbouring cells at depth L is about 2^{L/2}/u, so L <= log2(u) - omega(1) works.

What an impossibility proof along (a) would need is the Rigidity Lemma of Section 5. Corollary 2 shows
the two requirements ("many kernels in every window" and "none within its heaviness radius of y") are
individually satisfiable; a contradiction would need a Dirichlet-type principle producing, from the many
kernels in (y, y+h], one kernel a factor log closer to y than the mean spacing. The only algebraic structure
available is the partial translation structure (if m1 = a c, m2 = b c lie in the window and b | m3,
gcd(a, m3) = 1, then m3 a/b is a kernel at s_m3 + s_m1 - s_m2), which produces kernels of the same height
at ordinary distance, not closer ones. Along the greedy chain m_{i+1} = m_i q_i (q_i the least prime with
lam_{q_i} <= y - s_{m_i}) one has pi_{m_{i+1}} ~ 2 (q_i - q_i*) pi_{m_i}, q_i* the real solution of
lam_{q*} = y - s_{m_i}; so the greedy kernels have pi growing like a product of prime-gap fractions, and
are harmless for generic y. I found no canonical family of approximants that is forced to violate (*).

### 3.2 (b) One-sided asymmetry

Every atom of every nu_Q has its tail on the right only, and this is the whole asymmetry: nu = nu_Q * law(T_Q),
T_Q >= 0, P(T_Q > eta/Q) -> 0, P(T_Q > u) <= e^{2-uQ/2}. Theorem 1 shows that after truncation the problem is
symmetric: F'(y) = D iff the weighted counts of Q-smooth kernels in (y, y+R/Q] and in (y-R/Q, y] have the
same asymptotics. The right-sidedness of the tail enters the proof only through boundary layers of relative
size eta. Consequently "compare left and right difference quotients" yields exactly Corollary 1 and nothing
more: the left quotient at scale h sees a kernel k at distance t < h to the left of y through the same spike
interval [s_k, s_k + eta t] as the right quotient sees a kernel to the right. Rigorous one-sided facts:
at y = s_m the right derivative is +infinity (Lemma 2); F'(y) = 0 for Lebesgue-a.e. y (Erdős); the upper
derivative is +infinity for nu-a.e. y (own-chain kernels with p_{i+1} > phi(m_i)^{1+eps} infinitely often).

### 3.3 (c) Self-similarity, and a barrier [PROVED]

For each prime q, F(x) = (1-1/q) F_q(x) + (1/q) F_q(x - lam_q), F_q the distribution function of
Y - eps_q lam_q, and conversely F_q(x) = (q/(q-1)) sum_{j>=0} (-1/(q-1))^j F(x - j lam_q). Differentiability
of F at y gives upper bounds D q/(q-1) and D q for the upper derivatives of F_q at y and y - lam_q, and
nothing else: F_q at y involves F at all y - j lam_q. In kernel terms the identity is the splitting of the
sum in Theorem 1 into kernels prime to q and kernels divisible by q; it relates y to y - lam_q but gives no
closed condition at y. I could not extract a constraint, and the following shows why none can exist at
this level of generality.

Model M1 (Poissonised, continuous jump sizes). Let Y~ be the sum of the points of a Poisson process on
(0, 1/2] with intensity Lambda(dx) = dx/(x log(1/x)). (By the prime number theorem this is the intensity of
{lam_p}, each kept with probability 1/p; mass per dyadic scale [2^{-j-1}, 2^{-j}] about 1/j, infinite total
mass, P(Y~ <= r) of order 1/log(1/r): the same spike at 0.) Its law mu~ is infinitely divisible with
absolutely continuous Lévy measure of infinite mass, hence absolutely continuous (Tucker 1962; Sato, Lévy
Processes and Infinitely Divisible Distributions, Thm 27.7). Differentiating the Laplace transform
exp(-integral (1 - e^{-sx}) Lambda(dx)) gives y mu~(dy) = (mu~ * x Lambda(dx))(dy), i.e. the density g satisfies
    y g(y) = integral_0^{min(y,1/2)} g(y - x)/log(1/x) dx.
The right side is the convolution of the atomless probability measure mu~ with a bounded function that is
continuous except for one jump, hence continuous in y; it is positive because supp mu~ = [0, infinity).
So in M1 EVERY y > 0 is a point of positive finite derivative. M1 has the same convolution/self-similar
structure (remove any set of jump sizes), the same one-sided spikes and the same per-scale weights as nu.

Model M2 (lacunary, one jump size per scale). Y' = sum_j eps_j 2^{-j}, P(eps_j = 1) = p_j -> 0 (say 1/j).
For y with binary digits y_j and dyadic cylinders I_n containing y, d_{n+1}/d_n = 2 p_{n+1} or 2(1 - p_{n+1}),
which has no subsequence tending to 1; if F'(y) = D in (0, infinity) then d_n -> D and the ratio -> 1.
So in M2 NO point has a positive finite derivative (for dyadic y use the cylinders with left endpoint y).

Barrier. M1 and M2 share with nu: independence, self-similarity, right-sided spikes of logarithmic shape,
and total jump probability about 1/j at scale 2^{-j}. They have opposite answers. Hence no argument that
uses only these features can settle Erdős 50; the number and the arrangement of the jump sizes inside each
scale (2^j/j sizes with spacing about j 4^{-j} for the primes) must be used. In particular the CONTEXT
heuristic "relative change 1/k per scale" is a statement about that arrangement (it is false in M2, where
the change per scale is of order one even though the weights are 1/j).

### 3.4 (d) Known theorems on singular functions

Minkowski's ?(x): if ?'(x) exists (finite or infinite) it is 0 or infinity (Paradís-Viader-Bibiloni 2001;
Dushistova-Moshchevitin 2010). Riesz-Nagy/Salem functions and Bernoulli product measures: same conclusion.
All proofs are the M2 argument: there is a canonical nested sequence of intervals around every point along
which the ratio (mass of child)/(mass of parent) stays away from (length of child)/(length of parent)
infinitely often, by an exact algebraic identity (mediants; digit probabilities). To adapt it one needs:
"for every y there are infinitely many k with |xi_k(y)| >= c", xi_k the split statistic of the dyadic cell of
y. For nu there is no exact identity; the split statistic is governed by the kernels of class about 1 in
the cell, and for cells whose density has been stable the measured |xi_k| is about 1.8/k (Section 4).
The statement "infinitely many k with |xi_k| >= c at every y of positive finite density" is equivalent in
strength to the Rigidity Lemma. I also searched the literature (Erdős 1974 on sigma(n)/n remarks that it is
not known whether the derivative can take any value other than 0; Tenenbaum-Toulmonde 2006 and Toulmonde
2006 give the local behaviour at the points phi(m)/m; a 2026 arXiv paper on shifted primes proves
non-differentiability at the points phi(m)/m only). I found nothing on points that are not kernels.
