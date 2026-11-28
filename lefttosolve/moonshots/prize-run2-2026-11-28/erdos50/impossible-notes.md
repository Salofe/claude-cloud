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
- Theorem 2 (conditional, Section 5.1) [PROVED modulo the Missing Lemma and the outline fact (R4)]: three
  explicit statements about kernels of bounded "class" near y imply that F'(y) is not a positive real number.
  The proof is a telescoping mass balance in which the unknown o(1) errors of Theorem 1 cancel exactly.

What the adversarial analysis found (Section 3; HEURISTIC, with the exact gaps named):
- A structural mechanism in favour of Erdős's expected answer, which the CONTEXT heuristic misses. Measure
  every kernel in a window (y, y+h] by its "class" x = phi(m) h. When the window is halved every class halves:
  mass flows one way, from high classes to low ones, and is re-injected only at very high classes (new
  largest primes), in proportion to the total density. Balancing this flow shows (Section 3.1): a stationary
  density requires the kernels of class below 1 (height below 1/h) to carry a fixed positive share of the
  window (about 0.4; 0.56 for the unconditioned measure, where the identity can be checked exactly), i.e. as
  much as log(1/h)/log 2 full dyadic classes. But Corollary 1 leaves only about log2 log(1/h) dyadic classes
  below 1, populated by O(1) kernels each, whose shares must all tend to 0. So the low classes cannot hold
  the required share, the high-class mass leaks at relative rate about 1/log(1/h) per scale, and the density
  of the "flat part" decays like a power of 1/log(1/h). At Lebesgue-typical points this gives density
  c/log(1/h) with a Dickman height profile, which matches the numerics (1.6/k) and an exact Dickman identity.
- Hence my assessment, opposite to CONTEXT fact 6: Erdős's expected answer is more likely TRUE than not
  (my own confidence about 2 in 3; this is a judgment about a heuristic that I revised twice). The CONTEXT
  argument (changes of relative size 1/k, sum 1/k^2 < infinity, so steer) treats the density as a driftless
  controlled walk. The walk is not driftless once heavy kernels are forbidden, and the steering it relies on
  (follow the half containing more low-class kernels) is exactly what (*) forbids in the long run: a kernel
  that is followed doubles its share at each scale and has to be abandoned, giving back all it contributed.
- This is NOT a proof. It needs three statements about kernels at the scale of their mean spacing, with
  relative precision 1/log(1/h) (Missing Lemma, Section 5): high classes split evenly between the two halves
  of a window, the lowest ordinary class is not empty on average, and low classes are not overpopulated.
  None follows from Theorem 1 (which controls the total to relative precision o(1) only) and none is within
  reach of Brun-Titchmarsh or the prime number theorem in short intervals: the kernels involved have all
  their prime factors below h^{-1/2}.
- Barrier [PROVED, Section 3.3]: two models with the same convolution structure, the same one-sided spikes and
  the same 1/j mass per dyadic scale have opposite answers (Poissonised continuous model: every y > 0 has a
  positive finite derivative; lacunary model: none has). So no argument using only those features can decide
  the question; the arrangement of the jump sizes inside each scale must be used.

Honesty note. During the work I changed my mind twice (first "points exist, the drift is cheap to offset",
then the flow accounting). The version below is the one that survived my own checks, including an exact
check on the unconditioned measure; the earlier cost estimate is recorded in 3.1 as a refuted argument.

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
[NUMERIC] phi(m) log(4/delta) nu([s_m, s_m+delta]) >= 0.35 for m in {2,3,6,5,30,77,210,13} and delta in
{1e-2,...,3e-5} (values 0.35 to 0.75, one value 1.9 where the interval contains another heavy atom;
imp_sanity.py). Known in the literature in sharper form: Erdős 1974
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

### 3.1 (a) Positivity of the density versus (*): the one-way flow of mass through height classes

Fix y with (hypothetically) F'(y) = D > 0, windows W_k = (y, y + 2^{-k}], Q_k = 2^k, u_k = k log 2. N_k is the
total weight (sum of 1/phi) of the Q_k-smooth kernels in W_k; by Theorem 1, N_k = e^gamma D 2^{-k} u_k (1+o(1)).
The class of a kernel m in W_k is x = phi(m) 2^{-k}; its share of N_k is a/(x u_k), a = e^{-gamma}/D.

Four facts at such a point ((R1)-(R3) rigorous, (R4) in outline; y is not a kernel, by Lemma 2):
(R1) Shares tend to 0: every kernel in W_k has class >= C_k/u_k with C_k -> infinity (Corollary 1).
(R2) Monotone flow: a kernel of class x in W_k that lies in W_{k+1} has class x/2 there.
(R3) New kernels are high: a Q_{k+1}-smooth kernel in W_{k+1} with largest prime q > Q_k is m' q with m' within
     2^{1-k} of y, so by (R1) its class is at least C_k Q_k/(4 u_k). Hence for fixed A and large k
         Low_{k+1}(A) = Low_k^near(2A)   exactly,
     where Low_k(A) is the weight of the kernels of class < A in W_k and "near" restricts to W_{k+1}.
(R4) New kernels are fair: their weight in W_{k+1} is e^gamma D 2^{-k-1} log 2 (1+o(1)). [OUTLINE: Lemma 3(ii)
     for the single range (2^k, 2^{k+1}]; the windows W_{k+1} - lam_q sweep (y - 2^{-k}, y) with multiplicity about
     2^k/u_k, ordinary PNT suffices, and Theorem 1(a) gives the density D of nu_q there. It does NOT follow
     from Theorem 1 at two consecutive scales, whose errors are o(1) relative to N_k, not to N_k/u_k.]

The flow identity [HEURISTIC]. ASSUME (LLN): for classes >= 2A, A large, the kernels of W_k are spread over
W_k so evenly that the near half receives half of their weight, up to o(1/u_k) on average over k. Then, with
s_k(A) = Low_k(A)/N_k and w_k = s_k(2A) - s_k(A) (the share of the dyadic class [A, 2A)), (R3)-(R4) give
    s_{k+1}(A) = s_k(A) + w_k - (log 2/u_k) s_k(A) + (errors that sum to o(log k)).                 (3.1)
(Derivation in Section 5.) So the low classes gain the share of one dyadic class per scale and lose only
through the normalisation. A stationary state needs s(A) = (u/log 2) w: the classes below A must hold as
much as u/log 2 dyadic classes at the bottom of the ordinary range. In profile language, with tau(b) db the
share of kernels of height exponent b = log phi(m)/log Q_k: S := (share at b <= 1) = tau(1+).

Exact check on the unconditioned measure. For nu_Q as a whole the share of kernels with phi(m) <= Q^b tends
to e^{-gamma} * integral_0^b rho (Dickman; classical). So tau(1+) = e^{-gamma} rho(1) = 0.561 and
S = e^{-gamma} * integral_0^1 rho = 0.561: the identity S = tau(1+) holds exactly. (Globally the 56% sits on
heavy kernels with shares of order one or more.)

Mean-field propagation [HEURISTIC]. Lemma 3(ii) by largest prime q = Q^theta: a kernel of exponent b at scale Q
has a parent of exponent b/theta - 1 at scale Q^theta. If the sparse windows W - lam_q sample the parents'
region uniformly (rigorous only for theta > 12/17, Proposition 3), then for a density D(u) at scale e^{-u}
    D(u) tau_u(b) = integral_0^{min(1, b/2)} D(theta u) tau_{theta u}(b/theta - 1) d theta/theta.   (3.2)
A parent of exponent w feeds the scales theta in (1/(1+w), 1) only (below, its children would be heavy):
it retains the fraction w/(1+w) of its mass. Consequences of (3.2):
- Typical points (no low classes, S = 0): self-similar solution D = c/u, tail T(b) = integral_b^inf tau = rho(b)
  (b T' = (1-kappa) T - T(b-1) with kappa = 1). Consistency is the exact identity
  integral_0^inf rho(b) db/(1+b) = -integral_1^inf rho'(v) dv = 1. Prediction: Lebesgue-typical density c/log(1/h),
  observed 1.6/k = 1.1/log(1/h) (CONTEXT fact 7); the profile was checked directly (Section 4).
  The same count appears in the theory of integers with dense prime factors (phi-practical numbers,
  count ~ c x/log x): a configuration is never a (*)-violator for its own point iff its primes satisfy
  p_{i+1} <= phi(p_1...p_i) up to logarithms.
- Stationary density with S = 0: impossible; tau = 0 is the only solution.
- Stationary density with a low stock S placed at b = 1: tau(b) = S on [1,2], b tau'(b) = -tau(b-1) beyond
  (with a jump -S/2 at b = 2), and the normalisation gives S = 0.429 (imp_statprof.py). The solution is
  unique: no stationary state with a small low stock exists. Non-stationary decay u^{-kappa} has
  kappa = tau(1+) - S > 0.

Why the low classes cannot hold the stock [HEURISTIC]. By (R2) every kernel of class < A in W_k entered the
class [A, 2A) of some W_{k-j} and has stayed in the nested windows since; its share has doubled j times. If
the dyadic class [A, 2A) never holds more than n kernels (its mean-field number is 1.9 A tau(1+) D, and it is
a Poisson-type count: overpopulating it by a factor F costs about n F log F nats per scale against log 2
nats of entropy), then
    s_k(A) <= sum_j n * 2^j * (a/(1.5 A u)) <= 2 n * (largest share present) = O(n a/C_k) -> 0     by (R1).
This contradicts s_k(A) -> tau(1+) > 0. Equivalently: (3.1) drives the low stock up at rate w_k per scale,
(R1) caps it at o(1), so w_k = o(1/u) on average, i.e. the bottom of the ordinary range is empty, which by
(3.2) (tau(1+) is an average of tau against dw/(1+w), and exponents are bounded because kernels of height
at most Q^2 are numerous in every window of length 1/Q) is impossible.

What this means for the CONTEXT heuristic. The split statistic of a cell is indeed of size 1/k at cells with
stable density (confirmed numerically, Section 4), and one half does gain what the other loses. But the gain
of the denser half is carried by specific low-class kernels; following them doubles their share at every
scale until (*) forces the path to leave them, and then everything they contributed is returned. The part
of the density that survives is the high-class part, whose evolution is deterministic under (LLN): it loses
one dyadic class per scale and is refilled in proportion to the total. So "steering" cannot change the
drift; only a persistent stock of low-class kernels can, and (*) forbids it. A point with bounded positive
upper and lower densities would need kernels of share bounded below (about 1/(4D)) at a positive proportion
of scales, hence oscillation of the difference quotient by a fixed factor: the same conclusion as for
Minkowski's function and the Riesz-Nagy functions ("the derivative, where it exists, is 0 or infinite").

A refuted argument of mine, kept for the record. I first estimated that the drift (relative size about
0.4/u per scale) could be offset at large-deviation cost O(1/(eps u)) per scale by meeting kernels of share
eps at twice their natural rate. That counted the gain when such a kernel enters the window and forgot the
equal loss when it leaves; the stock, not the flux, is what stationarity needs.

Where rigour stops. (LLN), the non-emptiness of the bottom class and the bound n are statements about
kernels all of whose prime factors are below h^{-1/2}, located in a window of length h, with relative
accuracy 1/log(1/h). Theorem 1 gives the total with accuracy o(1). Sieve upper bounds (Selberg) would need
the distribution of the parents in the sparse windows W - lam_n for n in progressions, which is the same
problem. Second moments over cells reduce to near-coincidences s_a - s_b for coprime a, b, again sporadic.
I see no way to prove the Missing Lemma with present technology, and it is conceivable (though I do not
believe it) that special y violate it: the lemma is "true for random kernels", not a known theorem.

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
scale (2^j/j sizes with spacing about j 4^{-j} for the primes) must be used. The flow heuristic of 3.1 passes
this test: in M1 the mass that (3.2) sends to heights below the threshold is spread continuously over all
windows (every window W - x is hit, with infinitesimal weight), so nothing leaks; for nu that mass sits on
rare atoms that a window with no heavy kernel does not see, and the leak is exactly this discreteness. In particular the CONTEXT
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
strength to the Missing Lemma of Section 5. I also searched the literature (Erdős 1974 on sigma(n)/n remarks that it is
not known whether the derivative can take any value other than 0; Tenenbaum-Toulmonde 2006 and Toulmonde
2006 give the local behaviour at the points phi(m)/m; a 2026 arXiv paper on shifted primes proves
non-differentiability at the points phi(m)/m only). I found nothing on points that are not kernels.

## 4. Numerics [NUMERIC]

Scripts (this folder): imp_sanity.py, imp_tree_test.py, imp_tree_test2.py, imp_profile.py, imp_statprof.py,
imp_fine_grid.py (builds a CDF on a 1e-7 grid over [0,1.7], primes <= 2e6, 23 min on one core, 140 MB; the
array was kept in the scratchpad only, regenerate it to rerun the level-17 tests).

4.1 Lemma 2 and Theorem 1 at finite scale: see the [NUMERIC] lines in Section 2.

4.2 Split statistic xi = (m_left - m_right)/(m_left + m_right) of dyadic cells of length 2^-k in [0.4,1.65] whose
density is in [0.25, 1] and has been stable (within a factor e^0.25) over the three previous levels (fine grid):

     k   stable cells   share of band cells   median k|xi|   90% k|xi|   P(|xi|>0.5)   k * mean xi^2
    10        56              0.17                1.69          4.9         0.089          0.78
    12       343              0.29                1.83          5.3         0.055          0.78
    14      1425              0.34                1.61          5.6         0.032          0.67
    16      5603              0.38                1.72          5.9         0.025          0.68

So at cells of stable density |xi| is of size about 1.7/k and order-one splits become rarer: the "relative
change 1/k" of CONTEXT fact 6 is confirmed where it is claimed. This does not discriminate between the two
heuristics: both predict it; they differ on whether the high-class part of the density leaks (a drift of
relative size 1/k per level, invisible at k <= 16 against a band of width 4 and a k*mean(xi^2) of 0.7).
Without the stability condition, 20% of the cells in the band have |xi| > 0.5 at every k from 8 to 12
(spike-dominated cells). Fixed-band survival counts (imp_tree_test.py) die out for narrow bands and grow
for wide ones at k <= 13; not informative.

4.3 Height profile (imp_profile.py; all squarefree Q-smooth m with phi(m) <= Q^b enumerated, 6000 random
windows (y, y+1/Q], y in [0.5,1.5]). Median share of the window's nu_Q-mass on kernels with phi(m) <= Q^b, for
windows with no kernel of height <= Q/log Q, against the mean-field prediction 1 - rho(b):

      b      Q = 1024   Q = 4096   1 - rho(b)
     1.25     0.254      0.238       0.223
     1.50     0.591      0.541       0.405
     1.75     0.707      0.680       0.560
     2.00     0.803        -         0.693

The profile is concentrated near the bottom as predicted and moves towards the Dickman values as Q grows;
the offsets are of relative size 1/log Q, as are all finite-size effects here (the unconditioned share at
b = 1 is 0.71 and 0.76 in the same samples against the limit 0.561, because a few heavy atoms dominate).
Window density quantiles 10/50/90% at Q = 4096: 0.03 / 0.125 / 0.79, i.e. median 1.04/log Q.

4.4 Constants (imp_statprof.py): integral_0^inf rho(b)/(1+b) db = 1.0001 (exact value 1); stationary profile
with low stock: S = tau(1+) = 0.429, integral tau/(1+w) = S/2 to 3 digits.

What numerics cannot do: the leak is a 1/k effect per level on top of fluctuations of the same size, and the
decisive regime is log log(1/h) >> 1. Nothing at k <= 17 can confirm or refute either heuristic.

## 5. Exact statements of what is missing

### 5.1 Missing Lemma for Erdős's expected answer (no such point), and the conditional theorem

Notation as in 3.1: K_k = {m squarefree: P+(m) <= 2^k, y < s_m <= y + 2^{-k}}, N_k = sum over K_k of 1/phi(m),
u_k = k log 2, Low_k(A) = sum over m in K_k with phi(m) < A 2^k, High_k(A) = N_k - Low_k(A), the superscript
"near" restricts to s_m <= y + 2^{-k-1}, s_k(A) = Low_k(A)/N_k, w_k = s_k(2A) - s_k(A),
delta_k = 2 High_k^near(2A)/High_k(2A) - 1.

MISSING LEMMA. There are A >= 1 and c_0 > 0 such that at every y with F'(y) in (0, infinity):
 (a) high classes split evenly on average: limsup_K (1/K) sum_{k<=K} u_k max(delta_k, 0) <= c_0/2;
 (b) the bottom ordinary class is not empty on average: liminf_K (1/K) sum_{k<=K} u_k w_k >= c_0;
 (c) the low classes carry a vanishing share along some sequence: liminf_k s_k(A) = 0
     (implied by Corollary 1 if the number of m in K_k with phi(m) < A 2^k stays bounded).
(In the Poisson model: u_k w_k is about tau(1+) log 2, between 0.3 and 0.7; u_k delta_k has mean zero and
size about 1/sqrt(A D) even under optimal steering at entropy cost log 2 per level; the count in (c) is O(A D).)

THEOREM 2 (conditional) [PROVED given the Missing Lemma, Theorem 1, Corollary 1 and (R4)]. If (a), (b), (c)
hold at y, then F'(y) is not a positive real number.
Proof. Suppose F'(y) = D > 0. Write N_k = e^gamma D 2^{-k} u_k (1 + zeta_k), zeta_k -> 0 (Theorem 1), and
New_k := N_{k+1} - N_k^near = e^gamma D 2^{-k-1} log 2 (1 + nu_k), nu_k -> 0 ((R4): Lemma 3(ii) for the single
range (2^k, 2^{k+1}], evaluated as in Proposition 3). By (R3), for large k,
    Low_{k+1}(A) = Low_k^near(2A) = N_k^near - High_k^near(2A) >= N_k^near - (1/2)(1 + delta_k^+)(N_k - Low_k(2A)).
Put Lam_k(A) = Low_k(A) 2^k e^{-gamma}/D (so Lam_k = s_k u_k (1+zeta_k)). Since
N_k^near - N_k/2 = e^gamma D 2^{-k-1} (u_{k+1} zeta_{k+1} - u_k zeta_k - nu_k log 2), multiplying by 2^{k+1} e^{-gamma}/D gives
    Lam_{k+1}(A) >= Lam_k(A) + u_k w_k (1+zeta_k) + (u_{k+1} zeta_{k+1} - u_k zeta_k) - nu_k log 2 - delta_k^+ u_k (1+zeta_k).
Sum over k_0 <= k <= K (the zeta-terms telescope):
    Lam_{K+1}(A) + O(1) >= (1+o(1)) sum u_k w_k + u_{K+1} zeta_{K+1} - log 2 * sum nu_k - (1+o(1)) sum u_k delta_k^+.
By (b) and (a) the right side is >= (c_0/2 - o(1)) K. But Lam_{K+1}(A) = s_{K+1}(A) u_{K+1} (1+o(1)), which is
o(K) along the sequence of (c). Contradiction. ∎
The telescoping is the point: Theorem 1 controls N_k only to relative accuracy o(1), far coarser than the
1/u_k effects being summed, but the unknown errors zeta_k enter as an exact difference.
Status of the hypotheses: (a), (b), (c) are unproved and I have no approach. (a) is an upper bound for the
weight of kernels of class >= 2A in a half window; (b) is a lower bound for the number of kernels at the
natural distance (class about A) from y; (c) is an upper bound for the number of kernels of class < A.
All three concern kernels with every prime factor below 2^{k/2} in a window of length 2^{-k}.

### 5.2 Missing lemma for the opposite answer (existence)

FLAT-NEST STATEMENT. There are D > 0, sequences L_k -> infinity, eps_k -> 0 and non-empty finite families G_k of
dyadic intervals of length 2^{-k} (k >= k_0) such that every I in G_{k+1} lies in some I' in G_k, every I' in G_k
contains some I in G_{k+1}, and for every I in G_k and every dyadic J of length 2^{-k-L_k} within distance
2^{L_k-k} of I: | nu(J)/|J| - D | <= eps_k.
If this holds, compactness gives y in the intersection, and every (y, y+h], (y-h, y] is, up to two cells, a union
of such J at the level k with 2^{-k-1} < h <= 2^{-k}; so F'(y) = D [PROVED implication]. By Theorem 1 the
condition can be put on the weighted counts of 2^{k+L_k}-smooth kernels instead. Section 3.1 predicts that this
statement is false; the CONTEXT heuristic predicts that it is true. A proof of either needs the same input.

### 5.3 A decidable-looking sub-question
Does there exist y with 0 < liminf nu((y-h,y+h))/h <= limsup nu((y-h,y+h))/h < infinity? Section 3.1 predicts yes
only with oscillation by a fixed factor (kernels of share >= about 1/(4D) at a positive proportion of scales),
and that the ratio limsup/liminf is bounded below by a constant > 1 at every such point.

## 6. If someone resumes

- Do not redo: mechanisms (b), (c), (d) as stated in the task (Sections 3.2-3.4) lead only to Corollary 1;
  the barrier models show why. The rigorous core worth reusing is Theorem 1 (it removes the tail), Lemma 3(ii)
  and the telescoping proof of Theorem 2.
- Most promising rigorous target: hypothesis (c) or a weak form of (b). Both are counting problems for
  squarefree m with phi(m) of size A/h and s_m in a window of length h, i.e. near-solutions of
  sum of lam_p over a set of primes all below h^{-1/2} = y. A first-moment version over all windows is easy;
  the difficulty is "for every y". An "almost every window" version (second moment) reduces to counting
  coprime pairs (a, b) with |s_a - s_b| < h and phi(a) phi(b) about h^{-2}, which may be accessible when the
  largest prime of ab exceeds h^{-12/17} and needs new ideas otherwise.
- A cheaper intermediate theorem that looks provable: Proposition 3 with all epsilons, and its corollary that
  at a differentiability point the largest prime factor of the kernels in the window is log-uniform on
  [Q^{12/17}, Q]. Under a hypothesis on primes in intervals of length x^eps the range extends to (Q^{1/2}, Q],
  and then (3.2) is exact for theta > 1/2; the whole problem is the range theta < 1/2.
- Test the heuristics in a model where they can be decided: replace {lam_p} by a Poisson sample of the
  intensity dx/(x^2 log(1/x)) on (0, 1/2] (jump x kept with probability x). Annealed this is model M1
  (derivative positive everywhere); quenched it has the same atoms-and-spikes structure as nu. Section 3.1
  predicts that quenched, almost surely, no point has a positive finite derivative. A proof there (second
  moments are computable because the jump sizes are independent) would settle which heuristic is right.
- Numerics need log log(1/h) >> 1 and are hopeless on grids; the profile test (4.3) is the useful one and
  could be pushed to Q = 2^16 with a C enumeration to see the offsets from 1 - rho(b) shrink like 1/log Q.

References: P. Erdős, On the distribution of numbers of the form sigma(n)/n and on some related questions,
Pacific J. Math. 52 (1974); G. Tenenbaum, V. Toulmonde, Sur le comportement local de la répartition de
l'indicatrice d'Euler, Funct. Approx. 35 (2006); V. Toulmonde, Module de continuité de la fonction de
répartition de phi(n)/n, Acta Arith. 121 (2006); J. B. Rosser, L. Schoenfeld, Illinois J. Math. 6 (1962);
M. N. Huxley, On the difference between consecutive primes, Invent. Math. 15 (1972); H. G. Tucker (1962)
and K. Sato, Lévy processes and infinitely divisible distributions, Thm 27.7; J. Paradís, P. Viader,
L. Bibiloni, The derivative of Minkowski's ?(x) function, J. Math. Anal. Appl. 253 (2001); A. Dushistova,
N. Moshchevitin, On the derivative of the Minkowski question mark function (2010); G. Tenenbaum,
Introduction to analytic and probabilistic number theory (Dickman and Buchstab functions); A. Weingartner
and C. Pomerance, L. Thompson, A. Weingartner on integers with dense divisors and phi-practical numbers.
