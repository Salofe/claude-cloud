# Erdős 50 — deterministic-construction attack: notes and final write-up (28 Nov 2026)

**Status: NO complete proof of either answer.** What this file contains:

1. Fully proved elementary results (Section 2): exact decompositions, the spike lemma, the quantitative necessary
   condition (*), two structural consequences of (*) ("forbidden parents", "dense prime structure"), the
   nested-interval characterization of a positive finite derivative, and a conditional theorem:
   **statement (M) below implies that NO point has a positive finite derivative** (Erdős's conjecture).
2. A correction to the heuristic of CONTEXT.md (Section 3). The bookkeeping behind "fact 6" (density at scale h =
   log-average of the densities at coarser scales, so steering by O(1) kernels per scale suffices) is wrong at
   points satisfying the necessary condition (*): there only the *allowed* parent-child events contribute, the
   bulk density decays like C/ln(1/h), and keeping the density at D > 0 would need, at every scale, an
   unboundedly large cluster of low kernels at the edge of what (*) permits. In any Poisson-type model that has
   probability about prod_j (c/(jD))^{D Lambda} per chain of scales, far below the e^{-k} needed. **My conclusion
   is that the truth is most likely the opposite of CONTEXT's conjecture: there is no point with positive finite
   derivative**, and the nested-interval construction asked for in my brief cannot be carried out.
3. Numerical tests of every bookkeeping claim (Section 4): T1 (exact decomposition), T2 (density on clean sets is
   about 0.8/ln(1/h)), T3 (actual window mass = allowed-parent prediction, 2 to 2.6 times smaller than the fact-6
   prediction), T4 (finite-scale test of (M): the sets of counterexamples die out on the grid).
4. The exact missing statement for each direction and what arithmetic it needs (Sections 5, 6).

Nothing here is formalized. Section 2 is meant to be referee-checkable; Sections 3 to 5 are heuristic or numerical
and are labelled as such.

---------------------------------------------------------------------------------------------------------------

## 1. Setup and notation

p, q always denote primes. eps_p are independent, P(eps_p = 1) = 1/p. lam_p = -ln(1 - 1/p) = ln(p/(p-1)), so
1/p < lam_p <= 1/(p-1). Y = sum_p eps_p lam_p (converges a.s. since sum lam_p/p < infinity), nu = law of Y,
F(y) = nu([0,y]). By Schoenberg's theorem the density f(c) of {n : phi(n) < c n} exists and equals
P(e^{-Y} < c) = 1 - F(-ln c) for 0 < c <= 1 (nu has no atoms, see 2.4), so for 0 < x < 1

    f'(x) exists in (0, infinity)  <=>  F'(y) exists in (0, infinity) at y = -ln x.

(At x = 1, i.e. y = 0, the quotient tends to +infinity by Lemma 2.4 with m = 1; at x = 0 the derivative is 0.)

A *kernel* is a squarefree integer c >= 1; s_c = sum_{p | c} lam_p = ln(c/phi(c)); P+(c) its largest prime factor
(P+(1) = 1). c -> s_c is injective on kernels (the largest prime of c c' survives in a reduced fraction).
M(x) = prod_{p <= x} (1 - 1/p). Mertens: there are absolute constants 0 < a1 < a2 with
a1/ln x <= M(x) <= a2/ln x for x >= 2, and M(x) ln x -> e^{-gamma}.
T_Q = sum_{p > Q} eps_p lam_p, tau_Q = law of T_Q, G_Q(r) = P(T_Q <= r).
For a point y and a kernel c: u_c = |s_c - y|, and theta_c = phi(c) u_c (the "relative height" of c seen from y).

---------------------------------------------------------------------------------------------------------------

## 2. Proved results

### 2.1 Product decomposition (exact)
For Q >= 2, Y = Y_Q + T_Q with Y_Q = sum_{p <= Q} eps_p lam_p independent of T_Q. Y_Q takes the value s_m, for m
a kernel with P+(m) <= Q, with probability prod_{p | m} (1/p) prod_{p <= Q, p not| m} (1 - 1/p) = M(Q)/phi(m).
Hence for every Borel set B

    nu(B) = sum_{m : P+(m) <= Q} (M(Q)/phi(m)) tau_Q(B - s_m).                                         (2.1)

### 2.2 Crossing formula (exact)
For y >= 0 and h > 0,

    nu((y, y+h]) = sum over pairs (m, q), m a kernel, q a prime > P+(m), with s_m <= y < s_{mq} <= y+h, of
                   (M(q)/phi(mq)) * G_q(y + h - s_{mq}).                                                 (2.2)

Proof. Almost surely infinitely many eps_p equal 1 (Borel-Cantelli, sum 1/p diverges). List them increasingly,
p_1 < p_2 < ..., with partial sums S_j = lam_{p_1} + ... + lam_{p_j} increasing to Y. On {Y > y} let j be the first
index with S_j > y and put q = p_j, m = p_1...p_{j-1}; then s_m <= y < s_{mq}. The event
E_{m,q} = {eps_p = 1 for p | mq, eps_p = 0 for the other p <= q} has probability M(q)/phi(mq), the events E_{m,q}
with s_m <= y < s_{mq} are pairwise disjoint and cover {Y > y}, and on E_{m,q} we have Y = s_{mq} + T_q with T_q
independent of E_{m,q}. So P(E_{m,q}, Y <= y+h) = (M(q)/phi(mq)) G_q(y + h - s_{mq}), which is 0 unless
s_{mq} <= y + h. QED

### 2.3 Tail bounds
(a) E T_X = sum_{p > X} lam_p/p <= sum_{n > X} 1/(n(n-1)) <= 1/floor(X), so P(T_X > r) <= 1/(r floor(X)).
(b) For Q <= X: G_Q(r) >= (M(X)/M(Q)) (1 - 1/(r floor(X))).
(c) G_Q(r) <= prod_{Q < p, lam_p > r} (1 - 1/p) (any present prime with lam_p > r forces T_Q > r).
(d) T_X > 0 almost surely.
Consequently, for 2 <= Q and 0 < r <= 1/(2Q): c1 ln Q/ln(1/r) <= G_Q(r) <= c2 ln Q/ln(1/r) with absolute c1, c2 > 0
(take X = 2/r + 1 in (b); in (c) the primes with lam_p > r include all Q < p <= 1/r, because lam_p > 1/p).
Only (a)-(d) are used in the proofs below.

### 2.4 Spike lemma
There is an absolute c0 > 0 such that for every kernel m and every 0 < delta <= min(1/2, 1/P+(m)):

    nu((s_m, s_m + delta]) >= c0 / (phi(m) ln(1/delta)).

Proof. Let X = 2/delta + 1 >= P+(m). The event E = {eps_p = 1 for p | m, eps_p = 0 for the other p <= X} has
probability M(X)/phi(m) >= a1/(phi(m) ln X). On E, Y = s_m + T_X, T_X is independent of E, T_X > 0 a.s. and
P(T_X <= delta) >= 1 - 1/(delta floor(X)) >= 1/2. So nu((s_m, s_m+delta]) >= a1/(2 phi(m) ln(2/delta + 1)). QED

(Erdős 1974 / Toulmonde: sup_I nu(I) << 1/ln(1/|I|), so the spike is of the largest possible order. In
particular nu has no atoms.)

### 2.5 The necessary condition (*), quantitative form
Proposition. Let y > 0.
(a) Suppose nu(I) <= C |I| for every interval I containing y with |I| <= eta. Then every kernel c with
    0 < u_c <= eta/2 satisfies phi(c) u_c ln(2/u_c) >= min(1, c0/(2C)).
(b) If F'(y) exists and is finite, then phi(c) u_c ln(2/u_c) -> infinity as u_c -> 0 (c ranging over kernels
    with s_c != y); and y is not itself a kernel value s_c.

Proof. (a) Put u = u_c, delta = min(u, 1/P+(c), 1/2). If s_c >= y let I = [y, s_c + delta]; if s_c < y let
I = [s_c, y]. In both cases y is in I, |I| <= 2u <= eta and I contains (s_c, s_c + delta]. By 2.4,
c0/(phi(c) ln(1/delta)) <= nu(I) <= 2 C u. If phi(c) u >= 1 the claim holds trivially (ln(2/u) >= 1). Otherwise
phi(c) < 1/u, so P+(c) <= phi(c) + 1 <= 2/u and ln(1/delta) <= ln(2/u), giving phi(c) u ln(2/u) >= c0/(2C).
(b) Fix eps in (0,1), let delta = min(eps u, 1/P+(c), 1/2), I = (s_c, s_c + delta]. Both endpoints are within 2u of y,
so nu(I) = F(s_c + delta) - F(s_c) = D delta + o(u) <= (D eps + o(1)) u, where D = F'(y). With 2.4 as in (a):
either phi(c) u >= 1, and then phi(c) u ln(2/u) >= ln(2/u) -> infinity, or phi(c) u ln(2/(eps u)) >= c0/(D eps + o(1)).
Letting u -> 0 and then eps -> 0 gives the claim. If y = s_c, then (F(y+h) - F(y))/h >= c0/(phi(c) h ln(1/h)) ->
infinity. QED

We write (*)_{Lambda, eta} for: phi(c) u_c ln(2/u_c) >= Lambda for all kernels c with 0 < u_c <= eta.
So: finite upper derivate implies (*)_{Lambda,eta} for some Lambda > 0; a finite derivative implies it for every
Lambda (with eta = eta(Lambda)).

### 2.6 Forbidden parents
Proposition. Assume (*)_{Lambda, eta} at y, and let 0 < h <= eta. In the crossing formula (2.2) for (y, y+h], a pair
(m, q) with t := y - s_m >= 2h can occur only if

    phi(m) >= Lambda t / (2 h ln(2/h)).

Proof. Let c = mq, u = s_c - y in (0, h]. By (*), phi(m)(q-1) >= Lambda/(u ln(2/u)) >= Lambda/(h ln(2/h)) (the
function u ln(2/u) is increasing on (0, 2/e)). Since lam_q = t + u >= t we have q - 1 <= 1/lam_q <= 1/t. QED

Meaning: a parent m at distance t from y with phi(m) below t/h times Lambda/(2 ln(2/h)) contributes *nothing* to
nu((y, y+h]), although on average over positions it would contribute its share
e^{-gamma} h / (phi(m) t ln(1/t) ln(1/h)). This is the term that the fact-6 heuristic overlooks (Section 3).

### 2.7 Kernels near a (*)-point have a dense prime structure
Proposition. Assume (*)_{Lambda, eta} at y with eta <= 1/4, and 0 < h <= eta/4. Let c be a kernel with
y < s_c <= y + h, prime factors q_1 < ... < q_r, m_i = q_1...q_i, t_i = s_c - s_{m_i} = sum_{j > i} lam_{q_j}.
For every i < r with 2h <= t_i <= eta:

    phi(m_i) >= Lambda / (t_i ln(4/t_i)),   hence   q_{i+1} - 1 <= (r - i) phi(q_1...q_i) ln(4 q_{i+1}) / Lambda.

Proof. y - s_{m_i} = t_i - (s_c - y) lies in [t_i - h, t_i) inside [t_i/2, t_i], so (*) applies to m_i with
u in [t_i/2, t_i]: phi(m_i) >= Lambda/(u ln(2/u)) >= Lambda/(t_i ln(2/t_i)). Finally
1/q_{i+1} < lam_{q_{i+1}} <= t_i <= (r-i) lam_{q_{i+1}} <= (r-i)/(q_{i+1} - 1). QED

So every kernel in a small window to the right of a (*)-point is "phi-practical up to logarithms": each prime
factor (above a fixed bound and below about 1/h) is at most the phi of the product of the smaller ones times
omega(c) ln(4q)/Lambda. Integers with p_{i+1} <= theta(p_1...p_i) for all i have counting function of order
x/ln x when theta(n) is about n (Tenenbaum, Saias, Weingartner; phi-practical numbers: Pomerance, Thompson,
Weingartner). This is the arithmetic reason for the 1/ln(1/h) density seen in T2.

### 2.8 Nested-interval characterization (the "construction lemma")
Theorem. Let y > 0, D in (0, infinity). The following are equivalent.
(i) F'(y) = D.
(ii) There are closed intervals J_0 > J_1 > ... with intersection {y}, lengths l_n -> 0, and numbers
     delta_n -> 0, d_n -> D, such that for every n and every interval I inside T_n (the interval concentric with
     J_n of length 3 l_n) which has an endpoint in J_{n+1} and satisfies l_{n+1} <= |I| <= l_n:
     |nu(I) - d_n |I|| <= delta_n d_n |I|.                                     ("T_n is flat as seen from J_{n+1}")

Proof. (ii) => (i): for l_{n+1} <= h < l_n the intervals [y, y+h] and [y-h, y] lie in T_n, have the endpoint y in
J_{n+1}, so (F(y +- h) - F(y))/(+-h) is within delta_n d_n of d_n. (i) => (ii): let
omega(r) = sup_{|x-y| <= 2r} |F(x) - F(y) - D(x-y)|/r -> 0. Choose l_n decreasing to 0 with
l_{n+1} >= sqrt(omega(l_n)) l_n, J_n = [y - l_n/2, y + l_n/2], d_n = D. For I = (x, x'] as in (ii),
|nu(I) - D|I|| <= 2 omega(l_n) * 2 l_n <= 4 sqrt(omega(l_n)) |I|. QED

Steering lemma. Suppose in (ii) only flatness is known, with d_n = d(T_n) = nu(T_n)/|T_n| and l_{n+1} <= l_n/2,
and that the chain was built so that d(T_{n+1}) <= d(T_n)(1 + e_n) whenever d(T_n) >= D and d(T_{n+1}) >= d(T_n)(1 - e_n) whenever
d(T_n) < D, with sum e_n < infinity. Then d(T_n) converges to a positive limit (hence F'(y) exists, positive).
Proof. Flatness applied to the two pieces of T_{n+1} left and right of the left endpoint of J_{n+1} gives
|d(T_{n+1})/d(T_n) - 1| <= delta_n. Let u_n = ln(d(T_n)/D). If u_n changes sign only finitely often, u_n plus or
minus the tail of sum e_n is eventually monotone and bounded, so it converges. Otherwise at each sign change
|u_{n+1}| <= 2 delta_n and between sign changes |u| grows by at most the tail of sum e_n, so u_n -> 0. QED

Variance implies flatness (Cauchy-Schwarz). If J is cut into L equal cells c_1..c_L and
(1/L) sum_i (L nu(c_i)/nu(J) - 1)^2 <= eps, then every interval I inside J satisfies
|nu(I)/(d(J)|I|) - 1| <= sqrt(eps |J|/|I|) (1 + 2|J|/(L|I|))^{1/2} + 2|J|/(L|I|).
(With x_i = L nu(c_i)/nu(J) - 1 and S the set of cells meeting I, resp. contained in I:
|sum_{i in S} x_i| <= sqrt(|S| L eps) and | |S| - L|I|/|J| | <= 2.) So a mean-square statement about cells gives
sup-norm flatness for all windows of relative length >> eps.

Remark (why this framework does not lead to a proof). The theorem is an equivalence, so all the content is in
producing the chain. Section 3 explains why I now believe no such chain exists: inside a flat interval, the
sub-intervals that are flat again (no low kernel) all have density *lower* by a relative amount of order
ln(l_n/l_{n+1})/ln(1/l_n), and the sub-intervals on the other side of the average are exactly those that contain a
low kernel, which are not flat. "Good subintervals with density on a prescribed side" exist only on the low side.

### 2.9 Conditional theorem: (M) implies Erdős's conjecture
Statement (M). For every y > 0 and every D > 0 there are K < infinity and a sequence h_n -> 0 such that for each n
either nu((y, y + h_n]) < D h_n, or there is a kernel c with |s_c - y| <= h_n and phi(c) h_n ln(2/h_n) <= K.

(In words: a window cannot keep density >= D at all small scales unless, at arbitrarily small scales, it
contains a kernel of height at most K/(h ln(1/h)) — a kernel whose own spike is a positive fraction of D h.)

Theorem. If (M) holds, then there is no y with F'(y) in (0, infinity); equivalently f has no point with positive
finite derivative (Erdős Problem 50 has the answer Erdős expected).

Proof. Suppose F'(y) = D0 in (0, infinity); y > 0 by Section 1. Apply (M) with D = D0/2. For large n,
nu((y, y+h_n]) > D h_n, so there is a kernel c_n with u_n = |s_{c_n} - y| <= h_n and
phi(c_n) h_n ln(2/h_n) <= K. By 2.5(b), u_n > 0 and phi(c_n) u_n ln(2/u_n) -> infinity. But u ln(2/u) is increasing
for small u, so phi(c_n) u_n ln(2/u_n) <= phi(c_n) h_n ln(2/h_n) <= K. Contradiction. QED

(M) is the exact missing lemma for the direction "no such point". It is unproved; Sections 3 to 5 give the
heuristic and numerical case for it and say what arithmetic it needs.

---------------------------------------------------------------------------------------------------------------

## 3. Heuristic analysis: why the density at a (*)-point decays (NOT proved)

Everything in this section is heuristic unless it says "exact". k always denotes ln(1/h).

### 3.1 Window mass as a kernel sum
From (2.1) with Q = 1/h and 2.3: tau_Q puts mass 1 - O(1/k) on (0, eps h] for fixed eps, so

    nu((y, y+h]) ~ (e^{-gamma}/k) * sum_{c in (y, y+h], P+(c) <= 1/h} 1/phi(c)      (plus edge terms of relative size O(1/k)).

Two kernels in the window that are both (1/h)-smooth are never ancestor and descendant, so this agrees with (2.2).
Checked numerically in T1 (correlation 1.0000 between the exact formula and the gridded CDF).

Classes. A kernel c in the window has class i = ln(phi(c) h). Class i < 0 ("low") kernels are individually heavy:
one of them carries a fraction e^{-i}/(D k) of a window of density D. (*) allows classes down to -ln(k/Lambda).

### 3.2 Shares by generation (corrects the "30 % PNT regime" estimate)
Write the top prime of c as q = h^{-b}; the parent m = c/q sits at distance t ~ 1/q = h^b left of the window.
Children of one parent are spaced t^2 ln(1/t) apart, so:
- b >= 12/17: the child prime ranges over an interval of length >= q^{7/12+eps}; Huxley gives an asymptotic count
  for every parent (pointwise in y);
- 6/11 <= b < 12/17: interval length q^theta, 1/6 < theta < 7/12: asymptotic only for almost all intervals
  (mean square), upper bound 2b/(2b-1) times the expectation from Brun-Titchmarsh;
- 1/2 < b < 6/11: only the Brun-Titchmarsh upper bound;
- b <= 1/2: at most one child per parent in the window ("sporadic"); no pointwise information at all.
Averaged over *all* windows the kernel weight is uniform in b (so 29.4 % has b >= 12/17). But in windows
*without low kernels* (the only ones relevant at a (*)-point) a kernel of height >= 1/h with top prime h^{-b} has
u = ln phi / ln q >= 1/b, and the Dickman weight gives the density R(1/b - 1) db, R(x) = int_x^infinity rho:

    share(b >= 12/17) = 60.1 %,   share(1/2 <= b < 12/17) = 29.2 %,   share(b < 1/2) = 10.7 %.

T1 confirms both statements (all windows: 0.49/0.21/0.30 for b < 1/2, [1/2, 12/17), >= 12/17; clean windows:
0.04-0.07/0.31-0.36/0.57-0.65, the deficit at small b being the truncation n <= 3e7).
Choosing scales that shrink faster than geometrically does not change these shares: they are properties of the
pair (y, h), not of the sequence of scales, and with h = l^A, A > 17/12, the sporadic parents even move inside
the previous interval. So "most of the mass in the PNT regime" is true (60 %) for clean windows at every scale,
and cannot be pushed to 100 % by the choice of scales.

### 3.3 The bookkeeping error in fact 6
Fact 6 says: density at scale h ~ (1/k) sum over e-adic scales t in (h, 1) of the density of the left neighbour
window W_t = (y - et, y - t], because each parent m in W_t contributes its expected
e^{-gamma} h/(phi(m) t ln(1/t) k). This is correct *on average over positions*, but:

    by 2.6 (exact), at a point satisfying (*), a parent with phi(m) < Lambda t/(2 h ln(2/h)) contributes nothing.

The parents that are lost are those whose children would be low kernels for the window. For a parent at
distance t = h^b with phi(m) = t^{-x} (x >= 1 by (*) at the parent), the child is allowed iff b >= 1/(1+x)
(up to ln k/k). So of the scale range b in (0,1) only the part (1/(1+x), 1) is realized: a parent of relative
height x realizes the fraction x/(1+x) of the mass that fact 6 attributes to it.

Model. Let W_t(x) dx be the weight profile of the parents at scale t (kernel weight in W_t by relative height
x = ln phi / ln(1/t), total proportional to the density D(t) at scale t). If allowed children are realized at
the expected rate (law of large numbers; the classes involved contain polynomially many kernels), then

    W_h(v) = int_{x >= max(v-1, 1)} W_{h^{v/(1+x)}}(x) dx/(1+x)   (v >= 1),
    total:  S(h) := k D(h) = sum over scales t of D(t) * (fraction of W_t with x >= ln(1/h)/ln(1/t) - 1).

If D(t) were constant = D, the right side is k D (1 - E[1/(1+x)]) < k D, and the profile cannot escape to
x = infinity (under the recursion the mean relative height maps X -> X/2 + 1). So the model has **no solution
with D(h) bounded away from 0**. The consistent solution has S(h) roughly constant, D(h) ~ C/ln(1/h): the
density of "phi-practical" integers (2.7). T2 and T3 agree with this quantitatively.

### 3.4 What a positive derivative would require: a boundary layer
Consequence (within the model) of flatness plus the law of large numbers for the bulk classes: let Low(h) be the normalized
weight (sum of 1/(phi(c) h)) of the kernels in (y, y+h] of class < i0. Comparing the windows h and h/e (each
contains its fair share of the weight if F'(y) = D) gives

    Low(h/e) = Low(h) + (weight of class i0 at scale h),

i.e. the weight that reaches the bottom of the bulk can never leave the low classes, so Low grows linearly in k:
a fixed positive fraction of D h must be carried by low kernels at every scale. Since (*) caps each of them at a
fraction O(1/Lambda) of the window, the window must contain at least about D Lambda low kernels, each at the
edge of what (*) allows (theta_c ~ Lambda/k), at **every** scale, with Lambda -> infinity.
For comparison the expected number of kernels with theta_c <= Theta in a window is about 2 rho Theta (rho the
local intensity, proportional to D), i.e. O(Lambda/k) at the edge. In a Poisson model the probability at scale
j is about (c/(jD))^{D Lambda}, and over k scales prod_j (c/(jD))^{D Lambda} = exp(-D Lambda k ln k (1+o(1))), against
only e^{k} available positions. Even with Lambda bounded (no derivative, only 0 < liminf <= limsup < infinity)
one needs a kernel with theta ~ Lambda/k at every e-fold of scale: probability prod_j (c Lambda/j) = (c Lambda)^k/k!.

Conjecture (strong form). For every y, either limsup_{h->0} nu((y-h, y+h))/h = infinity or
liminf_{h->0} nu((y-h, y+h))/h = 0. In particular the derivative is never positive and finite.

What "steering" really does: choosing the sub-interval with more class-0 kernels raises the density now, but the
kernel then stays in the window with growing relative weight e^{j} after j steps; it must be dropped before its
theta reaches Lambda/k, and then the density falls by its whole weight. Steering borrows against (*).

### 3.5 Why neither direction is provable with the tools I could bring
Both directions need the same missing input, a *pointwise* (in y) statement about kernels in windows of length h
at heights between 1/h and h^{-O(1)}:
- "exists" would need lower bounds for sporadic children (b <= 1/2) and for a boundary layer; I now think false.
- "none" needs (M), i.e. an upper bound: "bulk mass (kernels of class >= A in the window) <= eps(A) h" plus
  "low kernels cannot persistently cluster". Pointwise upper bounds are available only for b > 1/2
  (Brun-Titchmarsh, constant 2b/(2b-1), not integrable at b = 1/2). For b <= 1/2 the question is how many kernels
  of height Phi lie in an interval of length A/Phi; the only unconditional bound is of the type
  #{n <= x : n/phi(n) in I} << x/ln(1/|I|) (Erdős 1974), which loses a power of Phi here. The sharpest local
  results in the literature (Tenenbaum-Toulmonde 2006, Toulmonde's thesis) have error terms
  exp(-c sqrt(ln(1/eps) ln ln(1/eps))), far above the needed precision eps itself.
- Mean-square versions (pair correlation of kernels at the mean-spacing scale) are also open; exponential-sum
  methods give pointwise information only down to windows of length Q^{-2-small} for kernels built from several
  primes of size Q, never to the spacing scale.

---------------------------------------------------------------------------------------------------------------

## 4. Numerical tests (one core, numpy; scripts in the appendix)

Data: all squarefree n <= 3e7 with s_n in [0.5, 1.3] (6,865,911 kernels, with phi and largest prime), and the
gridded CDF cdf_W100000.npy (primes <= 1e5, grid 1e-6).

**T1 (exact decomposition and generation shares).** Windows (y, y+h], y uniform in [0.62, 1.18].
h = 2^-11: exact formula (2.1) with the n <= 3e7 kernels reproduces the grid mass with correlation 1.0000
(ratio quantiles 0.72..0.99, the missing part being kernels above 3e7); h = 2^-13: correlation 0.9999.
Shares of kernel weight by top prime q = Q^b, Q = 1/h (b < 1/2, [1/2, 12/17), >= 12/17):
all windows 0.492/0.209/0.299 (k=11), 0.508/0.221/0.271 (k=13);
windows with no kernel of height < 1/h: 0.042/0.308/0.650 (k=11), 0.069/0.359/0.572 (k=13).

**T2 (density on clean sets).** clean_k(theta0) = {y in [0.55,1.25] : phi(c)|s_c - y| >= theta0 for all kernels c
with |s_c - y| <= 2^-4 and phi(c) <= theta0 2^k}. Right density d at scale h = 2^-k on this set, theta0 = 0.25:

    k   ln(1/h)  fraction clean   mean d   mean*ln   q99*ln   max*ln    (all points: mean d ~ 0.715, median 0.29 -> 0.155)
    7     4.9      0.144          0.152     0.74      2.02     2.04
    9     6.2      0.109          0.123     0.77      1.50     1.99
    11    7.6      0.098          0.115     0.88      2.51     3.92
    13    9.0      0.077          0.085     0.76      2.46     3.58
    14    9.7      0.072          0.079     0.76      2.35     3.95

theta0 = 0.5: mean*ln between 0.47 and 0.66 for k = 8..14; theta0 >= 1: the clean set is empty on the grid from
k = 6 on. So on clean sets the density is about C(theta0)/ln(1/h) (0.8/ln for theta0 = 0.25); the maximum is the
bulk plus one or two kernels just above the threshold (each worth e^{-gamma}/(theta0 ln(1/h)) = 2.2/ln).

**T3 (fact 6 versus allowed parents).** For windows (y, y+h]: "actual" = M(Q) sum 1/phi(c) over kernels in the
window; P1 = expected mass from all parents (fact 6); P2 = expected mass from parents whose children have height
>= A/h; "bulk" = actual mass of kernels of height >= A/h. Mean densities:

    k=11, A=1: all windows: actual 0.837, P1 0.582 | bulk 0.206, P2 0.213 | low 0.631
               clean windows (no kernel of height < A/h): actual 0.183, P1 0.388, P2 0.184, corr(bulk,P2) 0.75
    k=11, A=4: clean: actual 0.107, P1 0.283, P2 0.112, corr 0.89
    k=13, A=1: clean: actual 0.147, P1 0.360, P2 0.153, corr 0.92;  all: bulk 0.168 vs P2 0.178

So at clean windows the fact-6 predictor overshoots by a factor 2.1 to 2.6, the allowed-parent predictor is right
to within 5 %, and bulk*ln(1/h) stays near 1.1 to 1.6 for both scales.

**T4 (finite-scale test of (M)).** S_k(D,K) = {y in [0.56,1.24] : for every j = 5..k, with h = 2^-j,
nu((y,y+h]) >= D h and no kernel c with |s_c - y| <= h and phi(c) h ln(1/h) <= K}. Lebesgue fraction on the grid:

    K=1: D=0.40: 1.6e-1, 1.0e-1, 4.0e-2, 5.6e-3, then 0 from j=9 on;   D=0.20: 4.5e-3 at j=14 (still decaying)
    K=2: D=0.40: 0 from j=8;  D=0.20: 2.9e-6 at j=10, 0 from j=11;  D=0.10: 1.1e-2 at j=14
    K=4: D=0.40: 0 from j=6;  D=0.20: 0 from j=8;  D=0.10: 0 from j=9;  D=0.05: 3.2e-3 at j=14

Consistent with (M) with K_D of order 1/D: when K D is above about 0.4 the set of counterexamples is already
empty at depth 2^-8 to 2^-11; for smaller K D it decays but the bulk level 0.8/ln(1/h) is still above D at these
depths. (This is a finite-scale consistency check, not evidence about the limit by itself.)

Earlier scripts in the folder: flat_points.py finds, among 1.1e6 grid points, a best spread of 0.96 (factor 2.6)
of the 20 one-sided densities over scales 2^-4..2^-13; no point is flat to better than that.

---------------------------------------------------------------------------------------------------------------

## 5. Answers to the questions in my brief

- *A notion of good interval that reproduces with density on a prescribed side.* The right notion is "T is flat
  as seen from J'" (2.8), and it is equivalent to the derivative. It reproduces only downward: the flat children
  of a flat interval have density lower by about ln(l/l') * C/ln(1/l); children above the average contain a low
  kernel and are not flat. I do not believe a two-sided version is true.
- *Arithmetic input.* Mertens suffices for all of Section 2. Beyond that: Huxley's theorem controls 60 % of the
  mass of a clean window pointwise, Brun-Titchmarsh bounds another 29 % from above (with a constant that blows up
  at b = 1/2), primes in almost all short intervals would give mean-square control down to b = 6/11, and the
  last 11 % (top prime below h^{-1/2}) needs counts of kernels in intervals at their mean-spacing scale, for
  which nothing usable is known.
- *Super-geometric scales.* They do not help (3.2).
- *The precise equidistribution statement.* For the direction I now believe: statement (M) of 2.9. It follows
  from (U) + (C):
  (U) for every eps > 0 there is A such that for all y in a compact subset of (0, infinity) and all small h:
      nu((y,y+h]) <= eps h + sum over kernels c with |s_c - y| <= h and phi(c) <= A/h of 2/(phi(c) ln(1/h));
  (C) for every y, A, and every N, there are arbitrarily small h such that
      sum over kernels c with |s_c - y| <= h, phi(c) <= A/h, phi(c) h ln(1/h) >= N of 1/(phi(c) h ln(1/h)) <= eps(N),
      with eps(N) -> 0.
  (U) is plausible (it fails only by a large deviation of polynomially many independent-looking events) but is a
  uniform pointwise upper bound for kernels in short intervals and is far out of reach; (C) is a statement
  about independence across scales. Known: neither. False: I see no reason.

---------------------------------------------------------------------------------------------------------------

## 6. If someone resumes

1. Do not spend more time on constructing a point. First try to break the argument of 3.3/3.4; the only loophole
   I see is a genuine arithmetic conspiracy producing, at every scale near one point, about D Lambda kernels with
   phi(c)|s_c - y| ln ~ Lambda (Lambda -> infinity). A cheap further test: extend T4 to depth 2^-20 with a CDF
   on a 1e-8 grid restricted to a short y-range (the convolution only needs the range [0, y_max]).
2. A rigorous route to "none" needs (M). Possible partial targets, in increasing difficulty:
   (a) prove 3.1 with explicit error terms (routine from 2.1, 2.3 and Erdős's sup bound);
   (b) prove the profile statement of 3.2 for b >= 12/17 at a point where F' exists (Huxley + partial summation);
   (c) prove (U) on average over y with respect to Lebesgue measure restricted to clean sets (needs the measure of
       phi-practical-type kernels under nu_Q, a product-measure computation in the style of Weingartner);
   (d) the pointwise statement (U): needs new ideas (an upper-bound sieve for kernels in an interval of length
       A/Phi, i.e. for solutions of |c phi(c') - c' phi(c)| <= A' Phi).
3. A weaker theorem that might be reachable: "if F'(y) exists and is finite then F'(y) = 0 for all y outside an
   explicit exceptional set" via (c) and Borel-Cantelli; this would not settle Erdős 50 but would be new.
4. Literature anchors: Erdős 1974 (sup bound), Tenenbaum-Toulmonde, Funct. Approx. 35 (2006) 321-338 (local
   expansion at t = 1 and at phi(n)/n with small n, error exp(-c sqrt(ln ln2))), Weingartner / Saias / Tenenbaum on
   integers with dense divisors, Pomerance-Thompson-Weingartner on phi-practical numbers, Huxley 1972 (7/12),
   Montgomery-Vaughan (Brun-Titchmarsh with constant 2).

---------------------------------------------------------------------------------------------------------------

## Appendix: scripts used (run in a scratch directory; kernels.npz is produced by the first one)

    # sieve.py  (N = 3e7): phi, squarefree mask, largest prime factor; keep squarefree n with 0.5 <= ln(n/phi) <= 1.3
    import numpy as np
    N = 30_000_000
    phi = np.arange(N + 1, dtype=np.int64); gpf = np.zeros(N + 1, dtype=np.int32)
    isp = np.ones(N + 1, dtype=bool); isp[:2] = False
    for i in range(2, int(N ** 0.5) + 1):
        if isp[i]: isp[i * i::i] = False
    sqf = np.ones(N + 1, dtype=bool); sqf[0] = False
    for p in np.nonzero(isp)[0]:
        p = int(p); phi[p::p] -= phi[p::p] // p; gpf[p::p] = p
        if p * p <= N: sqf[p * p::p * p] = False
    n = np.nonzero(sqf)[0]; s = np.log(n / phi[n]); sel = (s >= 0.5) & (s <= 1.3); n = n[sel]; s = s[sel]
    o = np.argsort(s, kind='stable'); np.savez('kernels.npz', n=n[o], s=s[o], phi=phi[n][o], gpf=gpf[n][o])

    # T2 (core): difference array of forbidden intervals of radius min(theta0/phi, 2^-4) around each kernel with
    #   phi <= theta0 2^k; clean = cumulative sum == 0; density = (cdf[i + h/delta] - cdf[i]) / h on clean grid points.
    # T3 (core), for a window (y, y+h], Q = 1/h, kernels sorted by s:
    #   actual = sum 1/phi over kernels in the window with gpf <= Q; low = those with phi < A/h; bulk = actual - low
    #   parents m with s in [y-0.1, y-h), t = y - s_m, gpf_m < 1/t:  w = 1/(phi_m t ln(1/t))
    #   P1 = h * sum w;  P2 = h * sum of w over parents with phi_m/t >= A/h;  multiply all by M(Q)/h for densities
    # T4 (core): alive &= (no kernel with phi <= K/(h ln(1/h)) within h)  &  (cdf[i + h/delta] - cdf[i] >= D h),
    #   for h = 2^-5, ..., 2^-14 successively; report alive.mean().
