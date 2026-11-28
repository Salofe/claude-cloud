# Erdős 50 — literature and exact-structure notes (researcher 4, 28 Nov 2026)

Status legend: [LIT] = statement read in the cited source; [PROVED] = proved in this file, every step written out;
[HEUR] = heuristic; [NUM] = numerical observation. Nothing here is formalized in Lean.

## 0. Bottom line

- NOT SOLVED. I have no complete proof in either direction. Status: PARTIAL.
- Literature: the question is open. No paper proves or disproves the existence of a point with finite positive
  derivative, one-sided or two-sided; Erdős himself already asked the one-sided question in 1974. Details in §1.
- Fully proved here (§2–§4): the exact crossing formula; sharp two-sided spike bounds; a new "weight law"
  (Theorem A): at a point y with F'(y) = D in (0, infinity) the squarefree kernels k with s_k in (y, y+h] and
  P+(k) <= R carry total weight sum 1/phi(k) = (1+o(1)) e^gamma D h log(1/h), uniformly for 1/(eps h) <= R <=
  2/(eps^2 h); an explicit quantitative form of the necessary condition (*) (Theorem B); and a conditional theorem
  (Theorem C): two precisely stated lemmas (H1 "deficit" and H2 "no rich approximation") together imply Erdős's
  conjecture that NO such point exists.
- Heuristic conclusion (§5), which CONTRADICTS item 6 of CONTEXT.md: the expected answer is that no point with
  finite positive derivative exists (Erdős's conjectured "for no x" is true), and even no finite positive
  one-sided derivative. Reason: at such a point a fixed positive fraction (about 45–56 %) of the mass of every
  window (y, y+h] would have to be carried by the spikes of kernels of height phi(k) <~ 1/h lying INSIDE the
  window; in a typical window these are absent (their expected contribution is a St. Petersburg-type mean carried
  by rare events), and condition (*) forces the contribution to be split among psi -> infinity kernels each of
  class tau*phi ~ psi/log(1/h). Such a configuration has "probability" about (C/log(1/h))^(c psi) per e-fold of
  scale, against an entropy of at most one e-fold of positions, so it dies out. The 1/k-per-scale "noise" of
  CONTEXT item 6 is not symmetric noise: its positive part is a rare heavy-tailed event and cannot be steered.
- Missing for a proof of non-existence: H1 (an asymptotic-constant upper bound for the mass of windows free of
  low kernels; needs prime counts in short intervals with constant 1, where Brun–Titchmarsh loses a factor 2)
  and H2 (an arithmetic statement about clusters of values log(k/phi(k)); no tool known to me).

## 1. What the literature actually contains

Sources read (open-access copies) in full or in the relevant part:

1. P. Erdős, Some of my favourite problems in number theory, combinatorics, and geometry, Resenhas 2 (1995)
   165–186. Exact wording, p. 6: "Schoenberg proved about 70 years ago that phi(n) has a distribution function
   ... I proved that the distribution function is purely singular. Denote the distribution function by f(x). Is
   it true that for no x can f(x) have a finite positive derivative? (250 dollars for a proof or disproof.)"
2. P. Erdős, On the distribution of numbers of the form sigma(n)/n and on some related questions, Pacific J.
   Math. 52 (1974) 59–65. Introduction, for the distribution function g of sigma(n)/n: "its derivative is almost
   everywhere 0. As far as I know it is not known if the derivative can take any other value. It is easy to see
   that the derivative from the right of g(c) for c = sigma(n)/n is infinity, but it is doubtful if the
   derivative from the left exists. I do not know if the derivative from the right (or left) can take any value
   other than 0 or infinity. It is easy to see that there is a dense set of values of c for which the derivative
   does not exist from the left and from the right." Theorem of that paper: F(x; a, a + 1/t) < c x / log t
   (sharp modulus of continuity). So the question, in the stronger one-sided form, dates from 1974.
3. P. Erdős, On the distribution function of additive arithmetical functions and on some related problems, Rend.
   Sem. Mat. Fis. Milano 27 (1957): only restates pure singularity.
4. V. Toulmonde, Module de continuité de la fonction de répartition de phi(n)/n, Acta Arith. 121 (2006) 367–402.
   With G(t) = density{phi(n)/n <= t}, K(t) = sum_{phi(n)/n = t} 1/n (= 1/phi(m) at t = phi(m)/m, m squarefree),
   A(eps) = {phi(n)/n : n <= eps^(-1/8)}, L(x) = exp(sqrt(log x loglog x)):
   - Théorème 1: uniformly for 0 < eps < 1/3 and t in A(eps),
     G(t) - G(t - eps t) = K(t) (G(1) - G(1 - eps)) + O(L(1/eps)^(-1/5)),
     G(t (1-eps)^(-1)) - G(t) = O(L(1/eps)^(-1/5)).
   - Théorème 2: sup_t {G(t) - G(t - eps t)} = G(1) - G(1 - eps) + O(L(1/eps)^(-1/5)); the sup is attained
     within an explicit tiny neighbourhood of t = 1/2.
   - Théorème 3: for r > 1, int_0^infty {G(t) - G(t - eps t)}^r dt/t = C_r e^(-r gamma) eps (log 1/eps)^(-r)
     (1 - U_r(eps)), C_r = prod_p (1 + (p-1)^(-r)) = sum over squarefree k of phi(k)^(-r).
5. G. Tenenbaum, V. Toulmonde, Sur le comportement local de la répartition de l'indicatrice d'Euler, Funct.
   Approx. Comment. Math. 35 (2006) 321–338. Théorème 1.2: 1 - G(1 - 1/sigma) = sum_{n<N} g_n (log sigma)^(-n)
   + O(|g_N| (log sigma)^(-N) + exp(-c (log sigma)^(3/5) (loglog sigma)^(-1/5))), g_1 = e^(-gamma), g_2 = 0,
   g_3 = -pi^2 e^(-gamma)/12, g_n ~ e^(-gamma) (-1)^n (n-3)!. Only the point t = 1 is treated (by Toulmonde's
   Théorème 1 this transfers to the spike side of every atom phi(m)/m).
6. J.-M. Deshouillers, M. Hassani, A note on the distribution function of phi(p-1)/(p-1), J. Aust. Math. Soc. 93
   (2012) 77–83: the shifted-prime analogue is not differentiable from the left at phi(m)/m (m even), by moments;
   they note that the local behaviour away from such points is not understood.
7. Status data: teorth/erdosproblems (data/problems.yaml) lists problem 50 as open (last update 2025-08-31);
   conjectures.io shows no submission up to the week of 28 Nov 2026. Searches for 2020–2026 work on the
   derivative question (arXiv, HAL, general web) returned nothing relevant.

Verdict. Proved in the literature: derivative 0 Lebesgue-a.e.; one-sided derivative +infinity on the spike side
of every value phi(m)/m (with an asymptotic expansion); a bound O(L^(-1/5)) (much weaker than O(eps)) on the
other side of those values; the sharp sup-norm and L^r norms of the modulus of continuity. Not proved anywhere:
existence or non-existence of any point with finite positive derivative (two-sided or one-sided), or any
restriction on candidate points beyond "not of the form phi(m)/m". Nothing in the literature settles or nearly
settles the question. The L^r result (item 4, Th. 3) is consistent with the picture below: all moments of the
local mass are carried by the spikes at atoms.

## 2. Setup and elementary lemmas [PROVED]

Notation. p, q denote primes. eps_p are independent, P(eps_p = 1) = 1/p. lam_p = -log(1 - 1/p), so
1/p < lam_p <= 1/(p-1). Y = sum_p eps_p lam_p (converges a.s. since sum_p lam_p/p < infinity); nu = law of Y,
F(y) = nu((-infinity, y]). By Schoenberg's theorem (and continuity of F, Erdős) the density f(c) of
{n : phi(n) < c n} equals P(Y > -log c) = 1 - F(-log c) for 0 < c <= 1; hence f'(x) exists and equals
F'(-log x)/x whenever one side exists, for 0 < x < 1. (At x = 1 the difference quotient tends to infinity by
Lemma 3 with k = 1; at x = 0 the derivative is 0.) So the problem is: is there y > 0 with F'(y) in (0, infinity)?

For squarefree k: s_k = sum_{p | k} lam_p = log(k/phi(k)), P+(k) = largest prime factor (P+(1) = 1), and k is
called a kernel. k -> s_k is injective (if k phi(k') = k' phi(k), the largest prime dividing k k' must divide
both k and k'; cancel and induct). M(t) = prod_{p <= t} (1 - 1/p), M(t^-) = prod_{p < t} (1 - 1/p). Explicit
Mertens bounds (Rosser–Schoenfeld 1962, Th. 7, plus a direct check for t < 10^6, script lit_*): for t >= 2,
    1/(3 log t) <= M(t),   and   M(t) = (e^(-gamma)/log t) (1 + O(1/log^2 t)).
Y_{<=R} = sum_{p <= R} eps_p lam_p, T_R = sum_{p > R} eps_p lam_p (independent), G_R(r) = P(T_R <= r).
P(Y_{<=R} = s_k) = M(R)/phi(k) for every kernel k with P+(k) <= R (product of 1/p over p | k and (1 - 1/p) over
the other primes <= R). For an interval J write
    W_J(R) = sum of 1/phi(k) over kernels k with s_k in J and P+(k) <= R,
so that P(Y_{<=R} in J) = M(R) W_J(R).

Lemma 1 (tail function). Let R >= 1, r > 0.
 (a) E T_R <= 1/floor(R), hence G_R(r) >= 1 - 1/(floor(R) r).
 (b) If q < 1/r then G_q(r) <= M((1/r)^-)/M(q).
 (c) If q <= R then G_q(r) >= (M(R)/M(q)) G_R(r); and G_q(r) >= G_Q(r) whenever q >= Q.
Proof. (a) E T_R = sum_{p > R} lam_p/p <= sum_{n > R} 1/(n(n-1)) = 1/floor(R); then Markov. (b) For a prime p
with q < p < 1/r we have lam_p > 1/p > r, so T_q <= r forces eps_p = 0 for all such p. (c) The event
{eps_p = 0 for q < p <= R} and {T_R <= r} are independent and their intersection lies in {T_q <= r}; and
T_q <= T_Q pointwise when q >= Q. QED
[NUM] lit_tail_bounds.py: for q = 10, 100, 1000 and r = (1/q) 2^(-j) the computed G_q(r) lies between the two
bounds, the upper bound (b) being sharp to within 1–4 %.

Lemma 2 (crossing formula). For y real put C_y = {kernels k > 1 : s_{k/P+(k)} <= y < s_k} and q_k = P+(k). Then
for every h > 0
    nu((y, y+h]) = sum over k in C_y with s_k <= y + h of (M(q_k)/phi(k)) G_{q_k}(y + h - s_k),
and nu((y, infinity)) = sum_{k in C_y} M(q_k)/phi(k).
Proof. Let S_p = sum_{p' <= p} eps_{p'} lam_{p'}; S_p increases to Y. On {Y > y} there is a first prime q with
S_q > y; then eps_q = 1 and S_{q'} <= y for the previous prime q'. The primes p <= q with eps_p = 1 form a kernel
k with P+(k) = q, s_k = S_q > y and s_{k/q} <= y, i.e. k in C_y, and Y = s_k + T_q. Conversely for k in C_y the
event E_k = {the configuration restricted to primes <= q_k is exactly k} has probability M(q_k)/phi(k), is
independent of T_{q_k}, and on E_k the first crossing happens at q_k. The events E_k, k in C_y, are pairwise
disjoint: if E_k and E_k' both occur with q_k < q_k', then k is the restriction of k' to primes <= q_k, so
s_{k'/q_k'} >= s_k > y, contradicting k' in C_y. Hence {Y in (y, y+h]} is the disjoint union over k in C_y of
E_k intersected with {T_{q_k} <= y + h - s_k}. QED
[NUM] lit_toy_crossing.py: in the finite model with the ten primes <= 29 both sides agree to 2e-16 for 40
random (y, h), by brute force over all 1024 subsets.

Lemma 3 (weights are dominated by mass; spike lower bound). Let J be an interval, R >= 1, delta > 0 with
floor(R) delta > 1. Then
    W_J(R) <= nu(J + [0, delta]) / ( M(R) (1 - 1/(floor(R) delta)) ).
In particular for one kernel k and R >= P+(k): nu([s_k, s_k + delta]) >= (M(R)/phi(k)) (1 - 1/(floor(R) delta)).
Proof. The events {Y_{<=R} = s_k} for distinct kernels k with P+(k) <= R are disjoint, have probability
M(R)/phi(k) and are independent of T_R; on {Y_{<=R} = s_k, T_R <= delta} with s_k in J we have Y in J + [0, delta].
Sum and use Lemma 1(a). QED

Lemma 4 (mass is dominated by weights). For z real, h > 0 and Q >= 2:
    nu((z, z+h]) <= M((1/h)^-) W_{(z, z+h]}(Q) + 3 nu((z, z + 4/Q]).
Proof. Use Lemma 2 with y = z. Take a term with k in C_z, s_k <= z + h, and put q = q_k, r = z + h - s_k in
[0, h). If r = 0 the term vanishes (G_q(0) = prod_{p > q}(1 - 1/p) = 0). If q < 1/r, Lemma 1(b) gives
M(q) G_q(r) <= M((1/r)^-) <= M((1/h)^-) because 1/r > 1/h. If q >= 1/r then M(q) G_q(r) <= M(q) <= M((1/r)^-)
<= M((1/h)^-). So every term is at most M((1/h)^-)/phi(k); the terms with q_k <= Q are indexed by a subset of
the kernels counted in W_{(z,z+h]}(Q). For the terms with q_k > Q use G <= 1; it remains to bound
Sigma = sum_{k in C_z, q_k > Q} M(q_k)/phi(k). For such k, 0 < s_k - z <= lam_{q_k} <= 1/(q_k - 1) <=
1/floor(Q) <= 3/(2Q) (as floor(Q) >= 2Q/3 for Q >= 2). Applying Lemma 2 to the window (z, z + 4/Q] and keeping
only these k, each has room at least 5/(2Q), and by Lemma 1(c),(a) G_{q_k}(5/(2Q)) >= G_Q(5/(2Q)) >=
1 - 2Q/(5 floor(Q)) >= 2/5. Hence (2/5) Sigma <= nu((z, z + 4/Q]). QED
[NUM] lit_lemma_tests.py: on 180000 random windows for each R = Q in {256, 1024, 4096} the ratio lhs/rhs of
Lemma 3 never exceeded 0.90 and that of Lemma 4 never exceeded 0.67 (nu taken from the 1e-6 grid CDF).

## 3. Rigorous consequences at a point of finite positive derivative [PROVED]

Throughout this section y > 0 is a point with F'(y) = D in (0, infinity), and
    eta(H) = sup over 0 < |u| <= H of |F(y+u) - F(y) - D u| / (D |u|),
a nondecreasing function with eta(H) -> 0 as H -> 0. For intervals with both endpoints in [y - H, y + H] of
length l this gives |nu(J) - D l| <= 2 eta(H) D H, and for intervals with one endpoint y the error is
eta(H) D l.

Theorem A (weight law). Let 0 < eps <= 1/4 and h > 0 with (1 + eps) h <= H, and put eta = eta(H). Then
 (i)  for every R >= 2/(eps^2 h):   W_{(y, y+h]}(R) <= (1+eta)(1+eps) D h / ((1 - eps) M(R));
 (ii) for Q = 1/(eps h):            W_{(y, y+h]}(Q) >= (1 - eta - 12 (1+eta) eps) D h / M((1/h)^-).
Consequently, as h -> 0, for any R = R(h) with 1/(eps h) <= R <= 2/(eps^2 h),
    sum of 1/phi(k) over kernels k with y < s_k <= y+h, P+(k) <= R
        = e^gamma D h log(1/h) (1 + O(eta(2h) + eps + log(1/eps)/log(1/h))),
and the same holds for the windows (y - h, y] (there (i) is unchanged and (ii) reads
W_{(y-h, y]}(Q) >= (1 - 7 eta - 12 eps) D h / M((1/h)^-)).
Proof. (i) Lemma 3 with J = (y, y+h], delta = eps h: floor(R) delta >= (R - 1) eps h >= 2/eps - 1 >= 1/eps, and
nu((y, y + h + eps h]) <= (1+eta) D (1+eps) h. (ii) Lemma 4 with z = y: nu((y,y+h]) >= (1 - eta) D h and
3 nu((y, y + 4 eps h]) <= 12 (1+eta) D eps h. For the left window use z = y - h, where
nu((y-h, y-h+4 eps h]) <= 4 eps D h + 2 eta D h. The asymptotic form follows from Mertens and
W(Q) <= W(R). QED

Remarks. (1) Theorem A says that the purely atomic truncations nu_R have the same density D as nu on windows
(y, y+h] as soon as R h -> infinity slowly, and that kernels with P+(k) between 1/(eps h) and 2/(eps^2 h) carry
only an O(eta + eps + log(1/eps)/log(1/h)) share of the weight. (2) The same proof gives, for every subwindow
J of [y-H, y+H] of length l >= kappa H, the weight law with relative error O(eta/kappa + eps + ...). (3) An
immediate corollary: the number of kernels with y < s_k <= y+h, phi(k) <= Phi and P+(k) <= R is at most
(1+o(1)) e^gamma D h Phi log R; e.g. at most (1+o(1)) e^gamma D log(1/h) kernels of height <= 1/h lie in
(y, y+h].

Theorem B (quantitative form of (*), both sides). y is not of the form s_m. For a kernel k with
0 < tau := |s_k - y| <= 1/3 put eta~ = max(eta(2 tau), tau). Then
    tau phi(k) >= 2/eta~     or     tau phi(k) log(1/tau) >= 1/(72 D eta~).
In particular |s_k - y| phi(k) log(1/|s_k - y|) -> infinity as s_k -> y.
Proof. If y = s_m then by Lemma 3 (R = 3/delta) nu([y, y+delta]) >= M(3/delta)/(2 phi(m)) >= 1/(6 phi(m)
log(3/delta)), so the right difference quotient is unbounded. Now let delta = eta~ tau <= tau and R =
max(P+(k), 3/delta); then floor(R) delta >= 2, and by Lemma 3
    1/phi(k) <= 2 nu([s_k, s_k + delta]) / M(R).
Both endpoints of [s_k, s_k+delta] are within 2 tau of y, so (F continuous) nu([s_k, s_k+delta]) <= D delta +
eta(2 tau) D (2 tau + delta) <= 4 D eta~ tau. If P+(k) > 3/delta then phi(k) >= P+(k) - 1 >= 2/delta, i.e.
tau phi(k) >= 2/eta~. Otherwise R = 3/(eta~ tau) <= 3/tau^2, M(R) >= 1/(3 log(3/tau^2)) >= 1/(9 log(1/tau)) and
tau phi(k) >= M(R)/(8 D eta~) >= 1/(72 D eta~ log(1/tau)). QED

Corollary B1. For h <= 1/e every kernel k with y < s_k <= y + h satisfies
    1/phi(k) <= 72 (D + 1) eta*(h) h log(1/h),      eta*(h) = max(eta(2h), h).
(Use tau log(1/tau) <= h log(1/h) and eta~ <= eta*(h).) Together with Theorem A: the weight
e^gamma D h log(1/h) of a window is spread over at least c/eta*(h) -> infinity kernels, none of which carries
more than an O(eta*(h)) share. [This is the rigorous core of "no single kernel may dominate".]

Lemma 5 (genealogy) [PROVED, trivial]. If y < s_k <= y + h and P+(k) < 1/h then k in C_y, i.e. the parent
k/P+(k) satisfies s <= y (because lam_p > 1/p > h). So every kernel of height phi(k) <= 1/h - 1 in (y, y+h]
is m p with m a kernel to the left of y at distance t_m = y - s_m in [lam_p - h, lam_p), p = P+(k) > P+(m).
Writing q*(t) = 1/(1 - e^(-t)) (so lam_p > t iff p < q*(t)), the children of a left kernel m near y are the m p
with p a prime close to q*(t_m): the child sits at signed distance lam_p - t_m from y and has height
phi(m)(p - 1).

Lemma 6 (rational points satisfy (*) automatically) [PROVED]. Let x0 = a/b in (0,1) in lowest terms, y0 =
-log x0. For every kernel k with phi(k)/k != a/b: |phi(k)/k - a/b| >= 1/(b k), hence |s_k - y0| >= 1/(b k) and
|s_k - y0| phi(k) >= phi(k)/(b k). So near y0 all kernels have class |s_k - y0| phi(k) >= (a/b - o(1))/b, and
condition (*) holds at y0 from both sides, unless x0 is itself a value phi(m)/m (then it holds from the
non-spike side). Hence (*) alone cannot exclude rational points, nor the non-spike side of atoms; these are
exactly the points where Erdős (1974) said he could not decide the one-sided derivative. [HEUR, §5: the
derivative there is 0, because kernels of class < 1/b are absent.]
