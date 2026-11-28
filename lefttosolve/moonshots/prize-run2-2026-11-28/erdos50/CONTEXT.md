# Erdős 50: working context for the second prize run (28 Nov 2026)

Status of everything below: heuristic unless marked PROVED-ON-PAPER. Nothing here is formalized.

## The problem
Lean statement (formal-conjectures, `FormalConjectures/ErdosProblems/50.lean`):

    def IsDistributionOfPhiRatio (f : ℝ → ℝ) : Prop :=
      ∀ c ∈ Icc (0 : ℝ) 1, {n : ℕ | (φ n : ℝ) < c * n}.HasDensity (f c)
    theorem erdos_50 : ∀ᵉ (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f),
        ¬∃ x ∈ Icc (0 : ℝ) 1, ∃ y > 0, HasDerivWithinAt f y (Icc 0 1) x

So the question is whether the distribution function f of phi(n)/n has NO point where the derivative exists and
is a positive real. Erdős (1995) proved f is continuous and purely singular; prize $250; the erdosproblems.com
thread has no comments. A disproof on lefttosolve would be `OMA.disproof`, which needs a function f with the
density property (Schoenberg's theorem) AND a point with positive finite derivative.

## Reformulation
Let eps_p be independent Bernoulli(1/p) over primes p, lam_p = -log(1 - 1/p), Y = sum_p eps_p lam_p, nu = law of Y.
Then f(c) = P(Y > -log c) for c in (0,1]. f has a positive finite derivative at x in (0,1) iff the CDF F of Y has
one at y = -log x. (x = 0: derivative 0. x = 1: difference quotient tends to infinity.)

Notation: a "kernel" is a squarefree m; s_m = sum_{p | m} lam_p = log(m / phi(m)); P+(m) its largest prime.
nu_Q = law of the truncation to primes <= Q: atoms at s_m (P+(m) <= Q) with mass (1/phi(m)) M(Q),
M(Q) = prod_{p <= Q} (1 - 1/p) ~ e^{-gamma} / log Q. Tail T_Q = sum_{p > Q} eps_p lam_p, G_Q(r) = P(T_Q <= r);
for r < 1/Q, G_Q(r) = (log Q / log(1/r)) (1 + o(1)) (no prime between Q and about 1/r, and E T_R ~ 1/(R log R)).

## Facts
1. (PROVED-ON-PAPER, elementary.) Spike lemma: for a kernel m and small delta,
   nu((s_m, s_m + delta]) >= c / (phi(m) log(1/delta)). So in Y-coordinates every atom s_m carries a
   logarithmic spike of mass immediately to its right.
2. (PROVED-ON-PAPER given 1.) Necessary condition (*): if F'(y) exists and is finite, then
   t_k phi(k) log(1/t_k) -> infinity along squarefree k with t_k = |y - s_k| -> 0.
   (Compare two intervals with common endpoint y whose difference is the spike interval.)
3. Points satisfying (*) exist: kernels with phi(k) near 2^j within C/(2^j j) of a point number about 1/j per
   scale, a divergent but borderline series, so a nested-interval construction avoids them.
4. Exact crossing formula. For h > 0,
   nu((y, y+h]) = sum over squarefree k = m q (q = P+(k), m = k/q) with s_m <= y < s_k <= y + h of
                  (1/phi(k)) M(q) G_q(y + h - s_k).
   (Order the primes of a configuration increasingly; q is the first prime at which the partial sum exceeds y.)
5. Local density at scale h: d_h(y) = nu(y-h, y+h)/(2h) is about
   (e^{-gamma} / (2 h log(1/h))) * sum of 1/phi(m) over kernels m with P+(m) <= 1/h and |s_m - y| < h.
   Kernels of height phi(m) near Phi have spacing about 1/Phi, so a window of length h holds about 2^i kernels of
   height 2^i/h, and each dyadic height class carries a 1/log(1/h) share of the window's mass.
6. Key heuristic. Going from scale 2^-k to 2^-(k+1) the density changes by a relative amount of order 1/k
   (only the few lowest height classes fluctuate, each worth a 1/k share). For Cantor-type or Minkowski-type
   singular functions the change per scale is of order 1, which is why a finite positive derivative is impossible
   there. Here sum 1/k diverges while sum 1/k^2 converges, so one expects to be able to steer the density along
   nested intervals to any positive limit: the conjectured answer to Erdős's question is NO (such points exist).
7. Numerics (files `nu_grid.py`, `local_density.py`, `flat_points.py`, CDF on a 1e-6 grid with primes <= 1e5 in
   `cdf_W100000.npy`): at Lebesgue-random points the median density at scale 2^-k is about 1.6/k for k = 3..13,
   and k * |log d_{k+1}/d_k| has median about 1.4, stable in k. The asymptotic regime is far out of numerical
   reach (the measure is still very rough at k = 13), so numerics neither confirm nor refute the conjecture.

## Where a rigorous proof gets hard
- Flatness. To get a derivative one needs nu(I)/|I| -> D for ALL short intervals I with endpoint y, hence
  near-uniform density on all subintervals of the nested intervals. Pigeonhole gives subintervals with density
  above or below average, but not uniformity; uniformity is an equidistribution statement for kernels (values of
  phi(m)/m) at the scale of their mean spacing.
- Arithmetic input. A kernel k = m q lies in (y, y+h] iff lam_q is in a window of length h; for parents m at
  distance t from y the prime q lies in an interval of length about h/t^2 around 1/t. For t < h^{0.68} this is
  the prime number theorem in short intervals (length q^{0.525}); for larger t one needs averages over many
  parents, or a choice of y that makes the sporadic terms harmless.
- Own-chain spikes. If y is drawn from a product measure (eps_p Bernoulli(s/p)), the truncations of y's own
  expansion give kernels m_i with p_{i+1} >> phi(m_i) infinitely often, which violates (*). Any random
  construction must condition these away (bounded jumps) or use a tilt s_p -> infinity.
- Expectations are dominated by rare heavy atoms: P(|Y - Y'| < h) ~ C/log^2(1/h) >> h. Moment methods must be
  truncated (exclude windows containing kernels with phi <= Lambda/(h log(1/h))).

## Tools and rules
- Python with numpy is available; keep jobs to one core and under 3 GB. No Lean in this phase.
- Web: arXiv, HAL, Numdam, OEIS, the teorth/erdosproblems GitHub data are fine. If a site refuses automated
  fetches, do NOT spoof a browser user-agent; use another source.
- Write notes as you go to this folder (one file per agent, named in your instructions). Do not commit or push.
- Honesty rule: a gap is a gap. State exactly which steps are proved and which are heuristic.
