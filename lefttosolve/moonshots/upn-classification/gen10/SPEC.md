STATUS: DRAFT 1 (01:55 UTC 10 Dec). Rules and proofs below are stable; what may still change: the policy
constants (deferral threshold, weights, prime-list bound), whether V2 / OM / COF stay in the recommended set
(ablation running), the chunk list. policy.py in this directory is always the exact reference.

# gen10: kernel search for "no unitary perfect number has exactly ten parts"

Files: `policy.py` (reference search, `python3 -I policy.py k`), `validation.txt`, `chunks.json`, this file.

## 0. Result so far

k = 10 finishes with ZERO survivors in about 8 M steps (first complete run, 01:47 UTC, before tuning); k = 9 in
about 45-65 k steps (gen9 Lean rule set: 235,554). See section 6 for the current numbers.

## 1. States and invariants

Throughout N := 2 P. All quantities are natural numbers.

**STD state (j, P, m, D)** with remaining set S (a Finset of naturals, card S = j). Invariant `Inv S P m D`
(this is exactly gen9 `upy_Inv`):
- 0 < P, 0 < D, 1 <= m;
- every x in S: m <= x, IsPrimePow x, Coprime x P; elements of S pairwise coprime;
- (prod_{x in S} (1 + x)) * D = N * prod_{x in S} x.

**DEF state (j, P, m, D, r, y0)** with remaining "other" set S (card S = j) and deferred part y.
Invariant `DInv S y P m D r y0`:
- y not in S and `Inv (insert y S) P 1 D` (so: positivity, all j + 1 parts prime powers, coprime to P, pairwise
  coprime, and (prod_{x in S} (1 + x)) * (1 + y) * D = N * (prod_{x in S} x) * y);
- every x in S: m <= x (the lower bound m is for the OTHER parts only), 1 <= m;
- r is prime, r divides y0, and y = y0 * r^i for some i (hence y0 <= y, r | y, y is a power of r, 1 <= y0).

Root: STD (k, 1, 2, 1) with S = the set of unitary parts (gen9 `upy_parts`).
A checker returns true ("refuted") only if no S can satisfy the invariant; policy.py records a "survivor"
wherever the Lean checker would return false. Returning false is always sound, so every fallback / fuel
exhaustion may simply return false.

Derived notation: g := gcd(D, N), E := D / g ("reduced denominator"), c := D / (N - D) + 1 (when D < N).

Basic facts (B1-B3 are in gen9 core.lean):
- **B1 (RATIO)** S nonempty and Inv  ==>  D < N. (prod (1+x) > prod x; `upy_lt_of_eq`.) For DEF states
  insert y S is always nonempty, so D < N always.
- **B2 (E-divisibility)** Inv ==> E divides prod_{x in S} x (`upy_E_dvd`). For DEF: E | (prod_S x) * y.
- **B3 (GV)** Inv ==> Coprime E P (`upy_gv`): E divides a product of numbers coprime to P.
- **B4 (single part)** If x in S and S has another element (or, in a DEF state, always): D (1 + x) < N x,
  i.e. (N - D) x > D, i.e. x >= c. Proof: remove x; the rest is a nonempty set satisfying Inv with
  (P x, D (1 + x)) (`upy_child_inv`), apply B1.
- **B5 (parity)** If P is odd and card S >= 2 then some element of S is even, hence (prime power) a power of
  two, and it is the only even element (pairwise coprime). Proof: if all x in S are odd then 2 | 1 + x for
  each, 4 | prod (1 + x) | N prod x = 2 * odd. Contradiction. Same for DEF with P odd: among the j + 1 parts
  (j >= 1) one is even; if r != 2 it lies in S.
  If P is even every part is odd (coprime to P).

## 2. Rules for STD states

Each rule is "if the checker for the listed children returns true then no S satisfies Inv at this state".

**L1 (j = 1)** (gen9 `upy_L1`). S = {x}: (1 + x) D = N x, so x (N - D) = D. Survivor iff D < N, (N - D) | D,
x := D / (N - D) >= m, gcd(x, P) = 1.

**FEAS** (gen9 node test). Prune if (m + 1)^j * D < N * m^j. Proof: all x >= m, so
prod (1 + x) * m^j <= (m + 1)^j * prod x (`upy_minb`, `upy_mono`), hence N m^j <= (m + 1)^j D.

**V2 (P even)**. Let d := gcd(D, 2^4096) (any power of two dividing D works). Prune if (2^j * d) does not
divide N. Proof: P even ==> every x in S is odd ==> 2 | (1 + x) ==> 2^j | prod (1 + x). With d | D:
2^j d | prod (1 + x) * D = N * prod x. prod x is odd and 2^j d is a power of two (it divides 2^(j + 4096)), so
Coprime (2^j d) (prod x) and therefore 2^j d | N. No valuations needed.

**TW (j = 2, P odd)** (gen9 `upy_tw`, plus a start jump). By B5 S = {z, T}, T = 2^b, z odd. By B4 both are
>= c, so z >= mm := max(m, c). The equation gives T * ((N - D) z - D) = D (1 + z). The function
z -> D (1 + z) / ((N - D) z - D) is decreasing for z >= c, so T * A <= B with A := N mm - D (mm + 1) > 0 and
B := D (mm + 1). The loop runs T over powers of two while T * A <= B and tests whether
den := N T - D (1 + T) > 0, den | D (1 + T), z := D (1 + T) / den, z != T, z >= m, T >= m, gcd(z, T) = 1,
gcd(z T, P) = 1 (survivor if all hold). Start jump (TWJ): T >= c by B4 and 2^(log2 c) <= c, so the loop may
start at T0 := 2^(Nat.log2 c) instead of 2 (every power of two below T0 is < c). gen9 starts at 2; the jump
saves about half of the tw steps and is optional.

**PLAIN (j >= 2)** (gen9 `upy_plain`). Let x be the smallest element of S. Then (x + 1)^j D >= N x^j (FEAS
with m := x). Either x is odd: the odd loop x = m | 1, +2, ... while (x + 1)^j D >= N x^j; or x is even, then
x = 2^b and P is odd: the loop T = 2, 4, ... while (T + 1)^j D >= N T^j, taking T >= m. Child of x:
STD (j - 1, P x, x + 1, D (x + 1)) for S \ {x}.

**CHILD filter** (gen9 `upy_cb`). A child for the part x is visited only if gcd(x, P) = 1, (x + 1) D < N x
(B4/B1 for the child) and gcd(E', P x) = 1 where E' := D (x + 1) / gcd(D (x + 1), N x) (B3 for the child).

**W bound** (gen9 `upy_W_sound`). Inv with card S = j ==> every x in S satisfies x <= W(j, D), where
W(1, D) = D and W(j, D) = W(j - 1, D (1 + (2^j - 1) D)).

**TD (bounded trial division; function `factor`)**. Input E >= 1 and an excluded prime `excl` with a power
y0 of it (STD states: excl = 0, y0 = 1). Fixed data: PL = the list of all primes below PB (ascending, no
duplicates), PRIM = their product, COFB = q^2 for q the least prime >= PB.
1. E0 := E with excl removed: E0 := E / gcd(E, y0), then while excl | E0: E0 := E0 / excl. (Only E0 | E and
   "excl does not divide E0" are used; the gcd is a shortcut.)
2. g := gcd(E0, PRIM); scan PL ascending while g != 1: if p | g then g := g / p, the prime p is "found",
   C := C with p divided out completely (C starts as E0).
3. nf := number of found primes + (1 if C > 1). r := the largest found prime, or (COF) r := C if
   1 < C < COFB, or 0.
Claims: (a) r = 0 or (r is prime, r | E, r != excl); (b) nf <= number of distinct primes dividing E other
than excl.
Proof. Every found p is in PL (prime, checked by decide as gen9 `upy_L_all`), p | g | E0 | E, and p != excl
because excl does not divide E0. Found primes are distinct (PL has no duplicates). C | E0, and C is coprime
to every found prime (divided out completely); so if C > 1 any prime of C is a prime of E different from the
found ones and from excl: (b). For COF: the scan finds EVERY prime of PL dividing E0 (invariant: g_initial =
g * product of found, g_initial squarefree), so C has no prime factor below PB; a number 1 < C < COFB with
no prime factor < sqrt(COFB) is prime (minFac C <= sqrt C).
Lean shortcut: instead of proving the scan invariant, re-check at the end `r | E`, `r != excl` and, for the
cofactor, `gcd(C, PRIM) = 1` (one more gcd); then (a) needs only "p in PL -> p prime" and "1 < C < COFB,
gcd(C, PRIM) = 1 -> C prime" (every prime below sqrt(COFB) divides PRIM: a decidable bounded statement).
For (b) one needs "C coprime to the found primes": re-check `C % p != 0` after stripping, or drop the
cofactor term (then nf = number of found primes; slightly weaker OM).

**OM (omega)**. Prune if nf > j. Proof: by B2 E | prod S. Each prime p | E divides some x_p in S
(`Prime.dvd_finsetProd_iff`); x_p is a prime power, so p is its only prime, so p -> x_p is injective; hence
E has at most card S = j distinct primes, but (b) gives at least nf > j.

**PV (pivot)** (gen9 `upy_pvn`, now allowed at every level). r prime, r | E. By B2 some y in S has r | y; y is
a prime power so y = r^e, e >= 1 (`upy_pp_dvd`); y >= m; y <= W(j, D). The pivot loop enumerates
y = r, r^2, ... while y <= W(j, D) and visits the child STD (j - 1, P y, m, D (y + 1)) (same m!) for S \ {y}
when y >= m (through the CHILD filter).

**PVD (deferred pivot)**. Same situation. Let y1 = r^e1 be any power of r with e1 >= 1 (policy: the first
power of r that is >= thr). Children: the exact children for y = r^e, e < e1, as in PV, and ONE child
DEF (j - 1, P, m, D, r, y1). Proof: the true y = r^e either has e < e1 (exact child, and it is <= W so the
loop reaches it before stopping) or e >= e1; then y = y1 * r^(e - e1), r | y1, and S' := S \ {y} satisfies
`DInv S' y P m D r y1` (Inv (insert y S') P 1 D is Inv S P m D weakened to m = 1; elements of S' are >= m).
If the loop stops because y > W(j, D) before reaching thr, PV's argument applies (no deferred child needed).

## 3. Rules for DEF states (j others, deferred y = y0 * r^i)

Write A := prod_{x in S} (1 + x), B := prod_{x in S} x. Invariant: A (1 + y) D = N B y.

**D-RATIO**. D < N (B1 for insert y S).

**D0 (j = 0)**. (1 + y) D = N y, so y (N - D) = D: survivor iff (N - D) | D, y := D / (N - D) >= y0,
gcd(y, P) = 1 and `ispow y r` (repeatedly divide by r while divisible; true iff the result is 1; with fuel
return true when fuel runs out). Only "y = y0 r^i with r | y0 ==> ispow y r = true" is needed.

**DFEAS**. Prune if (m + 1)^j (y0 + 1) D < N m^j y0. Proof: A m^j <= (m + 1)^j B as in FEAS, and
y (y0 + 1) >= y0 (y + 1) since y >= y0. Then
(m + 1)^j (y0 + 1) D * B (1 + y) >= A m^j (y0 + 1) (1 + y) D = m^j (y0 + 1) N B y >= m^j N y0 * B (1 + y);
cancel B (1 + y) > 0.

**V2 (P even)**. All j + 1 parts are odd: prune if 2^(j+1) * gcd(D, 2^4096) does not divide N (same proof as
V2 with insert y S).

**DPLAIN (j >= 1; used for j >= 2)**. x := the smallest element of S. Bound: (x + 1)^j (y0 + 1) D >= N x^j y0
(DFEAS with m := x). This is the gen9 loop test with (N, D) replaced by (N y0, D (y0 + 1)), so `upy_ol` /
`upy_tl` can be reused unchanged. x odd: odd loop from m | 1. x even: x = 2^b, needs P odd and r != 2 (x is
coprime to y, r | y). Child: DEF (j - 1, P x, x + 1, D (x + 1), r, y0) for S \ {x}.

**DCHILD filter**. gcd(x, P) = 1; r does not divide x (x in S is coprime to y and r | y); (x + 1) D < N x
(B4, always valid in DEF states because y remains); gcd(E', P x) = 1 as in CHILD (B3 for the child).

**DPV (pivot inside a DEF state)**. q prime, q != r, q | E (from TD with excl = r). By B2 q | B y; q does not
divide y (a power of r); so some x in S is a power of q; x >= m; x <= W(j + 1, D) (W bound for insert y S).
Loop x = q, q^2, ... <= W(j + 1, D); child DEF (j - 1, P x, m, D (x + 1), r, y0).

**OM (DEF)**. Prune if nf > j where nf counts primes of E other than r (TD with excl = r): each such prime
divides B (not y), and the injection argument of OM gives at most j of them.

**DTW (j = 2, P odd, r != 2)**. By B5 S = {z, T} with T = 2^b, z odd. By B4 z >= c and T >= c; mm := max(m, c).
From A (1 + y) D = N B y with A = (1 + z)(1 + T), B = z T:
(1 + T) / T = N z y / (D (1 + z)(1 + y)) >= N mm y0 / (D (1 + mm)(1 + y0)) (both z/(1+z) and y/(1+y)
increase). So with A' := N mm y0 - D (mm + 1)(y0 + 1) and B' := D (mm + 1)(y0 + 1): if A' > 0 then
T * A' <= B'. Rule (only when A' > 0, otherwise fall through to the other rules): loop T over powers of two
(from 2, or from 2^(log2 c)) while T * A' <= B'; child for T >= m: DEF (1, P T, m, D (1 + T), r, y0)
(through DCHILD, same m). Cross-multiplied proof: N z T y (1 + mm)(1 + y0) >= N mm y0 T (1 + z)(1 + y)
[z >= mm, y >= y0] and N z T y = (1 + z)(1 + T)(1 + y) D, so (1 + T) D (1 + mm)(1 + y0) >= N mm y0 T, i.e.
T * A' <= B'.

**D1 (j = 1)**. S = {x}: D (1 + x)(1 + y) = N x y, equivalently
  (I)  y * ((N - D) x - D) = D (1 + x)    and symmetrically    x * ((N - D) y - D) = D (1 + y).
x >= lo := max(m, c) (B4).
- Bound X: if y0 (N - D) > D then from (I) and y >= y0: y0 ((N - D) x - D) <= D (1 + x), i.e.
  x * (y0 (N - D) - D) <= D (1 + y0), so x <= X := D (1 + y0) / (y0 (N - D) - D). Prune if X < lo.
- **D1T** (P odd, r != 2, bound X available): by B5 x = 2^b. Loop T over powers of two (from 2, or from
  2^(log2 lo)) while T <= X; test each T >= lo.
- **D1X** (bound X available): let Eo := E with r removed (E / gcd(E, y0), then strip r). Eo | x
  (B2: E | x y, Eo | E, Eo coprime to r hence to y). Loop x = Eo * t for t = ceil(lo / Eo), ... while
  Eo * t <= X; test each. (Policy: used when the loop has at most D1K + 1 iterations.)
- test(x): den := (N - D) x - D > 0, den | D (1 + x), y := D (1 + x) / den, y >= y0, gcd(x, P) = 1,
  gcd(y, P x) = 1, ispow y r: survivor.
- **D1Y** (fallback, always available): y = y0 r^i and y <= W(2, D) = D (1 + 3 D) (W bound for {x, y}). Loop
  y = y0, y0 r, ... while y <= W(2, D); test: den := (N - D) y - D > 0, den | D (1 + y),
  x := D (1 + y) / den, x >= m, gcd(x, P) = 1, gcd(x, y) = 1: survivor.

## 4. Policy (free choices; no proofs needed)

    node(j, P, m, D):                      # STD
      j = 0: survivor iff D = N;  D >= N: refuted;  j = 1: L1
      FEAS; V2 (P even); j = 2 and P odd: TW
      c := D / (N - D) + 1;  Lp := (j c - m) / 2 if j c > m else 0     # proxy for the plain loop length
      if Lp > LPMIN:
          (r, nf) := TD(E, none);  OM: nf > j -> refuted
          if r != 0 and PVW * npow(r, m, thr) < Lp:  PVD on r with threshold thr   (thr := 2^TB * c^TP)
      PLAIN
    dnode(j, P, m, D, r, y0):              # DEF
      D >= N: refuted;  j = 0: D0;  DFEAS;  V2 (P even);  j = 1: D1
      j = 2, P odd, r != 2, A' > 0: DTW
      c, Lp as above
      if Lp > LPMIN:
          (q, nf) := TD(E, r);  OM: nf > j -> refuted
          if q != 0 and DPVW * npow(q, m, W(j + 1, D)) < Lp:  DPV on q
      DPLAIN
    D1: bound X available -> (P odd and r != 2: D1T) else (D1X if at most D1K + 1 multiples) else D1Y
    npow(r, lo, hi) := 2 + max(0, bitlen(hi) - bitlen(max(lo, r))) / (bitlen(r) - 1)   # bitlen = log2 + 1

Constants: see CFG at the top of policy.py (the reference).

## 5. Notes for the Lean builder

- Both checkers recurse on j; `chk (j+1)` needs `chk j` and `chkd j`; `chkd (j+1)` needs `chkd j`. One
  Nat.rec producing the pair works; every rule stays "function of the child checker(s) + soundness lemma".
- DInv is literally Inv on `insert y S` plus four side facts, so B1-B4, the W bound and GV are the gen9
  lemmas applied to `insert y S`.
- DPLAIN reuses the gen9 loops with arguments (N y0, D (y0 + 1)); DPV and DTW reuse `upy_pl` (powers up to a
  limit) with a DEF child.
- Loops need fuel; the longest loops observed are printed by policy.py ("longest loops") and listed in
  section 6. Return false on fuel exhaustion.
- TWJ (start jump), COF, OM and V2 are optional accelerations; see the ablation table.

## 6. Step totals, ablation, chunks

(filled in when the runs finish; see validation.txt)
