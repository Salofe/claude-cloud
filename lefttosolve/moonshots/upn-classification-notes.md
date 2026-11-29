# Unitary perfect numbers with exactly k parts: pruning rules for the kernel search

Goal: certify in the Lean kernel that no unitary perfect number has exactly k unitary prime-power parts,
i.e. no pairwise coprime prime powers q_1 < ... < q_k (k >= 2) with prod (1 + q_i) = 2 * prod q_i.
Prototype before this work: seven/proto3.py (rules GV + TW): k=7 1,614 loop steps, k=8 36,324, k=9 did not
finish in 15 min (pure Python).

Result (Python, 29 Nov 2026):

| k  | rule set | total steps (all loops + trial divisions + estimates) | surviving candidates |
|----|----------|------------------------------------------------------|----------------------|
| 7  | FIX      | 276                                                  | none                 |
| 8  | FIX      | 2,008                                                | none                 |
| 9  | FIX      | **38,207**                                           | **none**             |
| 9  | ADA      | 43,011                                               | none                 |
| 10 | ADA      | 11,449,491 (pvw=3) / 13,548,029 (pvw=1)              | none                 |

So nine parts need ~38k steps (goal was <= 2M), with zero survivors (not even non-prime-power
candidates). Ten parts complete with ~11.4M steps and zero survivors; see the k=10 section for what that
means (beyond Wall 1988 if correct, needs independent review before any claim).

## State and invariant

Search over sorted parts. State (j, P, m, D, sv, a):
- j remaining parts, all >= m, pairwise coprime prime powers, coprime to P;
- invariant: prod_{remaining x} (1 + x) * D = N * prod_{remaining x} x with N = 2P;
- a = exponent of the power of two if it has been chosen (a < 0 / None otherwise);
- sv = sum of v2(1 + q) over the chosen ODD parts.
Root: (k, 1, 2, 1, 0, none). Choosing x as next part: (j-1, P x, x+1, D (x+1), sv + v2(x+1) or a := v2(x)).
PV (below) chooses a part out of order: the child keeps m (remaining parts are still all >= m). Every rule
below uses only the invariant, coprimality, "remaining parts >= m" and (for the plain loop) "the next part is
the smallest remaining", so it is valid for PV children too.

Notation: E = D / gcd(D, N), F = N / gcd(D, N) (coprime). E_odd = odd part of E. J = number of remaining
odd parts (= j if a chosen, j - 1 otherwise).

Basic fact (E-divisibility): E divides prod of remaining parts. Proof: prod(1+x) E = F prod x and
gcd(E, F) = 1. Hence E_odd divides the product of the remaining ODD parts (it is coprime to a power of 2).

## Rules (all sound; kernel-cheap: gcd, mod, div, pow, comparisons)

SORT (plain loop bound, from the prototype): next part x (smallest remaining) satisfies
(1 + 1/x)^j >= N/D, i.e. (x+1)^j D >= N x^j; skip x with gcd(x, P) > 1 or (x+1) D >= N x (with more parts
left the remaining ratio must stay > 1).

EV (exactly one even part, a power of two). If all k >= 2 parts were odd, 2^k | prod(1+q) but
v2(2 prod q) = 1. Two even parts are not coprime. So exactly one part is 2^a, a >= 1. The search loops odd
x with step 2 and, while the 2-part is not chosen, separately loops T = 2^b as the next part.

V2 (2-adic count). v2 of both sides: sum over odd parts of v2(1+q) = 1 + a (1 + 2^a is odd).
Each odd part contributes >= 1. Consequences used:
- a not chosen, J odd parts left: a >= sv + J - 1, so the 2-part T >= Ta := 2^(sv + J - 1). In the odd loop
  (x is the smallest remaining, T > x) the 2-part factor is <= 1 + 1/max(x, Ta), so the loop condition becomes
  (x+1)^(j-1) (f+1) D >= N x^(j-1) f with f = max(x, Ta). The T loop starts at max(2^(sv+J-1), 2, m).
- a chosen: r := a + 1 - sv must be >= J (else prune); a candidate odd x needs v2(x+1) <= r - (J-1).
- last part odd: v2(x+1) = a + 1 - sv exactly; last part the 2-part: T = 2^(sv-1) exactly (no loop).

GV (prototype): gcd(E', P') = 1 for the child state (E' divides the remaining product, coprime to P').

TW (prototype, sharpened = "twe"): a not chosen and j = 2: one odd z and T = 2^b remain, b >= sv (V2), so
loop T over powers of two >= max(2^sv, m) and solve z = D(1+T) / ((N-D)T - D) (exact division, z >= m, odd,
coprime to P, v2(z+1) = b + 1 - sv). New: (i) start at the first power of two T > D/(N-D) (smaller T give a
non-positive denominator; one Nat.log2 or a doubling loop: 1,261 doublings in total for k=9); (ii) z >= mm :=
max(m, floor(D/(N-D)) + 1, E_odd) since E_odd | z; as z decreases in T, stop when T (N mm - D(mm+1)) >
D (mm+1). (ii) cuts the TW steps for k=9 from 29,864 to 4,669.

OM (omega bound). Trial-divide E_odd by d = 3, 5 and then d = 30i + {7,11,13,17,19,23,29,31} up to a bound,
dividing each found d out completely; Sp = divisors found (each is prime: all smaller primes were removed),
C = the cofactor. omega_lb = |Sp| + [C > 1] <= number of distinct primes of E_odd. Each prime of E_odd is the
prime of a distinct remaining odd part (prime powers have one prime), so prune if omega_lb > J. If the
division loop stopped because d^2 > C then C is 1 or a prime and is "known" too.

PV (pivot on a known prime r of E_odd). Some remaining odd part y is a power of r with v_r(y) >= v_r(E_odd)
(only y carries r). Branch over y = r^e, e >= v_r(E_odd), y >= m, y <= W(j, D), with y removed from the
remaining list (child keeps m). Children are filtered by the usual (y+1) D < N y, gcd(y, P) = 1, V2 bound,
GV, and a feasibility test: the j-1 others are all >= m, so (1+1/m)^(J-1) (1 + 1/f) >= N'/D' with
f = max(m, 2^(sv' + J - 2)) if a is not chosen, (1+1/m)^(j-1) >= N'/D' otherwise. We pivot on the largest
known prime.
Bound W (every remaining part is <= W): B_0 = D, B_{i+1} = B_i (1 + (2^(j-i) - 1) B_i), W = B_{j-1}.
Proof: with sorted remaining x_1 < ... < x_j, D_i = D prod_{t<=i}(1+x_t), N_i = N prod_{t<=i} x_t. For i < j
the remaining ratio N_i/D_i > 1, so N_i - D_i >= 1 and N_i/D_i >= 1 + 1/D_i. x_{i+1} is the smallest of
n = j - i parts: (1 + 1/x_{i+1})^n >= 1 + 1/D_i. By convexity (1+t)^n <= 1 + (2^n - 1) t on [0,1], so
x_{i+1} <= (2^n - 1) D_i, and D_{i+1} = D_i (1 + x_{i+1}) <= B_{i+1} by induction. The last part
x_j <= D_{j-1} <= B_{j-1}. (Doubly exponential, but PV only walks powers of r: log_r W steps.)

Rule sets:
- FIX (recommended for k <= 9, simplest to formalize): SORT + EV + V2 + GV + TW(twe) everywhere; OM + PV only
  at nodes with exactly J = 2 odd parts left (a chosen or not, except j = 2 with a unchosen, which is TW),
  trial division by the wheel up to 100 (28 trial divisors at most). No estimates, no tuning.
- ADA (needed for k = 10): OM + PV at every node with j >= 2 except TW nodes; trial-division budget
  0.3 L + 20 where L = number of plain-loop iterations (estimated by doubling + bisection on the loop
  condition, counted as 'est' steps); pivot only when 3 * (number of powers of r up to W) < L.
  (Any heuristic choice is sound; only the rules themselves need proofs.)

## Step counts per level (keys: 'j' plain odd loop with j parts left, 'jT' 2-part-as-next loop,
'jPV' pivot enumeration, '2tw' TW loop, '1' last part, 'td' trial divisions, 'est' loop-length estimates)

k=7 FIX: total 276: {'2tw': 84, '3': 103, '3PV': 19, '3T': 4, '4': 24, '4T': 5, '5': 15, '5T': 5, '6': 9, '6T': 3, '7': 4, '7T': 1}
k=8 FIX: total 2,008: {'2tw': 586, '3': 756, '3PV': 323, '3T': 7, '4': 176, '4T': 12, '5': 49, '5T': 9, '6': 26,
  '6T': 8, '7': 13, '7T': 4, '8': 5, '8T': 1, 'td': 33}
k=9 FIX: total 38,207: {'1': 202, '2': 1059, '2PV': 1816, '2tw': 4355, '3': 2857, '3PV': 11534, '3T': 12,
  '4': 6307, '4T': 45, '5': 274, '5T': 18, '6': 78, '6T': 14, '7': 41, '7T': 11, '8': 18, '8T': 5, '9': 6,
  '9T': 1, 'td': 9554}; pivots: 700 at j=3, 105 at j=2; OM prunes: 74 (j=3), 47 (j=2). Zero solutions.
k=9 ADA: total 43,011 (est 5,166, td 6,398).
k=10 ADA (tdf 0.3, pvw 3): total 11,449,491: {'1': 30017, '2': 363826, '2PV': 6008, '2tw': 885516,
  '3': 5672543, '3PV': 515068, '3T': 10791, '4': 66892, '4PV': 18650, '4T': 400, '5': 3631, '5PV': 205,
  '5T': 72, '6': 405, ..., 'est': 335627, 'td': 3539555}; zero solutions. FIX does not finish k=10 in 500 s.
Progression for k=9 while developing: hybrid EV+V2+GV 20.5M; + OM/G by primes <= 1000: 1.3M; + PV: 62k;
+ twe + wheel: 44k; FIX policy: 38k.

## Validation

- k <= 6: identical prime-power solution sets to a truly plain sorted brute force (brute.py: only the loop
  bound, gcd and ratio room): k=2 [2,3]; k=3 [2,5,9],[3,4,5]; k=5 [3,5,7,13,64]; k=4,6 none.
- k = 7, 8: GV+TW prototype finds none; new rules find none (the plain coprime-integer solution
  [3,5,7,13,67,1741,8704] of k=7 is not a prime-power solution: 8704 = 2^9 * 17, excluded by EV).
- Guided runs (only follow branches whose chosen parts are a subset of a known UPN) find the k=12 UPN
  2^18 3 5^4 7 11 13 19 37 79 109 157 313 and 87360 under FIX and ADA.
- Planted states (planted.py): random pairwise coprime prime-power sets R (one power of two, 2-6 parts)
  planted as the remaining parts of a synthetic state P0 = odd, D0 = 2 P0 prod R / prod(1+R); the search from
  that state must find R. 300/300 found for ADA (64 capped at 1e5 steps, 172 rejected samples) and 300/300
  for the independent implementation. Mutation check: four deliberately unsound variants (OM with J-1,
  PV starting one power too high, TW with z >= E_odd + 2, V2 with r >= j+1) lose 13-70% of planted sets, so
  the test is sensitive.
- Independent re-implementation indep.py (separately written, different pivot heuristic, plain odd-d trial
  division): k <= 9 same results (k=9: 3.29M work units, none); k=10: none (882.9M work units).

## Ten parts

ADA completes k = 10 (one even part 2^a, nine odd parts) with ~11.4M steps and no solution. Wall (1988)
showed a new unitary perfect number has at least nine odd prime-power components (k >= 10); if this search
is correct it pushes that to k >= 11 (ten odd components). Status: Python only, two implementations
(hyb7.py, indep.py). Before claiming anything, check the literature for later results (we did not search
beyond Wall), get the Lean certificate through the official checker, and have two skeptical reviewers read
the rule proofs above. For Lean, 11.4M steps is about 10-20 min at 10-20k steps/s if every step cost a loop
iteration; trial divisions and estimates are cheaper. Split by the first five parts if needed: the subtree
[3,5,7,13,67] dominates (roughly 2/3 of the work), then [3,5,7,13,73].

## Kernel notes

- All tests are Nat: gcd, %, /, ^, comparisons, v2 via repeated halving (or Nat.log2 of x &&& -x style).
- Trial division in FIX is a fixed list of 28 divisors (3, 5, wheel to 100), only at J = 2 nodes.
- W(j, D) is computed by j-1 multiplications; PV loops y := y * r while y <= W.
- Soundness lemmas needed: E | prod remaining; prime powers have one prime (for OM and PV); 2-adic count;
  convexity bound (1+t)^n <= 1 + (2^n - 1) t; monotonicity of z(T) in TW.

## How to reproduce

    cd /tmp/claude-0/-home-user-claude-cloud/4f778c91-3c22-566e-a5d1-dc6957726f84/scratchpad/seven/nine
    nice -n 15 python3 report.py          # validations + k=7,8,9 (seconds); --k10 adds k=10 ADA (~1-4 min)
    nice -n 15 python3 hyb7.py 9 "{'pv':1,'om':1,'twe':1,'wheel':1,'fixed':{2:100}}"
    nice -n 15 python3 hyb7.py 10 "{'pv':1,'om':1,'twe':1,'wheel':1,'tdf':0.3,'pvw':3}"
    nice -n 15 python3 planted.py hyb7 "{'pv':1,'om':1,'twe':1,'wheel':1,'tdf':0.3,'pvw':3}" 300 1 100000
    nice -n 15 python3 indep.py 9 2000 4
(scratchpad is ephemeral: copies of hyb7.py, indep.py, brute.py, planted.py, report.py are in
lefttosolve/moonshots/upn-classification/.)

## If someone resumes

- k=9: implement FIX in Lean (template: lefttosolve/oeis-a072872.lean style checker with a soundness lemma
  per rule). Expect ~40k loop steps: seconds in the kernel.
- k=10: ADA works but the estimate/budget heuristics make the Lean checker more complex. Ideas not yet tried:
  a fixed policy that works for k=10 (trial division at J = 2 and 3 with larger budgets only where the plain
  loop bound is large); better bound than W for PV children (most k=10 work is level-3 loops inside PV
  children that pulled a huge power such as 17^8, 17^24, which barely change the ratio and repeat nearly the
  same subtree); exact 3-adic/5-adic bookkeeping (idea (e)) was not needed for k <= 9.
- indep.py k=10 cross-check FINISHED: 882,940,514 work units (its heuristics are poor), no solution
  (upn-classification/indep10.txt). So two separately written searches agree: no k=10 solution.
- k=10 ADA parameter sweep (total steps): pvw 1: 13.55M, pvw 2: 12.53M, pvw 3: 11.45M, pvw 5: 11.40M,
  pvw 10: 12.19M; restricting PV to j <= 3: 102M (PV at j = 4 matters).

## Lean status (29 Nov 2026, gen9)

- k = 8 and k = 9 are kernel-checked: upn-classification/gen9/core.lean (helpers upy_*), proof files
  event142/prebuilt/<rid>.H1.lean for the eight NINE-reductions (all accepted by check.sh, 123-135 s each
  including the module build). Theorems: upy_eight, upy_nine (no unitary perfect number has exactly 8 / 9
  distinct prime factors), from upy_chk k 1 2 1 = true by decide +kernel.
- Rule set used (simpler than FIX, every rule proved): node feasibility (m+1)^j D >= N m^j; sorted loop on the
  smallest remaining part (odd loop step 2, power-of-two loop); GV on every child; TW at j = 2 with P odd
  (T doubling from 2, stop when T (N mm - D(mm+1)) > D(mm+1), mm = max(m, D/(N-D)+1); no E_odd); PV only at
  J = 2 nodes on the largest prime of the list 2..97 dividing E, or on the cofactor if it is < 9604 and passes
  a runtime trial-division primality test; bound W as in the notes; no V2, no OM.
- Python mirror gen9/final.py: k=8 19,526 steps, k=9 235,554 steps, zero survivors; k=2,3,5 recover
  [2,3], [3,4,5], [2,5,9], [3,5,7,13,64]. Kernel: decide of upy_chk 9 takes about 25 s (~9.4k model steps/s).
- k = 10 NOT done in Lean. The gen9 rule set does not finish k = 10 in Python (> 25 min, so > 1e9 steps;
  pivoting at every node is worse). ADA (11.4M hyb7 steps) would need V2, OM and the estimate policy in Lean
  and at ~9k steps/s would take ~20 min of kernel time, too close to the 25 min budget. Profile of ADA k=10
  (gen9/hyb7i.py): almost all work sits under [3,5,7,13,67] (and [3,5,7,13,73]) in j=4 subtrees after a
  pivot pulled a huge prime power y (ratio change ~1e-90); each such subtree repeats ~0.5M steps. A
  batched pivot (treat y as unknown in [r^e0, W], search the other parts against a ratio interval) is the
  most promising next idea.
