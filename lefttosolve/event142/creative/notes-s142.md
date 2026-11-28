# s142 notes (creative reductions in the Erdos 142 tree)

## Slot map 21:25 UTC (steps >= 11 pts, unsolved, with a free slot; prefix Erdos142.erdos_142.variants.lower)
| step | pts | taken slots (merged / open PR) | free |
|---|---|---|---|
| R2.H1.R1.H2.R3.H1 | 11 | R1 (DPS0340 #41665) | R2, R3 |
| R1.H2.R3.H1.R2.H1 | 11 | R1 (DPS0340 #41577) | R2, R3 |
| R1.H2.R2.H1.R3.H1 | 11 | R1 (DPS0340 #43439) | R2, R3 |
| R1.H2.R2.H1.R3.H2 | 11 | R1 (DPS0340 #41541) | R2, R3 |
| R2.H1.R2.H3 | 15 | R1 (#40854), R2 (#40898) | R3 |
| R1.H2.R2.H1.R2.H1 | 11 | R1, R2 | R3 |
| R1.H2.R1.H1.R3.H1 | 11 | R1 (#43517) | R2, R3 |
| R1.H2.R1.H1.R2.H1 | 11 | R1 (#41140) | R2, R3 |
| R1.H2.R1.H1.R2.H2 | 11 | R1 (#40421) | R2, R3 |
Dropped: R2.H1.R3.H2 (all 3 slots pending, DPS0340), R2.H1.R2.H1 (many proof PRs), R1.H2.R1.H1.R3.H2 (proof PR #42664),
all 22/45-pt steps (slots full).
Gate note: R2 module (root reduction) names subadditivity maxCard_add_le, monotonicity, littleO_of_powers_of_four, so the
sparse-scale idea is dead in the whole R2 subtree.

## 1. R2.H1.R1.H2.R3.H1.R2 (target 11 pts) -- reduction ACCEPTED 21:27 UTC, EMPTY marker (parent R2.H1.R1.H2.R3 merged)
- H1: lifting lemma: nonzero-step k-AP of residues mod p of S subset [1,N], p > 2N, gives a positive-step AP of S in Z.
- H2: same counting threshold (N=4^(2^m), N < 2^m |A| (m+1)^2) for A in Z/p, every prime p in (2N, 4N].
- Not stronger: Z/p and interval versions are equivalent up to a factor 4 in density; both open for k >= 4 at this threshold.
- Gate (b): ancestors R2.H1.R1.H2.R3 (condensation), R2.H1.R1 (blocks), R2 (maxCard lemmas): no cyclic/ZMod lemma. (pmcao's
  R2.H1.R3 has a cyclic embedding lemma but is NOT an ancestor.)
- H1 proof: in progress.
- H1 proof proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R3.H1.R2.H1.lean ACCEPTED 21:30, EMPTY marker. Reduction was filed
  as #43705 (21:29:47), ahead of DPS0340's rival R2 #43799 (21:34:44).

## 2. R2.H1.R2.H3.R3 (target 15) -- reduction ACCEPTED but SLOT LOST (DPS0340 #43651 filed while check.sh ran); NOT delivered.
- H1: block-colouring transfer Z/p -> [1,N] (colour 4 f(v%N+1) + v/N, 2N < p <= 4N); H2: Z/p colourings with 4 Q_j colours.
- Files kept only in /root/oma/reductions and /root/oma/proofs (H1 proof template reused below).

## 3. R1.H2.R2.H1.R3.H1.R2 (target 11) -- ACCEPTED but SLOT LOST (mushfique-dgist #43820 R2, DPS0340 #43923 R3); NOT delivered.

## 4. R1.H2.R2.H1.R3.H2.R3 (target 11) -- reduction ACCEPTED 21:42, EMPTY marker; H1 proof ACCEPTED 21:46, EMPTY marker.
- H1: block-colouring transfer (same statement as #2): a monochromatic nonzero-step k-AP of the colouring
  x -> 4 f(v%N+1) + v/N of Z/p (v = x.val, 2N < p <= 4N) gives a monochromatic positive-step k-AP of f in [1,N].
- H2: for k >= 5, constants C, A: every colouring of Z/p with 4q colours, p prime in (2N, 4N], N = ceil(exp(C log^A q)),
  has a monochromatic nonzero-step k-AP (quasipolynomial vdW in Z/p).
- Not stronger: Z/p and interval versions are equivalent up to factor 4 in colours and N, absorbed by quasipolynomial form.
- Gate (b): ancestors R1.H2.R2.H1.R3 (pmcao: palette/ramsey lemmas), R1.H2.R2, R1: no cyclic lemma.
- RACE: Narden91 filed R1.H2.R2.H1.R3.H2.R3 #44058 at 21:46:33 (4 min after our marker); ours may or may not be earlier.

## 5. R1.H2.R1.H1.R2.H2.R2 (target 11) -- reduction ACCEPTED 21:50, EMPTY marker; H1 proof ACCEPTED 21:53, EMPTY marker.
- H1: composition of progressions (outer a+(i-1)q in [1,N], inner a2+(i-1)q2 in [1,M] => composed progression in [1,N] and its
  relative set in S has the size of the inner relative set in U).
- H2: for k >= 6, the milder increment p' <= 7p/10 (same shape, own constants). main iterates twice: (7/10)^2 <= 1/2, losses
  D sqrt p + D sqrt p' <= 2 D sqrt p; one step suffices if p' <= p/2 already (T chosen 2|T|, L chosen |L| + D).
- Not stronger: H2 follows from the step at once (p/2 <= 7p/10).
- Gate (b): ancestors R1.H2.R1.H1.R2 (summable_four_pow_*, sqrt_budget), R1.H2.R1 (progression_preimage_free, eliminate_descent,
  budget lemmas), R1: no composition lemma. AP-freeness of the relative set is proved inside main (own lemma rel_free), not in H1.
- RACE: DPS0340 filed R1.H2.R1.H1.R2.H2.R2 #44198 at 21:53:00 (2 min after our marker).

## Saturation (21:55 UTC)
All other steps >= 11 pts have all three slots taken (DPS0340 sweeps R3 slots within minutes), except R1.H2.R1.H1.R3.H1
(polynomial-correlation structure step, no honest lemma found quickly) and R1.H2.R1.H1.R2.H2.R3 (same target as #5).
The same two-step-increment trick would fit R1.H2.R2.H1.R2.H1 (p'+1/2 <= p iterated twice) but its slots filled at 21:40.

## If someone resumes
- Lean sources: /root/oma/reductions/*.R2.H1.R2.H3.R3.lean, *.R1.H2.R2.H1.R3.H1.R2.lean (lost slots, reusable templates);
  helpers e142cyc_gap / e142cyc_lift / e142cyc_orient (Z/p lift) and e142comp_* (composition) in the delivered H1 proofs.
- Pitfall: in a Prop like  forall i < 4, g (a + (i : ZMod p) * d)  Lean types i as ZMod p; write  forall i : Nat, i < 4 -> .
- Pitfall: omega fails on  v / N  atoms from ZMod.val terms; generalize them first.
