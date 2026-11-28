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
