# split2b notes (free slots on merged steps of 101 / 396 / 1052), 28 Nov ~21:30 UTC

Result: NO reduction delivered. No free slot in the territory passed the honesty bar at a value worth filing.

## Slot map (unsolved steps >= 9 pts; merged = local reductions/ or site tree, pending = open PRs with exact title)
- 101.R3.H2 (45): R1,R3 merged, R2 + R4..R8 pending -> full
- 101.R2.H1 (45): R1 merged, R2 pending (mattdorman), R3 ours -> full
- 101.R1.H1 (45): R1-R3 merged -> full
- 101.R1.H2 (45): R1 merged, R2/R3 ours -> full
- 101.R3.H1.R1.H1/H2 (22): no reductions, but parent 101.R3.H1 has two rival proof PRs pending (39078, 39478) -> worthless
- 101.R2.H1.R1.H1 (22): R1,R2 merged, R3,R4 pending -> full
- 101.R1.H2.R1.H1 (22): full (R3 ours). 101.R1.H2.R1.H2 (22): R1 merged, R2 saientropy, R3 DPS0340 -> full
- 101.R1.H1.R1.H1 (22): full
- 101.R1.H1.R1.H2.R1.H1 (11): FREE (all three). 101.R1.H1.R1.H2.R1.H2 (11): R1 pending, R2/R3 free
- 396.R1.H2 (37): R1 merged, R2 pending, R3 ours -> full. 396.R1.H2.R1.H2/H3 (12): full
- 1052.R2.H1, R2.H2, R1.H2 (39): full. R2.H2.R3.H1/H2, R2.H1.R1.H1/H2, R2.H2.R2.H1/H2, R1.H2.R1.H2, R2.H2.R1.H2/H3 (13-19): full
- 1052.R1.H2.R1.H1 (19): R1 merged, two pending PRs both titled R2 (40952 stubbi, 41024 alanaut24) -> R3 nominally free, but the loser of the R2 tie may re-file as R3
- 1052.R2.H2.R2.H1.R1.H1 (9): R1 (40165), R2 (41403) pending -> R3 free
- 1052.R2.H2.R2.H2.R1.H2 (9): R1 merged, R2 pending -> R3 free
- 1052.R1.H2.R1.H2.R1.H1 (9): R1 merged, R2 pending (43217) -> R3 free

## Considered and dropped
- 1052.R2.H2.R2.H1.R1.H1 R3 (steps 4 pts): planned H1 = p-adic balance (each p in S divides the left side exactly once, so p, r with p*r | 2^a+1 divide no 1+q and divide 2^a+1 exactly once). Rival pending R2 (41403) already builds these consequences (coprimality with 2^a+1, squarefreeness, 2-free parts dividing the other primes) into its H2, so our file would repeat their normalization. Dropped.
- 1052.R1.H2.R1.H1 R3 (19): needs a real lemma on non-admissible S. The quantitative bridge (all z >= ~530 k(k+3) forces admissibility) gives an H2 over a LARGER family than the target, so H2 would be stronger than the target. Merged R1 (adammcarter) already splits by the shape of S with deep case work; anything finiteness-like is a corollary of finite_card_primeFactors in 1052.R1 (lead's 21:20 rule). Dropped.
- 101.R1.H1.R1.H2.R1.H1/H2 (11, steps 5): baroque configuration statements (W, U, T sets) with no natural classical lemma that main would use essentially. Dropped.
- 1052 9-pt residue-family steps under R1.H2.R1.H2: inside the 1052.R1 subtree; the natural lemmas (prime-factor finiteness, omega bounds) are named theorems in 1052.R1 -> refused as farming.

## Process note
- Accidentally saw a few lines of the lemma section of rival PR 40165 while printing its def H (awk pattern too loose); nothing from it was used and no file was written.
- Fetched rival PR heads into /root/oma refs/prize/s2b40165 and refs/prize/s2b41403 (reading defs only).

## If someone resumes
- The territory is saturated: every merged step >= 12 pts has three reductions (merged or pending). Free slots remain only on 9-11 pt steps (4-5 pt sub-steps). A new reduction pays only if a fresh 22+ pt step appears (a newly merged reduction of a 45-pt step). Watch the site API for new steps instead of farming the 9-pt leaves.
