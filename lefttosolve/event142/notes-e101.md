# Erdos101.erdos_101.R2.H1.R3.H1 (extraction lemma)

Status: ACCEPTED by tools/check.sh (check ~88 s wall), axioms propext/Classical.choice/Quot.sound.
File: proofs/Erdos101.erdos_101.R2.H1.R3.H1.lean (copy here).

Proof outline (eta0 = delta, N0 = 0, NonCollinearFor unused):
- extract101_finite: linesWithPointsFor 4 S is contained in the image of S x S under pair spans.
- extract101_exists_triple: each four-point line line[p,q] has a third point z of S (else L cap S is in {p,q},
  ncard <= 2 via Set.ncard_le_ncard + Set.ncard_pair).
- T = image of hfin.toFinset.attach under the chosen triple map; injective since line of first two = L.
- Two lines sharing two distinct points coincide: Mathlib affineSpan_pair_eq_of_mem_of_mem_of_ne. Gives ExplicitDisjoint.
- extract101_coeffs: generic lemma for any ExplicitDisjoint T with z = lineMap x y r, r != 0,1: rho via choice,
  a = 1 - rho, b = rho, d = b/a picked from the unique triple with the given two entries (dif + Classical.choose).
Pitfall: rw [hl] where hl : line[f L hL ...] = L fails (motive) when L occurs in f L hL; rewrite in the
  other direction on a fresh hypothesis instead.
