# e643 notes
- reductions/Erdos643.erdos_643.parts.ii.R3.lean: H1 star lower bound, H2 asymptotic upper bound, exactly as specified (no changes). check.sh accepted (~90 s).
- proofs/Erdos643.erdos_643.parts.ii.R3.H1.lean: star family = image (insert v) of (univ.erase v).powersetCard (t-1); card via card_image_of_injOn. check.sh accepted.
- Pitfall: do not use `classical` before rewriting mem_filter on extremalNumber's filter (instance mismatch); `simp only [Finset.mem_filter]` works.
- Both files written from scratch; no rival proof files read.
