# w5: unitary perfect numbers with five prime factors (Erdos 1052)

## Status
- Deliverable A DONE: prebuilt/lemma-upe1052-five.lean compiles (lake env lean, ~12 s total, no errors).
  theorem OMA.Helpers.upe1052_five : ∀ n, IsUnitaryPerfect n → n.primeFactors.card = 5 → n = 87360.
- Method: generic fuel loop upe1052_lp k N D f (stops when (q+1)^k D < N q^k), four nested levels
  L5..L2 plus L1 solving the last part linearly; leaf rejects non-pairwise-coprime tuples (gcd).
  Total ~6000 loop iterations (python enum.py in /root/oma/.oma/scratch-w5); decide +kernel instant.
  Sorting of parts: Finset.image of p ^ fact p, orderEmbOfFin, Fin.prod_univ_five.
- Only pairwise coprimality is needed (no prime-power test): of 674 sorted solutions only
  (3,5,7,13,64) is pairwise coprime.

## If someone resumes
- Deliverable B waits for prebuilt/Erdos1052.erdos_1052.R3.H2.R1.H2.R1.lean (colleague).
- Deliverable B DONE (23:50 UTC): reductions/Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.lean and
  proofs/...H2.R1.H1.lean: lint ok, check.sh accepted for both (axioms propext/choice/Quot.sound;
  step check 111 s wall incl. module build), overlap_check OK (0%). Parent prebuilt file byte-identical
  to the one checked against. Copied to prebuilt/ with READY file (WAIT ...R3.H2.R1.H2.R1).
