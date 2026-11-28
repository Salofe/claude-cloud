# csplit notes (creative reductions)

## 1. Erdos1052.erdos_1052.R1.H2.R3 (target 39 pts, steps ~19 each) -- reduction ACCEPTED (check.sh), READY marker written 20:58 UTC
- H1: for every k, finitely many unitary perfect n with at most k distinct prime factors (Subbarao-Warren type finiteness).
- H2 (open core): unitary perfect n with non-squarefree odd part have bounded omega(n).
- main: finite set for K, A = sup of padicValNat 2 over it. H2 follows from the step since omega(n) <= v2(n)+2.
- H1 proof: reuse our R3.H1 machinery (upn1052_* lemmas, our file Erdos1052.erdos_1052.R3.H1.lean).
- H1 proof proofs/Erdos1052.erdos_1052.R1.H2.R3.H1.lean ACCEPTED (check.sh), delivered with EMPTY READY marker. Built from our R3.H1 file (helpers renamed upw1052_*, main bound changed from v2+2 to k).
