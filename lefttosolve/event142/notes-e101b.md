# Erdos101.erdos_101.R1.H2.R2.H1 (curve contains at most d lines)

Status: ACCEPTED by tools/check.sh (kernel accepted; axioms propext, Classical.choice, Quot.sound), check 94 s wall.
File: Erdos101.erdos_101.R1.H2.R2.H1.lean (copy of /root/oma/proofs/...). Written from scratch, Mathlib only.

Route A (generic line restriction):
- curve101_mem_line_iff: p in line[x,y] iff (y1-x1)(p0-x0) - (y0-x0)(p1-x1) = 0 (x != y).
- P with eval P F != 0 via MvPolynomial.funext.
- Slope m avoids a finite bad set: m*u_L = w_L (parallel) and, for L != L',
  l_L (w_L' - u_L' m) = l_L' (w_L - u_L m) (same meeting parameter). Each pair set is a subsingleton
  unless the coefficients vanish, which forces L = L' (curve101_forms_eq, curve101_line_eq: pure algebra).
- G = aeval (fun i => C(v i) X + C(P i)) F with v = ![1, m]; MvPolynomial.aeval_natDegree_le gives deg <= d;
  G(0) = F(P) != 0; t_L = -l_L / (w_L - u_L m) are distinct roots; Finset.card_le_card_of_injOn + card_roots'.
