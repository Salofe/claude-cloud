# Part B (relabelling) notes

Theorem `exists_preorder` (type exactly as in Interface.lean). File: PartB.lean.

Structure:
- `ms9B_ins p q`: new pattern after inserting a first child of position q; `ms9B_F` gives its parent formula.
- Kernel facts (`ms9B_chkL n (gen n)` for n = 0..8): every pattern has parentOf p k < k, `ms9B_ins p q`
  is in gen (n+1) (Bool test `ms9B_isPat`) and its parentOf agrees with `ms9B_F`.
  The old single `ms9B_chk_all` needed > 13 GB; now split: levels 0..6 one theorem each, level 7 in
  chunks of 150 patterns, level 8 in chunks of 200 (take/drop of gen n, glued by `ms9B_step`).
  One level-8 chunk measured at 2.9 GB peak RSS, ~17 s.
- `ms9B_build`: induction over nodes sorted by decreasing nu (Tuple.sort), building pattern + positions.
- `exists_preorder`: sorts by -nu, builds, inverts the position map with Equiv.ofBijective.

Status: see bottom.
