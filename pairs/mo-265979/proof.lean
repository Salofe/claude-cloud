import OMAStatements.S_mo_265979

/-!
Proof for mo-265979, by induction on `n`. For `n = 0` both sides are the Kronecker delta. For
`n + 1`, `(A^(n+1)) i j = ∑_v (A^n) i v * A v j`; a prefix of length `n + 1` is a prefix of length
`n` together with the last vertex `v` before `j`, so the sum over prefixes splits as a sum over `v`
of the length-`n` sums times `A v j`, which is the induction hypothesis.
-/

open OMA.S_mo_265979 in
theorem OMA.solution : type_of% @OMA.S_mo_265979.main := by
  intro V R _ _ _ A n i j
  induction n generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    show _ = ∑ p : PUnit, _
    simp [walkWeight]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    symm
    calc (∑ p : Prefixes V (n + 1), walkWeight A (n + 1) i j p)
        = ∑ p : Prefixes V n × V, walkWeight A n i p.2 p.1 * A p.2 j := rfl
      _ = ∑ v, ∑ q : Prefixes V n, walkWeight A n i v q * A v j := Fintype.sum_prod_type_right _
      _ = ∑ v, (A ^ n) i v * A v j := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [ih v, Finset.sum_mul]
