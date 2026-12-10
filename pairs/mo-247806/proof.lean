import OMAStatements.S_mo_247806

theorem OMA.solution : type_of% @OMA.S_mo_247806.main := by
  intro s hs
  set f : ℕ → ℂ := fun n => 1 / (n : ℂ) ^ s with hfdef
  have hsum : Summable f := Complex.summable_one_div_nat_cpow.mpr hs
  have hs0 : s ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hs; norm_num at hs
  let C : Set ℕ := {n | 1 < n ∧ ¬ n.Prime}
  let P : Set ℕ := {p | p.Prime}
  let Z : Set ℕ := {0, 1}
  have hsplit : ∀ n, f n = Z.indicator f n + C.indicator f n + P.indicator f n := by
    intro n
    by_cases hp : n.Prime
    · have h2 := hp.two_le
      have hZ : n ∉ Z := by simp [Z]; omega
      have hC : n ∉ C := by simp [C, hp]
      have hP : n ∈ P := hp
      simp [Set.indicator_of_notMem hZ, Set.indicator_of_notMem hC, Set.indicator_of_mem hP]
    · by_cases hn : 1 < n
      · have hZ : n ∉ Z := by simp [Z]; omega
        have hC : n ∈ C := ⟨hn, hp⟩
        have hP : n ∉ P := hp
        simp [Set.indicator_of_notMem hZ, Set.indicator_of_mem hC, Set.indicator_of_notMem hP]
      · have hZ : n ∈ Z := by simp [Z]; omega
        have hC : n ∉ C := fun h => hn h.1
        have hP : n ∉ P := hp
        simp [Set.indicator_of_mem hZ, Set.indicator_of_notMem hC, Set.indicator_of_notMem hP]
  have hZsum : ∑' n, Z.indicator f n = 1 := by
    rw [tsum_eq_sum (s := {0, 1})]
    · rw [Finset.sum_pair (by norm_num)]
      have h0 : Z.indicator f 0 = 0 := by
        rw [Set.indicator_of_mem (by simp [Z])]
        simp [hfdef, Complex.zero_cpow hs0]
      have h1 : Z.indicator f 1 = 1 := by
        rw [Set.indicator_of_mem (by simp [Z])]
        simp [hfdef]
      rw [h0, h1, zero_add]
    · intro b hb
      apply Set.indicator_of_notMem
      simpa [Z] using hb
  have hC : (∑' n : {n : ℕ // 1 < n ∧ ¬ n.Prime}, 1 / ((n : ℕ) : ℂ) ^ s) =
      ∑' n, C.indicator f n := tsum_subtype C f
  have hP : (∑' p : {p : ℕ // p.Prime}, 1 / ((p : ℕ) : ℂ) ^ s) = ∑' n, P.indicator f n :=
    tsum_subtype P f
  rw [hC, hP, zeta_eq_tsum_one_div_nat_cpow hs]
  calc 1 + ∑' n, C.indicator f n + ∑' n, P.indicator f n
      = ∑' n, Z.indicator f n + ∑' n, C.indicator f n + ∑' n, P.indicator f n := by rw [hZsum]
    _ = ∑' n, (Z.indicator f n + C.indicator f n + P.indicator f n) := by
        rw [← (hsum.indicator Z).tsum_add (hsum.indicator C),
          ← ((hsum.indicator Z).add (hsum.indicator C)).tsum_add (hsum.indicator P)]
    _ = ∑' n, f n := (tsum_congr hsplit).symm
