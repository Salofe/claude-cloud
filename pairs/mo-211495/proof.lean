import OMAStatements.S_mo_211495

open Filter Set MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_211495.main := by
  intro f a b x₀ _ _ _ _ _ hx₀ _ G hG
  obtain ⟨hax, hxb⟩ := hx₀
  have hbx : 0 < b - x₀ := by linarith
  let p : ℕ → ℝ := fun N => x₀ + (b - x₀) / ((N : ℝ) + 2)
  have hp1 : ∀ N, x₀ < p N := by
    intro N
    have : 0 < (b - x₀) / ((N : ℝ) + 2) := div_pos hbx (by positivity)
    show x₀ < x₀ + (b - x₀) / ((N : ℝ) + 2)
    linarith
  have hp2 : ∀ N, p N < b := by
    intro N
    have h2 : (b - x₀) / ((N : ℝ) + 2) < b - x₀ := by
      rw [div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    show x₀ + (b - x₀) / ((N : ℝ) + 2) < b
    linarith
  have hev : ∀ x, ∀ᶠ N in atTop, x ≠ p N := by
    intro x
    by_cases hx : x ≤ x₀
    · exact Eventually.of_forall (fun N => by linarith [hp1 N])
    · push_neg at hx
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - x₀) / (x - x₀))
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hxx : 0 < x - x₀ := by linarith
      have h1 : b - x₀ < (x - x₀) * N₀ := by
        rw [div_lt_iff₀ hxx] at hN₀; linarith
      have h2 : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
      have h3 : (b - x₀) / ((N : ℝ) + 2) < x - x₀ := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      intro heq
      have : p N = x₀ + (b - x₀) / ((N : ℝ) + 2) := rfl
      linarith
  let H : (N : ℕ) → (Fin (2 * N + 1) → ℂ) → ℝ → ℝ :=
    fun N d x => if x = p N then G N d a + N + 1 else G N d x
  refine ⟨H, ?_, ?_, ?_⟩
  · intro x
    filter_upwards [hev x] with N hN d
    simp [H, hN]
  · intro x
    apply (hG x).congr'
    filter_upwards [hev x] with N hN
    simp [H, hN]
  · apply ENNReal.tendsto_nhds_top
    intro n
    filter_upwards [eventually_ge_atTop n] with N hN
    have hmem1 : p N ∈ Icc a b := ⟨by linarith [hp1 N], (hp2 N).le⟩
    have hmem2 : a ∈ Icc a b := ⟨le_rfl, by linarith⟩
    have hle := eVariationOn.edist_le (H N (OMA.S_mo_211495.data f N)) hmem1 hmem2
    have hne : a ≠ p N := ne_of_lt (by linarith [hp1 N])
    have hval : edist (H N (OMA.S_mo_211495.data f N) (p N)) (H N (OMA.S_mo_211495.data f N) a) =
        ENNReal.ofReal ((N : ℝ) + 1) := by
      simp only [H, if_pos rfl, if_neg hne]
      rw [edist_dist, Real.dist_eq]
      congr 1
      rw [abs_of_nonneg] <;> [ring; (ring_nf; positivity)]
    rw [hval] at hle
    refine lt_of_lt_of_le ?_ hle
    rw [← ENNReal.ofReal_natCast]
    have : (n : ℝ) ≤ N := by exact_mod_cast hN
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
