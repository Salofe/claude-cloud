import OMAStatements.S_mo_236100

open OMA.S_mo_236100

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236100.main) := by
  intro h
  have hd : ∀ s : ℝ, s > 0 → HasDerivAt (fun s : ℝ => s / 2 + 1) ((fun _ : ℝ => (1 : ℝ)) s / 2) s := by
    intro s _
    have := ((hasDerivAt_id s).div_const 2).add_const 1
    simpa using this
  obtain ⟨e⟩ := h (fun _ => 1) (fun s => s / 2 + 1) contDiffOn_const (fun _ _ => one_pos) hd
  have : Nontrivial invAlg := inferInstance
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum invAlg) := inferInstance
  have q := e.symm p
  induction q using Quotient.inductionOn with
  | h z =>
    have hz := z.2
    have h0 := Complex.normSq_nonneg (z.1 : ℂ)
    change Complex.normSq (z.1 : ℂ) / 2 + 1 = 0 at hz
    linarith
