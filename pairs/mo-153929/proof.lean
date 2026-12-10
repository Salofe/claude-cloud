import OMAStatements.S_mo_153929

open OMA.S_mo_153929 in
theorem OMA.solution : type_of% @OMA.S_mo_153929.main := by
  intro e B C _ _ j k hdisj hk ⟨f, hf0, hfm, hfj⟩
  set N : ℕ := e.sup id + 1
  have hN : N ∉ e := by
    intro h
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega
  let p : P := ⟨{((N, 0), true)}, fun i a b ha hb => by
    simp only [Finset.mem_singleton, Prod.mk.injEq] at ha hb
    rw [ha.2, hb.2]⟩
  let q : P := ⟨{((N, 0), false)}, fun i a b ha hb => by
    simp only [Finset.mem_singleton, Prod.mk.injEq] at ha hb
    rw [ha.2, hb.2]⟩
  have hinc : ¬ ∃ r : P, p.val ⊆ r.val ∧ q.val ⊆ r.val := by
    rintro ⟨r, hpr, hqr⟩
    have h1 : ((N, 0), true) ∈ r.val := hpr (Finset.mem_singleton_self _)
    have h2 : ((N, 0), false) ∈ r.val := hqr (Finset.mem_singleton_self _)
    exact Bool.noConfusion (r.property _ _ _ h1 h2)
  have hres : restrict e p = restrict e q := by
    apply Subtype.ext
    apply Subtype.ext
    simp only [restrict, p, q]
    rw [Finset.filter_singleton, Finset.filter_singleton, if_neg hN, if_neg hN]
  have hd := hdisj p q hinc
  have hmeet : j p ⊓ j q = ⊥ := disjoint_iff.mp hd
  have := hfm (j p) (j q)
  rw [hmeet, hf0, hfj, hfj, hres, inf_idem] at this
  exact hk _ this.symm
