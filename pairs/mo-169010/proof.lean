import OMAStatements.S_mo_169010

namespace OMA.Helpers
open OMA.S_mo_169010

theorem mdp169010_payoff {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ) (b : A) :
    payoff p b = p b := by
  unfold payoff
  simp

theorem mdp169010_le {A : Type} [Fintype A] (p : A → ℝ) (hp : IsPolicy p) (b : A) : p b ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun a _ => hp.1 a) (Finset.mem_univ b)

end OMA.Helpers

open OMA.S_mo_169010 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_169010.main := by
  intro A _ _ hcard
  have hind : ∀ b : A, IsPolicy (fun a => if a = b then (1 : ℝ) else 0) := fun b =>
    ⟨fun a => by dsimp only; split_ifs <;> norm_num, by simp⟩
  refine ⟨fun b => ⟨fun a => if a = b then 1 else 0, hind b, ?_, fun p hp => ?_⟩, ?_⟩
  · rw [mdp169010_payoff]; simp
  · rw [mdp169010_payoff, mdp169010_payoff]
    simp only [if_true]
    exact mdp169010_le p hp b
  · rintro ⟨p, hp, hopt⟩
    have h1 : ∀ b, 1 ≤ p b := fun b => by
      have := hopt b _ (hind b)
      rw [mdp169010_payoff, mdp169010_payoff] at this
      simpa using this
    have hsum : (Fintype.card A : ℝ) ≤ ∑ a, p a := by
      have := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h1 a)
      simpa using this
    rw [hp.2] at hsum
    have : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast hcard
    linarith
