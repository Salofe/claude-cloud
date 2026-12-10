import OMAStatements.S_mo_380203

namespace OMA.Helpers
open OMA.S_mo_380203

variable {I K V : Type*} [DecidableEq I] [Field K] [AddCommGroup V] [Module K V]

def chev380203L (g : I → V →ₗ[K] V) : List I → V →ₗ[K] V
  | [] => LinearMap.id
  | j :: t => g j ∘ₗ chev380203L g t

theorem chev380203_word_eq (g : I → V →ₗ[K] V) (x : V) (l : List I) :
    word g x l = chev380203L g l x := by
  induction l with
  | nil => rfl
  | cons j t ih => simp [word, chev380203L, ih]

theorem chev380203_word_append (g : I → V →ₗ[K] V) (x : V) (l : List I) (i : I) :
    word g x (l ++ [i]) = word g (g i x) l := by
  induction l with
  | nil => rfl
  | cons j t ih => simp [word, ih]

theorem chev380203_h (A : I → I → K) (lam : I → K) (f h : I → V →ₗ[K] V) (v : V)
    (hh : ∀ i, h i v = lam i • v)
    (hhf : ∀ i j x, h i (f j x) = f j (h i x) - A i j • f j x) (i : I) (t : List I) :
    h i (word f v t) = wt A lam i t • word f v t := by
  induction t with
  | nil => simp [word, wt, hh]
  | cons j t ih =>
    simp only [word, wt]
    rw [hhf, ih, map_smul, sub_smul]

theorem chev380203_step (A : I → I → K) (lam : I → K) (e f h : I → V →ₗ[K] V) (v : V)
    (he : ∀ i, e i v = 0) (hh : ∀ i, h i v = lam i • v)
    (hef : ∀ i j x, e i (f j x) = f j (e i x) + (if i = j then h i x else 0))
    (hhf : ∀ i j x, h i (f j x) = f j (h i x) - A i j • f j x) (i : I) :
    ∀ (q : List I) (Λ : V →ₗ[K] V) (k : List I → K),
      (∀ q' : List I, (q' : Multiset I) + {i} = q → Λ (word f v q') = k q' • v) →
      Λ (e i (word f v q)) = contract A lam i k q • v := by
  intro q
  induction q with
  | nil =>
    intro Λ k _
    simp [word, contract, he]
  | cons j t ih =>
    intro Λ k hk
    simp only [word, contract]
    rw [hef, map_add, add_smul]
    congr 1
    · have h1 := ih (Λ ∘ₗ f j) (fun s => k (j :: s)) (fun s hs => by
        have h2 := hk (j :: s) (by
          rw [← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.cons_add, hs])
        exact h2)
      simpa using h1
    · by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, chev380203_h A lam f h v hh hhf, map_smul,
          hk t (by rw [← Multiset.cons_coe, ← Multiset.singleton_add, add_comm]), smul_smul]
      · rw [if_neg hij, if_neg hij, map_zero, zero_smul]

end OMA.Helpers

open OMA.S_mo_380203 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_380203.main := by
  intro I K V _ _ _ _ A lam e f h v he hh hef hhf p q hc
  have hm : (p : Multiset I) = q := Multiset.ext.mpr (fun a => by simpa using hc a)
  have key : ∀ r q : List I, (r : Multiset I) = q →
      word e (word f v q) r.reverse = coeff A lam r q • v := by
    intro r
    induction r with
    | nil =>
      intro q hq
      have hq0 : q = [] := by
        have : (q : Multiset I) = 0 := hq.symm
        simpa using this
      subst hq0
      simp [word, coeff]
    | cons i r0 ih =>
      intro q hq
      rw [List.reverse_cons, chev380203_word_append, chev380203_word_eq]
      simp only [coeff]
      apply chev380203_step A lam e f h v he hh hef hhf i q
      intro q' hq'
      rw [← chev380203_word_eq]
      apply ih
      rw [← Multiset.cons_coe] at hq
      rw [← hq, ← Multiset.singleton_add, add_comm] at hq'
      exact (add_left_cancel hq').symm
  have := key p.reverse q (by simpa using hm)
  simpa using this
