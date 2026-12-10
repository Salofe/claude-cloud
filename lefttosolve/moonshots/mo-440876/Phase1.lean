import Mathlib

/-!
# Elements of a free product of copies of C₂ as products of pairwise non-conjugate involutions

Source: https://mathoverflow.net/questions/440876
Credit: Sudharsan Rajendiran

MathOverflow question 440876: let `G` be a free product of finitely many copies of `C₂`. Is it
true that every `g ∈ G` can be written as `g = s₁ ⋯ sₘ` where each `sᵢ` has order `2` and, for
`i ≠ j`, the terms `sᵢ` and `sⱼ` lie in distinct conjugacy classes of the subgroup
`⟨s₁, …, sₘ⟩ ⊆ G`? The asker believes the answer is positive; we state the positive answer.

Conventions: `G` is `Monoid.CoprodI` of `n` copies of `Multiplicative (ZMod 2)` (every group
isomorphic to such a free product inherits the property). The factorisation is a list `l` with
product `g`; conjugacy of `sᵢ` and `sⱼ` in `H = ⟨s₁, …, sₘ⟩` means `h sᵢ h⁻¹ = sⱼ` for some
`h ∈ H`. The empty product (`m = 0`) is allowed, which is needed for `g = 1`.
-/

namespace OMA.S_mo_440876

/-- The free product of `n` copies of the cyclic group of order `2`. -/
abbrev FreeC2 (n : ℕ) : Type := Monoid.CoprodI (fun _ : Fin n => Multiplicative (ZMod 2))

theorem main :
    ∀ (n : ℕ) (g : FreeC2 n), ∃ l : List (FreeC2 n),
      (∀ s ∈ l, orderOf s = 2) ∧ l.prod = g ∧
      ∀ i j : Fin l.length, i ≠ j →
        ¬ ∃ h ∈ Subgroup.closure {x | x ∈ l}, h * l.get i * h⁻¹ = l.get j := by
  sorry

end OMA.S_mo_440876

namespace OMA.Helpers
open OMA.S_mo_440876

/-! ## (a) basics -/

/-- the standard generator -/
def m4408sig (n : ℕ) (i : Fin n) : FreeC2 n :=
  Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ZMod 2))

theorem m4408_c2_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  induction x using Multiplicative.rec with
  | ofAdd a =>
    have : a = 0 ∨ a = 1 := by revert a; decide
    rcases this with rfl | rfl
    · left; rfl
    · right; rfl

theorem m4408sig_mul_self (n : ℕ) (i : Fin n) : m4408sig n i * m4408sig n i = 1 := by
  unfold m4408sig
  rw [← map_mul]
  have : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
  rw [this, map_one]

theorem m4408sig_ne_one (n : ℕ) (i : Fin n) : m4408sig n i ≠ 1 := by
  unfold m4408sig
  intro h
  rw [← map_one (Monoid.CoprodI.of (M := fun _ : Fin n => Multiplicative (ZMod 2)) (i := i))] at h
  have := Monoid.CoprodI.of_injective i h
  exact absurd this (by decide)

theorem m4408_order_two {G : Type*} [Group G] (x : G) (h1 : x * x = 1) (h2 : x ≠ 1) :
    orderOf x = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by rw [pow_two]; exact h1) h2

theorem m4408_conj_order {G : Type*} [Group G] (x u : G) (h1 : x * x = 1) (h2 : x ≠ 1) :
    orderOf (u * x * u⁻¹) = 2 := by
  apply m4408_order_two
  · calc u * x * u⁻¹ * (u * x * u⁻¹) = u * (x * x) * u⁻¹ := by group
      _ = 1 := by rw [h1]; group
  · intro h
    apply h2
    calc x = u⁻¹ * (u * x * u⁻¹) * u := by group
      _ = 1 := by rw [h]; group

theorem m4408sig_order (n : ℕ) (i : Fin n) : orderOf (m4408sig n i) = 2 :=
  m4408_order_two _ (m4408sig_mul_self n i) (m4408sig_ne_one n i)

/-- homomorphism out of C2 sending the generator to an involution -/
def m4408c2hom {K : Type*} [Group K] (k : K) (hk : k * k = 1) :
    Multiplicative (ZMod 2) →* K :=
  MonoidHom.mk' (fun x => if Multiplicative.toAdd x = 0 then 1 else k) (by
    intro a b
    rcases m4408_c2_cases a with rfl | rfl <;> rcases m4408_c2_cases b with rfl | rfl
    all_goals first
      | (simp; done)
      | (rw [show (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)) = 1
            from by decide]; simp [hk]))

theorem m4408c2hom_gen {K : Type*} [Group K] (k : K) (hk : k * k = 1) :
    m4408c2hom k hk (Multiplicative.ofAdd (1 : ZMod 2)) = k := by
  simp [m4408c2hom]

/-- homomorphism out of FreeC2 n from involutions -/
def m4408lift {n : ℕ} {K : Type*} [Group K] (k : Fin n → K) (hk : ∀ i, k i * k i = 1) :
    FreeC2 n →* K :=
  Monoid.CoprodI.lift (fun i => m4408c2hom (k i) (hk i))

theorem m4408lift_sig {n : ℕ} {K : Type*} [Group K] (k : Fin n → K) (hk : ∀ i, k i * k i = 1)
    (i : Fin n) : m4408lift k hk (m4408sig n i) = k i := by
  simp [m4408lift, m4408sig, Monoid.CoprodI.lift_of, m4408c2hom_gen]

/-- every element is a product of generators -/
theorem m4408_induction {n : ℕ} {motive : FreeC2 n → Prop} (g : FreeC2 n) (one : motive 1)
    (mul : ∀ i x, motive x → motive (m4408sig n i * x)) : motive g := by
  induction g using Monoid.CoprodI.induction_left with
  | one => exact one
  | mul m x ih =>
    rcases m4408_c2_cases m with rfl | rfl
    · simpa using ih
    · exact mul _ x ih

theorem m4408_gen_list {n : ℕ} (g : FreeC2 n) :
    ∃ L : List (Fin n), (L.map (m4408sig n)).prod = g := by
  induction g using m4408_induction with
  | one => exact ⟨[], rfl⟩
  | mul i x ih =>
    obtain ⟨L, hL⟩ := ih
    exact ⟨i :: L, by simp [hL]⟩


/-! ## (b) the certificate -/

section cert
variable {G X A : Type*} [Group G] [AddCommGroup A]

/-- elements of the closure of S act on the fibre over x0 by a translation -/
theorem m4408_cert_closure (θ : G →* Equiv.Perm (X × A)) (x0 : X) (S : Set G)
    (hS : ∀ s ∈ S, ∃ a : A, ∀ v, θ s (x0, v) = (x0, v + a)) :
    ∀ h ∈ Subgroup.closure S, ∃ a : A, ∀ v, θ h (x0, v) = (x0, v + a) := by
  intro h hh
  induction hh using Subgroup.closure_induction with
  | mem x hx => exact hS x hx
  | one => exact ⟨0, fun v => by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨ax, hx⟩ := ihx
    obtain ⟨ay, hy⟩ := ihy
    refine ⟨ay + ax, fun v => ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, hy, hx, add_assoc]
  | inv x _ ihx =>
    obtain ⟨ax, hx⟩ := ihx
    refine ⟨-ax, fun v => ?_⟩
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hx]
    simp

/-- conjugating by an element of the closure does not change the action on (x0, 0) -/
theorem m4408_cert_conj (θ : G →* Equiv.Perm (X × A)) (x0 : X) (S : Set G)
    (hS : ∀ s ∈ S, ∃ a : A, ∀ v, θ s (x0, v) = (x0, v + a)) (h s : G)
    (hh : h ∈ Subgroup.closure S) (hs : s ∈ S) :
    θ (h * s * h⁻¹) (x0, 0) = θ s (x0, 0) := by
  obtain ⟨ah, hah⟩ := m4408_cert_closure θ x0 S hS h hh
  obtain ⟨as, has⟩ := hS s hs
  have hinv : θ h⁻¹ (x0, 0) = (x0, -ah) := by
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hah]; simp
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, has, hah, has]
  congr 1
  abel

/-- the certificate: distinct values on (x0,0) give pairwise non-conjugate list elements -/
theorem m4408_cert_list (θ : G →* Equiv.Perm (X × A)) (x0 : X) (l : List G)
    (hl : ∀ s ∈ l, ∃ a : A, ∀ v, θ s (x0, v) = (x0, v + a))
    (hinj : ∀ i j : Fin l.length, i ≠ j → θ (l.get i) (x0, 0) ≠ θ (l.get j) (x0, 0)) :
    ∀ i j : Fin l.length, i ≠ j →
      ¬ ∃ h ∈ Subgroup.closure {x | x ∈ l}, h * l.get i * h⁻¹ = l.get j := by
  rintro i j hij ⟨h, hh, he⟩
  apply hinj i j hij
  rw [← he]
  exact (m4408_cert_conj θ x0 {x | x ∈ l} hl h (l.get i) hh (List.get_mem l i)).symm

/-- skew-product involution (x, v) -> (pi x, v + c x) -/
def m4408skew (pi : X → X) (c : X → A) (h : ∀ x, pi (pi x) = x ∧ c (pi x) + c x = 0) :
    Equiv.Perm (X × A) where
  toFun p := (pi p.1, p.2 + c p.1)
  invFun p := (pi p.1, p.2 + c p.1)
  left_inv p := by
    obtain ⟨h1, h2⟩ := h p.1
    have h2' : c p.1 + c (pi p.1) = 0 := by rw [add_comm]; exact h2
    ext
    · simp [h1]
    · simp [add_assoc, h2']
  right_inv p := by
    obtain ⟨h1, h2⟩ := h p.1
    have h2' : c p.1 + c (pi p.1) = 0 := by rw [add_comm]; exact h2
    ext
    · simp [h1]
    · simp [add_assoc, h2']

theorem m4408skew_apply (pi : X → X) (c : X → A) (h : ∀ x, pi (pi x) = x ∧ c (pi x) + c x = 0)
    (x : X) (v : A) : m4408skew pi c h (x, v) = (pi x, v + c x) := rfl

theorem m4408skew_sq (pi : X → X) (c : X → A) (h : ∀ x, pi (pi x) = x ∧ c (pi x) + c x = 0) :
    m4408skew pi c h * m4408skew pi c h = 1 := by
  ext p
  · obtain ⟨h1, h2⟩ := h p.1
    rw [Equiv.Perm.mul_apply]
    show pi (pi p.1) = ((1 : Equiv.Perm (X × A)) p).1
    simp [h1]
  · obtain ⟨h1, h2⟩ := h p.1
    rw [Equiv.Perm.mul_apply]
    show p.2 + c p.1 + c (pi p.1) = ((1 : Equiv.Perm (X × A)) p).2
    rw [add_assoc, add_comm (c p.1), h2]
    simp

end cert

/-- the action of FreeC2 n built from skew involutions -/
def m4408theta {n : ℕ} {X A : Type*} [AddCommGroup A] (pi : Fin n → X → X) (c : Fin n → X → A)
    (h : ∀ i x, pi i (pi i x) = x ∧ c i (pi i x) + c i x = 0) :
    FreeC2 n →* Equiv.Perm (X × A) :=
  m4408lift (fun i => m4408skew (pi i) (c i) (h i)) (fun i => m4408skew_sq _ _ _)

theorem m4408theta_sig {n : ℕ} {X A : Type*} [AddCommGroup A] (pi : Fin n → X → X)
    (c : Fin n → X → A) (h : ∀ i x, pi i (pi i x) = x ∧ c i (pi i x) + c i x = 0) (i : Fin n)
    (x : X) (v : A) : m4408theta pi c h (m4408sig n i) (x, v) = (pi i x, v + c i x) := by
  simp [m4408theta, m4408lift_sig, m4408skew_apply]

/-- m4408theta commutes with translations of A -/
theorem m4408theta_transl {n : ℕ} {X A : Type*} [AddCommGroup A] (pi : Fin n → X → X)
    (c : Fin n → X → A) (h : ∀ i x, pi i (pi i x) = x ∧ c i (pi i x) + c i x = 0)
    (g : FreeC2 n) : ∀ x v, m4408theta pi c h g (x, v) =
      ((m4408theta pi c h g (x, 0)).1, v + (m4408theta pi c h g (x, 0)).2) := by
  induction g using m4408_induction with
  | one => intro x v; simp
  | mul i y ih =>
    intro x v
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih x v, m4408theta_sig,
      m4408theta_sig]
    simp only [Prod.mk.injEq, true_and]
    abel

theorem m4408theta_fix {n : ℕ} {X A : Type*} [AddCommGroup A] (pi : Fin n → X → X)
    (c : Fin n → X → A) (h : ∀ i x, pi i (pi i x) = x ∧ c i (pi i x) + c i x = 0)
    (g : FreeC2 n) (x0 : X) (a : A) (hg : m4408theta pi c h g (x0, 0) = (x0, a)) :
    ∀ v, m4408theta pi c h g (x0, v) = (x0, v + a) := by
  intro v
  rw [m4408theta_transl, hg]

/-! ## (c) conjugation invariance -/

/-- the property of the statement for a list -/
def m4408good {G : Type*} [Group G] (l : List G) : Prop :=
  (∀ s ∈ l, orderOf s = 2) ∧
    ∀ i j : Fin l.length, i ≠ j →
      ¬ ∃ h ∈ Subgroup.closure {x | x ∈ l}, h * l.get i * h⁻¹ = l.get j

theorem m4408good_map {G : Type*} [Group G] (φ : G ≃* G) (l : List G) (hl : m4408good l) :
    m4408good (l.map φ) := by
  obtain ⟨h1, h2⟩ := hl
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact (orderOf_injective φ.toMonoidHom φ.injective t).trans (h1 t ht)
  · rintro i j hij ⟨h, hh, he⟩
    have hcl : Subgroup.closure {x | x ∈ l.map φ} = (Subgroup.closure {x | x ∈ l}).map φ.toMonoidHom := by
      rw [MonoidHom.map_closure]
      congr 1
      ext x
      simp
    rw [hcl] at hh
    obtain ⟨h0, hh0, rfl⟩ := Subgroup.mem_map.mp hh
    refine h2 (Fin.cast (List.length_map _) i) (Fin.cast (List.length_map _) j) ?_ ⟨h0, hh0, ?_⟩
    · intro e; apply hij; ext; simpa using congrArg Fin.val e
    · apply φ.injective
      simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast] at he ⊢
      rw [map_mul, map_mul, map_inv]
      exact he

theorem m4408_conj_invariant {n : ℕ} (g u : FreeC2 n)
    (hg : ∃ l : List (FreeC2 n), m4408good l ∧ l.prod = g) :
    ∃ l : List (FreeC2 n), m4408good l ∧ l.prod = u * g * u⁻¹ := by
  obtain ⟨l, hl, rfl⟩ := hg
  refine ⟨l.map (MulAut.conj u), m4408good_map _ l hl, ?_⟩
  rw [← MonoidHom.coe_coe, ← map_list_prod]
  simp

theorem m4408_of_good {n : ℕ} (hall : ∀ g : FreeC2 n, ∃ l : List (FreeC2 n), m4408good l ∧ l.prod = g) :
    ∀ g : FreeC2 n, ∃ l : List (FreeC2 n),
      (∀ s ∈ l, orderOf s = 2) ∧ l.prod = g ∧
      ∀ i j : Fin l.length, i ≠ j →
        ¬ ∃ h ∈ Subgroup.closure {x | x ∈ l}, h * l.get i * h⁻¹ = l.get j := by
  intro g
  obtain ⟨l, ⟨h1, h2⟩, h3⟩ := hall g
  exact ⟨l, h1, h3, h2⟩

/-! ## (d) test: s0 s1 s0 s1 in FreeC2 2 = s0 * (s1 s0 s1) -/

def m4408tpi : Fin 2 → Fin 2 → Fin 2 := ![fun x => x, fun x => 1 - x]
def m4408tc : Fin 2 → Fin 2 → ZMod 2 × ZMod 2 := ![![(1, 0), (0, 1)], fun _ => 0]

theorem m4408th : ∀ i x, m4408tpi i (m4408tpi i x) = x ∧ m4408tc i (m4408tpi i x) + m4408tc i x = 0 := by
  decide

theorem m4408_test :
    ∃ l : List (FreeC2 2), m4408good l ∧ l.prod = m4408sig 2 0 * m4408sig 2 1 * m4408sig 2 0 * m4408sig 2 1 := by
  have hinv : (m4408sig 2 1)⁻¹ = m4408sig 2 1 := inv_eq_of_mul_eq_one_right (m4408sig_mul_self 2 1)
  refine ⟨[m4408sig 2 0, m4408sig 2 1 * m4408sig 2 0 * m4408sig 2 1], ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact m4408sig_order 2 0
    · have := m4408_conj_order (m4408sig 2 0) (m4408sig 2 1) (m4408sig_mul_self 2 0)
        (m4408sig_ne_one 2 0)
      rwa [hinv] at this
  · let θ := m4408theta m4408tpi m4408tc m4408th
    have v0 : θ (m4408sig 2 0) (0, 0) = (0, (1, 0)) := by
      simp only [θ, m4408theta_sig]; decide
    have v1 : θ (m4408sig 2 1 * m4408sig 2 0 * m4408sig 2 1) (0, 0) = (0, (0, 1)) := by
      simp only [θ, map_mul, Equiv.Perm.mul_apply, m4408theta_sig]; decide
    apply m4408_cert_list θ 0
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨_, m4408theta_fix _ _ _ _ 0 _ v0⟩
      · exact ⟨_, m4408theta_fix _ _ _ _ 0 _ v1⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [List.get_eq_getElem]
        show θ (m4408sig 2 0) (0, 0) ≠ θ (m4408sig 2 1 * m4408sig 2 0 * m4408sig 2 1) (0, 0)
        rw [v0, v1]; decide
      · show θ (m4408sig 2 1 * m4408sig 2 0 * m4408sig 2 1) (0, 0) ≠ θ (m4408sig 2 0) (0, 0)
        rw [v0, v1]; decide
      · exact absurd rfl hij
  · simp [mul_assoc]

end OMA.Helpers
