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

/-! ## (e) the general deletion certificate
A word is a list of letters with a flag (true = deleted, gives a list element).  X is any type with
involutions pi; the cocycle marks every fixed pair (x, i). -/

section deletion
variable {n : ℕ} {X : Type*} [DecidableEq X]

/-- cocycle: indicator of the fixed pair (x, i) -/
def m4408coc (pi : Fin n → X → X) (i : Fin n) (x : X) : X × Fin n → ZMod 2 :=
  if pi i x = x then Pi.single (x, i) 1 else 0

theorem m4408coc_h (pi : Fin n → X → X) (hpi : ∀ i x, pi i (pi i x) = x) :
    ∀ i x, pi i (pi i x) = x ∧ m4408coc pi i (pi i x) + m4408coc pi i x = 0 := by
  intro i x
  refine ⟨hpi i x, ?_⟩
  unfold m4408coc
  by_cases hx : pi i x = x
  · rw [hx, if_pos hx]
    ext y
    simp only [Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _
  · have hx' : pi i (pi i x) ≠ pi i x := by rw [hpi]; exact fun h => hx h.symm
    rw [if_neg hx, if_neg hx', add_zero]

/-- the action used by the deletion certificate -/
def m4408thD (pi : Fin n → X → X) (hpi : ∀ i x, pi i (pi i x) = x) :
    FreeC2 n →* Equiv.Perm (X × (X × Fin n → ZMod 2)) :=
  m4408theta pi (m4408coc pi) (m4408coc_h pi hpi)

/-- value of a reflection p * sig i * p⁻¹ at (x0, 0) when the walk of p ends at a fixed point -/
theorem m4408thD_refl (pi : Fin n → X → X) (hpi : ∀ i x, pi i (pi i x) = x) (x0 : X)
    (p : FreeC2 n) (i : Fin n) (hfix : pi i (m4408thD pi hpi p⁻¹ (x0, 0)).1 =
      (m4408thD pi hpi p⁻¹ (x0, 0)).1) :
    m4408thD pi hpi (p * m4408sig n i * p⁻¹) (x0, 0) =
      (x0, Pi.single ((m4408thD pi hpi p⁻¹ (x0, 0)).1, i) 1) := by
  set q := m4408thD pi hpi p⁻¹ (x0, 0) with hq
  have h1 : m4408thD pi hpi (m4408sig n i) q = (q.1, q.2 + Pi.single (q.1, i) 1) := by
    unfold m4408thD
    rw [m4408theta_sig]
    unfold m4408coc
    rw [if_pos hfix, hfix]
  have h2 : m4408thD pi hpi p q = (x0, 0) := by
    rw [hq, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
  have h3 : m4408thD pi hpi p (q.1, q.2 + Pi.single (q.1, i) 1) =
      (x0, Pi.single (q.1, i) 1) := by
    unfold m4408thD at h2 ⊢
    rw [m4408theta_transl] at h2 ⊢
    have e1 := congrArg Prod.fst h2
    have e2 := congrArg Prod.snd h2
    simp only at e1 e2
    rw [e1]
    simp only [Prod.mk.injEq, true_and]
    rw [add_right_comm, e2, zero_add]
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, h3]

theorem m4408_single_ne {Y : Type*} [DecidableEq Y] (a b : Y) (h : a ≠ b) :
    (Pi.single a 1 : Y → ZMod 2) ≠ Pi.single b 1 := by
  intro e
  have := congrFun e a
  rw [Pi.single_eq_same, Pi.single_eq_of_ne h] at this
  exact one_ne_zero this

/-- product of the flagged word -/
def m4408wprod : List (Fin n × Bool) → FreeC2 n
  | [] => 1
  | a :: W => m4408sig n a.1 * m4408wprod W

/-- product of the kept letters -/
def m4408kept : List (Fin n × Bool) → FreeC2 n
  | [] => 1
  | (i, true) :: W => m4408kept W
  | (i, false) :: W => m4408sig n i * m4408kept W

/-- the list elements: reflections at the deleted letters, p = kept prefix -/
def m4408refls (p : FreeC2 n) : List (Fin n × Bool) → List (FreeC2 n)
  | [] => []
  | (i, true) :: W => (p * m4408sig n i * p⁻¹) :: m4408refls p W
  | (i, false) :: W => m4408refls (p * m4408sig n i) W

/-- the conjugators of the list elements -/
def m4408conjs (p : FreeC2 n) : List (Fin n × Bool) → List (FreeC2 n × Fin n)
  | [] => []
  | (i, true) :: W => (p, i) :: m4408conjs p W
  | (i, false) :: W => m4408conjs (p * m4408sig n i) W

theorem m4408refls_eq (p : FreeC2 n) (W : List (Fin n × Bool)) :
    m4408refls p W = (m4408conjs p W).map (fun q => q.1 * m4408sig n q.2 * q.1⁻¹) := by
  induction W generalizing p with
  | nil => rfl
  | cons a W ih =>
    obtain ⟨i, b⟩ := a
    cases b
    · exact ih _
    · simp [m4408refls, m4408conjs, ih]

theorem m4408_wprod_eq (p : FreeC2 n) (W : List (Fin n × Bool)) :
    p * m4408wprod W = (m4408refls p W).prod * p * m4408kept W := by
  induction W generalizing p with
  | nil => simp [m4408wprod, m4408refls, m4408kept]
  | cons a W ih =>
    obtain ⟨i, b⟩ := a
    cases b
    · simp only [m4408wprod, m4408refls, m4408kept]
      rw [← mul_assoc, ih]; simp only [mul_assoc]
    · simp only [m4408wprod, m4408refls, m4408kept, List.prod_cons]
      calc p * (m4408sig n i * m4408wprod W) = (p * m4408sig n i * p⁻¹) * (p * m4408wprod W) := by
            group
        _ = _ := by rw [ih]; simp only [mul_assoc]

/-- the deletion certificate: if the kept letters multiply to 1, every deleted letter sits at a
fixed point of its involution in X (walking the kept prefix from x0), and the pairs
(point, letter) are distinct, then the list of reflections is good with product the word. -/
theorem m4408_deletion_cert (pi : Fin n → X → X) (hpi : ∀ i x, pi i (pi i x) = x) (x0 : X)
    (W : List (Fin n × Bool)) (hk : m4408kept W = 1)
    (hfix : ∀ q ∈ m4408conjs 1 W,
      pi q.2 (m4408thD pi hpi q.1⁻¹ (x0, 0)).1 = (m4408thD pi hpi q.1⁻¹ (x0, 0)).1)
    (hnd : ((m4408conjs 1 W).map (fun q => ((m4408thD pi hpi q.1⁻¹ (x0, 0)).1, q.2))).Nodup) :
    m4408good (m4408refls 1 W) ∧ (m4408refls 1 W).prod = m4408wprod W := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s hs
    rw [m4408refls_eq] at hs
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs
    exact m4408_conj_order _ _ (m4408sig_mul_self n q.2) (m4408sig_ne_one n q.2)
  · apply m4408_cert_list (m4408thD pi hpi) x0
    · intro s hs
      rw [m4408refls_eq] at hs
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
      exact ⟨_, m4408theta_fix _ _ _ _ x0 _ (m4408thD_refl pi hpi x0 q.1 q.2 (hfix q hq))⟩
    · intro i j hij
      have hL : (m4408refls 1 W).length = (m4408conjs 1 W).length := by
        rw [m4408refls_eq, List.length_map]
      set C := m4408conjs 1 W with hC
      let i' : Fin C.length := Fin.cast hL i
      let j' : Fin C.length := Fin.cast hL j
      have gi : (m4408refls 1 W).get i = (C.get i').1 * m4408sig n (C.get i').2 * (C.get i').1⁻¹ := by
        simp only [List.get_eq_getElem, i']
        rw [List.getElem_of_eq (m4408refls_eq 1 W), List.getElem_map]
        rfl
      have gj : (m4408refls 1 W).get j = (C.get j').1 * m4408sig n (C.get j').2 * (C.get j').1⁻¹ := by
        simp only [List.get_eq_getElem, j']
        rw [List.getElem_of_eq (m4408refls_eq 1 W), List.getElem_map]
        rfl
      rw [gi, gj, m4408thD_refl pi hpi x0 _ _ (hfix _ (List.get_mem _ _)),
        m4408thD_refl pi hpi x0 _ _ (hfix _ (List.get_mem _ _))]
      intro e
      have e2 := congrArg Prod.snd e
      simp only at e2
      have hij' : i' ≠ j' := by
        intro h; apply hij; ext; have := congrArg Fin.val h; simpa [i', j'] using this
      have key : (((m4408thD pi hpi (C.get i').1⁻¹) (x0, 0)).1, (C.get i').2) =
          (((m4408thD pi hpi (C.get j').1⁻¹) (x0, 0)).1, (C.get j').2) := by
        by_contra hne
        exact m4408_single_ne _ _ hne e2
      have hlm : C.length = (C.map (fun q => ((m4408thD pi hpi q.1⁻¹ (x0, 0)).1, q.2))).length :=
        (List.length_map _).symm
      have := (hnd.get_inj_iff (i := Fin.cast hlm i') (j := Fin.cast hlm j')).mp (by
        simp only [List.get_eq_getElem, Fin.val_cast, List.getElem_map]
        simpa [List.get_eq_getElem] using key)
      apply hij'
      ext
      have := congrArg Fin.val this
      simpa using this
  · have := m4408_wprod_eq 1 W
    rw [hk] at this
    simpa using this.symm

end deletion

/-! ## (f) reduced words -/

section words
variable {n : ℕ}

/-- product of a letter list -/
def m4408lp (L : List (Fin n)) : FreeC2 n := (L.map (m4408sig n)).prod

/-- the normal form word attached to a reduced letter list -/
def m4408wd (L : List (Fin n)) (h : L.IsChain (· ≠ ·)) :
    Monoid.CoprodI.Word (fun _ : Fin n => Multiplicative (ZMod 2)) where
  toList := L.map (fun i => ⟨i, Multiplicative.ofAdd (1 : ZMod 2)⟩)
  ne_one := by
    intro l hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1)
  chain_ne := (List.isChain_map _).mpr h

theorem m4408wd_prod (L : List (Fin n)) (h : L.IsChain (· ≠ ·)) :
    (m4408wd L h).prod = m4408lp L := by
  unfold Monoid.CoprodI.Word.prod m4408wd m4408lp
  rw [List.map_map]
  rfl

/-- reduced letter lists with the same product are equal -/
theorem m4408red_inj (L L' : List (Fin n)) (h : L.IsChain (· ≠ ·)) (h' : L'.IsChain (· ≠ ·))
    (e : m4408lp L = m4408lp L') : L = L' := by
  have : m4408wd L h = m4408wd L' h' := by
    apply Monoid.CoprodI.Word.equiv.symm.injective
    change (m4408wd L h).prod = (m4408wd L' h').prod
    rw [m4408wd_prod, m4408wd_prod, e]
  have e2 := congrArg Monoid.CoprodI.Word.toList this
  simp only [m4408wd] at e2
  exact List.map_injective_iff.mpr (fun a b hab => by
    have := congrArg Sigma.fst hab
    simpa using this) e2

theorem m4408red_ne_one (L : List (Fin n)) (h : L.IsChain (· ≠ ·)) (hne : L ≠ []) :
    m4408lp L ≠ 1 := by
  intro e
  exact hne (m4408red_inj L [] h List.isChain_nil (by rw [e]; rfl))

theorem m4408lp_cons (i : Fin n) (L : List (Fin n)) : m4408lp (i :: L) = m4408sig n i * m4408lp L := by
  simp [m4408lp]

theorem m4408lp_append (L L' : List (Fin n)) : m4408lp (L ++ L') = m4408lp L * m4408lp L' := by
  simp [m4408lp]

/-- every element has a reduced word -/
theorem m4408_exists_red (g : FreeC2 n) : ∃ L : List (Fin n), L.IsChain (· ≠ ·) ∧ m4408lp L = g := by
  induction g using m4408_induction with
  | one => exact ⟨[], List.isChain_nil, rfl⟩
  | mul i x ih =>
    obtain ⟨L, hL, rfl⟩ := ih
    cases L with
    | nil => exact ⟨[i], List.isChain_singleton _, by simp [m4408lp]⟩
    | cons j L =>
      by_cases hij : i = j
      · subst hij
        refine ⟨L, hL.tail, ?_⟩
        rw [m4408lp_cons, ← mul_assoc, m4408sig_mul_self, one_mul]
      · exact ⟨i :: j :: L, List.isChain_cons_cons.mpr ⟨hij, hL⟩, rfl⟩

/-- every element is conjugate to a cyclically reduced word -/
theorem m4408_exists_cycred (g : FreeC2 n) : ∃ (u : FreeC2 n) (L : List (Fin n)),
    L.IsChain (· ≠ ·) ∧ (L.length ≤ 1 ∨ L.head? ≠ L.getLast?) ∧ u * g * u⁻¹ = m4408lp L := by
  obtain ⟨L, hL, rfl⟩ := m4408_exists_red g
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | _ k ih =>
    by_cases hc : L.length ≤ 1 ∨ L.head? ≠ L.getLast?
    · exact ⟨1, L, hL, hc, by simp⟩
    · push Not at hc
      obtain ⟨h2, hhl⟩ := hc
      obtain ⟨a, L1, rfl⟩ : ∃ a L1, L = a :: L1 := by
        cases L with
        | nil => simp at h2
        | cons a L1 => exact ⟨a, L1, rfl⟩
      obtain ⟨M, b, hM⟩ : ∃ M b, L1 = M ++ [b] := by
        rcases List.eq_nil_or_concat L1 with h | ⟨M, b, h⟩
        · subst h; simp at h2
        · exact ⟨M, b, by simpa using h⟩
      subst hM
      have hab : b = a := by
        have h3 : (a :: (M ++ [b])).getLast? = some b := List.getLast?_concat (l := a :: M)
        rw [h3, List.head?_cons] at hhl
        exact (Option.some.inj hhl).symm
      subst hab
      have hMr : M.IsChain (· ≠ ·) := by
        have h1 := hL.tail
        exact (List.isChain_append.mp h1).1
      obtain ⟨u, L', hL', hc', he⟩ := ih M.length (by simp at hlen; omega) M hMr rfl
      refine ⟨u * m4408sig n b, L', hL', hc', ?_⟩
      have hinv : (m4408sig n b)⁻¹ = m4408sig n b := inv_eq_of_mul_eq_one_right (m4408sig_mul_self n b)
      rw [← he, m4408lp_cons, m4408lp_append]
      simp only [m4408lp, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        mul_inv_rev, hinv]
      calc u * m4408sig n b * (m4408sig n b * ((List.map (m4408sig n) M).prod * m4408sig n b)) *
            (m4408sig n b * u⁻¹)
          = u * (m4408sig n b * m4408sig n b) * (List.map (m4408sig n) M).prod *
            (m4408sig n b * m4408sig n b) * u⁻¹ := by group
        _ = _ := by rw [m4408sig_mul_self]; group

end words

/-! ## (g) transport of good lists along injective homomorphisms (e.g. a subgroup embedding) -/

theorem m4408good_hom {G K : Type*} [Group G] [Group K] (φ : G →* K) (hφ : Function.Injective φ)
    (l : List G) (hl : m4408good l) : m4408good (l.map φ) := by
  obtain ⟨h1, h2⟩ := hl
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact (orderOf_injective φ hφ t).trans (h1 t ht)
  · rintro i j hij ⟨h, hh, he⟩
    have hcl : Subgroup.closure {x | x ∈ l.map φ} = (Subgroup.closure {x | x ∈ l}).map φ := by
      rw [MonoidHom.map_closure]
      congr 1
      ext x
      simp
    rw [hcl] at hh
    obtain ⟨h0, hh0, rfl⟩ := Subgroup.mem_map.mp hh
    refine h2 (Fin.cast (List.length_map _) i) (Fin.cast (List.length_map _) j) ?_ ⟨h0, hh0, ?_⟩
    · intro e; apply hij; ext; simpa using congrArg Fin.val e
    · apply hφ
      simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast] at he ⊢
      rw [map_mul, map_mul, map_inv]
      exact he

/-! ## (h) walks: the point reached by p⁻¹ from x0 is the walk of the letters of p -/

section walks
variable {n : ℕ} {X : Type*} [DecidableEq X]

/-- walk of a letter list through the involutions pi (first letter first) -/
def m4408walk (pi : Fin n → X → X) (x : X) : List (Fin n) → X
  | [] => x
  | i :: L => m4408walk pi (pi i x) L

theorem m4408thD_walk (pi : Fin n → X → X) (hpi : ∀ i x, pi i (pi i x) = x) (L : List (Fin n)) :
    ∀ (x : X) (v : X × Fin n → ZMod 2),
      (m4408thD pi hpi (m4408lp L)⁻¹ (x, v)).1 = m4408walk pi x L := by
  induction L with
  | nil => intro x v; simp [m4408lp, m4408walk]
  | cons i L ih =>
    intro x v
    have hinv : (m4408sig n i)⁻¹ = m4408sig n i := inv_eq_of_mul_eq_one_right (m4408sig_mul_self n i)
    rw [m4408lp_cons, mul_inv_rev, hinv, map_mul, Equiv.Perm.mul_apply]
    have : m4408thD pi hpi (m4408sig n i) (x, v) = (pi i x, v + m4408coc pi i x) := by
      unfold m4408thD; rw [m4408theta_sig]
    rw [this, ih]
    rfl

/-- kept-prefix letter lists of the deleted positions, with the deleted letter -/
def m4408conjL (P : List (Fin n)) : List (Fin n × Bool) → List (List (Fin n) × Fin n)
  | [] => []
  | (i, true) :: W => (P, i) :: m4408conjL P W
  | (i, false) :: W => m4408conjL (P ++ [i]) W

theorem m4408conjs_eq (P : List (Fin n)) (W : List (Fin n × Bool)) :
    m4408conjs (m4408lp P) W = (m4408conjL P W).map (fun q => (m4408lp q.1, q.2)) := by
  induction W generalizing P with
  | nil => rfl
  | cons a W ih =>
    obtain ⟨i, b⟩ := a
    cases b
    · simp only [m4408conjs, m4408conjL]
      rw [← ih (P ++ [i]), m4408lp_append]
      simp [m4408lp]
    · simp [m4408conjs, m4408conjL, ih]

/-- the deletion certificate stated with walks of letter lists -/
theorem m4408_deletion_cert' (pi : Fin n → X → X) (hpi : ∀ i x, pi i (pi i x) = x) (x0 : X)
    (W : List (Fin n × Bool)) (hk : m4408kept W = 1)
    (hfix : ∀ q ∈ m4408conjL [] W, pi q.2 (m4408walk pi x0 q.1) = m4408walk pi x0 q.1)
    (hnd : ((m4408conjL [] W).map (fun q => (m4408walk pi x0 q.1, q.2))).Nodup) :
    m4408good (m4408refls 1 W) ∧ (m4408refls 1 W).prod = m4408wprod W := by
  have hc : m4408conjs 1 W = (m4408conjL [] W).map (fun q => (m4408lp q.1, q.2)) :=
    m4408conjs_eq [] W
  apply m4408_deletion_cert pi hpi x0 W hk
  · intro q hq
    rw [hc] at hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    simp only
    rw [m4408thD_walk]
    exact hfix r hr
  · rw [hc, List.map_map]
    convert hnd using 2
    funext r
    simp only [Function.comp_apply]
    rw [m4408thD_walk]

/-- the billiard on a set R: move along the edge if both ends lie in R, else stay -/
def m4408bil (R : Set (FreeC2 n)) [DecidablePred (· ∈ R)] (i : Fin n) (v : FreeC2 n) : FreeC2 n :=
  if v ∈ R ∧ v * m4408sig n i ∈ R then v * m4408sig n i else v

theorem m4408bil_inv (R : Set (FreeC2 n)) [DecidablePred (· ∈ R)] (i : Fin n) (v : FreeC2 n) :
    m4408bil R i (m4408bil R i v) = v := by
  unfold m4408bil
  by_cases h : v ∈ R ∧ v * m4408sig n i ∈ R
  · rw [if_pos h]
    have h2 : v * m4408sig n i ∈ R ∧ v * m4408sig n i * m4408sig n i ∈ R := by
      rw [mul_assoc, m4408sig_mul_self, mul_one]; exact ⟨h.2, h.1⟩
    rw [if_pos h2, mul_assoc, m4408sig_mul_self, mul_one]
  · rw [if_neg h, if_neg h]

end walks

end OMA.Helpers
