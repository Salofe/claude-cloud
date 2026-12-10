import OMAStatements.S_mo_238155
import Mathlib

/-! Part one maps a complete family and drops the zero members. Part two lifts idempotents and
complete orthogonal families along the nil kernel (Mathlib's lifting lemmas), using
`1 - e` to keep a lift inside the corner of `e`. Part three is a direct computation. -/

namespace OMA.Helpers

open OMA.S_mo_238155

theorem motive238155_map {R S : Type*} [Ring R] [Ring S] (q : R →+* S) {ι : Type*}
    (s : Finset ι) (p : ι → R) (h : CompleteAt s p 1) : CompleteAt s (fun i => q (p i)) 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi => by rw [← map_mul, h1 i hi], fun i hi j hj hij => by
    rw [← map_mul, h2 i hi j hj hij, map_zero], ?_⟩
  rw [← map_sum, h3, map_one]

theorem motive238155_drop {S : Type*} [Ring S] {ι : Type*} (s : Finset ι) (p : ι → S)
    (h : CompleteAt s p 1) :
    ∃ t : Finset ι, (∀ i, i ∈ t ↔ i ∈ s ∧ p i ≠ 0) ∧ CompleteAt t p 1 ∧ t.card ≤ s.card := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨s.filter (fun i => p i ≠ 0), fun i => Finset.mem_filter, ⟨fun i hi => h1 i
    (Finset.mem_filter.mp hi).1, fun i hi j hj hij => h2 i (Finset.mem_filter.mp hi).1 j
    (Finset.mem_filter.mp hj).1 hij, ?_⟩, Finset.card_filter_le _ _⟩
  rw [Finset.sum_filter_ne_zero, h3]

theorem motive238155_zero {R S : Type*} [Ring R] [Ring S] (q : R →+* S) (hn : NilKernel q)
    (e : R) (he : e * e = e) : q e = 0 ↔ e = 0 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := hn e h
    have hid : IsIdempotentElem e := he
    rcases n with - | n
    · simp at hn
      have : e = e * 1 := (mul_one e).symm
      rw [this, hn, mul_zero]
    · rwa [hid.pow_succ_eq] at hn
  · rintro rfl; exact map_zero q

theorem motive238155_split {R S : Type*} [Ring R] [Ring S] (q : R →+* S)
    (hs : Function.Surjective q) (hn : NilKernel q) (e : R) (he : e * e = e) :
    NoFurtherSplit (q e) ↔ NoFurtherSplit e := by
  have hker : ∀ x ∈ RingHom.ker q, IsNilpotent x := fun x hx => hn x hx
  constructor
  · intro H a ha hsup
    have hqa : q a * q a = q a := by rw [← map_mul, ha]
    have hsupq : Supported (q e) (q a) := ⟨by rw [← map_mul, hsup.1], by rw [← map_mul, hsup.2]⟩
    rcases H (q a) hqa hsupq with h0 | h1
    · exact Or.inl ((motive238155_zero q hn a ha).mp h0)
    · right
      have hid : (e - a) * (e - a) = e - a := by
        have e1 : e * a = a := hsup.1
        have e2 : a * e = a := hsup.2
        simp only [sub_mul, mul_sub, he, e1, e2, ha]; abel
      have := (motive238155_zero q hn (e - a) hid).mp (by rw [map_sub, h1, sub_self])
      exact (sub_eq_zero.mp this).symm
  · intro H b hb hsup
    have hidb : IsIdempotentElem b := hb
    have hide' : IsIdempotentElem (1 - e) := (show IsIdempotentElem e from he).one_sub
    obtain ⟨a, ha, hqa, h1, h2⟩ := exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent q hker
      b (hs b) hidb (1 - e) hide'
      (by rw [map_sub, map_one, mul_sub, mul_one, hsup.2, sub_self])
      (by rw [map_sub, map_one, sub_mul, one_mul, hsup.1, sub_self])
    have hs1 : a * e = a := by
      have := h1; rw [mul_sub, mul_one, sub_eq_zero] at this; exact this.symm
    have hs2 : e * a = a := by
      have := h2; rw [sub_mul, one_mul, sub_eq_zero] at this; exact this.symm
    rcases H a ha ⟨hs2, hs1⟩ with h | h
    · left; rw [← hqa, h, map_zero]
    · right; rw [← hqa, h]

theorem motive238155_toCOI {R : Type*} [Ring R] {ι : Type*} (s : Finset ι) (p : ι → R)
    (h : CompleteAt s p 1) : CompleteOrthogonalIdempotents (fun i : s => p i) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨fun i => h1 i i.2, fun i j hij => h2 i i.2 j j.2 (fun e => hij (Subtype.ext e))⟩, ?_⟩
  rw [Finset.sum_coe_sort s p, h3]

theorem motive238155_lift {R S : Type*} [Ring R] [Ring S] (q : R →+* S)
    (hs : Function.Surjective q) (hn : NilKernel q) {ι : Type*} (s : Finset ι) (p : ι → S)
    (h : CompleteAt s p 1) : ∃ a : ι → R, CompleteAt s a 1 ∧ ∀ i ∈ s, q (a i) = p i := by
  classical
  have hker : ∀ x ∈ RingHom.ker q, IsNilpotent x := fun x hx => hn x hx
  obtain ⟨e', he', hfe⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker q hker
    (motive238155_toCOI s p h) (fun i => hs _)
  let a : ι → R := fun i => if hi : i ∈ s then e' ⟨i, hi⟩ else 0
  have ha : ∀ i (hi : i ∈ s), a i = e' ⟨i, hi⟩ := fun i hi => by simp [a, hi]
  refine ⟨a, ⟨fun i hi => by rw [ha i hi]; exact he'.idem ⟨i, hi⟩, fun i hi j hj hij => by
    rw [ha i hi, ha j hj]; exact he'.ortho (fun e => hij (congrArg Subtype.val e)), ?_⟩,
    fun i hi => by rw [ha i hi]; exact congrFun hfe ⟨i, hi⟩⟩
  rw [← Finset.sum_coe_sort s a, ← he'.complete]
  exact Finset.sum_congr rfl fun i _ => ha i i.2

end OMA.Helpers

open OMA.Helpers OMA.S_mo_238155 in
theorem OMA.solution : type_of% @OMA.S_mo_238155.main := by
  refine ⟨fun R S _ _ q ι s p h => ⟨motive238155_map q s p h,
    motive238155_drop s _ (motive238155_map q s p h) |>.imp fun t ht => ⟨ht.1, ht.2.1, ht.2.2⟩⟩,
    fun R S _ _ q hs hn => ⟨fun e he => ⟨motive238155_zero q hn e he,
      motive238155_split q hs hn e he⟩, fun ι s => ⟨?_, ?_⟩,
      fun ι s p h => motive238155_lift q hs hn s p h⟩, ?_⟩
  · rintro ⟨p, hp, hnz⟩
    exact ⟨fun i => q (p i), motive238155_map q s p hp, fun i hi h0 =>
      hnz i hi ((motive238155_zero q hn (p i) (hp.1 i hi)).mp h0)⟩
  · rintro ⟨p, hp, hnz⟩
    obtain ⟨a, ha, hqa⟩ := motive238155_lift q hs hn s p hp
    exact ⟨a, ha, fun i hi h0 => hnz i hi (by rw [← hqa i hi, h0, map_zero])⟩
  · refine ⟨(1/2, 1/2), (1/2, -(1/2)), rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg Prod.fst h; norm_num at this
    · intro h; have := congrArg Prod.fst h; norm_num at this
    all_goals (simp only [compose, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]; norm_num)
