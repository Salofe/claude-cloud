# plan arxiv-2107.09272  (verdict: prove; known theorem, "dynamic realization" of a countable left-ordered group)

RIVAL WARNING: meta.json lists an open PR titled with this id (#241819, bigdegenenergy, 2026-12-09). Check it
before building; if it is a valid proof PR this id is lost.

## Exact formal claim
For every `G : Type*` with `[Group G] [LinearOrder G] [Countable G]` and hypothesis
`hL : ∀ g : G, StrictMono (fun h : G => g * h)` (left-invariant order), there exist
`ρ : G → ℝ ≃o ℝ` and `N : ℝ` with
(a) `Function.Injective ρ`, (b) `∀ x, ρ 1 x = x`, (c) `∀ g h x, ρ (g*h) x = ρ g (ρ h x)`,
(d) `∀ g h, ρ g N < ρ h N ↔ g < h`.
No topology, no continuity: only order isomorphisms of ℝ. (a) follows from (d). No edge-case trouble
(trivial group works with the same construction).

## Idea (no enumeration, no gap-filling)
1. `L := G ×ₗ ℚ` (lexicographic) is a countable dense linear order without endpoints, so by Cantor
   `Order.iso_of_countable_dense` there is `e : L ≃o ℚ`.
2. `G` acts on `L` by order automorphisms `(h,q) ↦ (g*h, q)`; transport through `e` to an action on ℚ.
3. Every order automorphism of ℚ extends to one of ℝ by `x ↦ sSup {σ q | q < x}`, functorially.
4. `N := e (toLex (1,0))`; the orbit map is `g ↦ e (toLex (g,0))`, strictly increasing in `g`.

## Steps (all helpers in `namespace OMA.Helpers`, names problem-specific)

S1. `lexMul (hL) (g : G) : G ×ₗ ℚ ≃o G ×ₗ ℚ`
   toFun p := toLex (g * (ofLex p).1, (ofLex p).2); invFun with `g⁻¹`; left/right inverse by
   `inv_mul_cancel_left`, `mul_inv_cancel_left`. map_rel_iff': unfold with `Prod.Lex.toLex_le_toLex`
   (`toLex x ≤ toLex y ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 ≤ y.2`), then `(hL g).lt_iff_lt` and
   `mul_right_inj g`. Facts: `lexMul 1 = refl` and `lexMul (g*h) p = lexMul g (lexMul h p)` (mul_assoc), pointwise.

S2. Instances on `G ×ₗ ℚ`: LinearOrder (Prod.Lex.instLinearOrder), DenselyOrdered (instance in
   Mathlib/Data/Prod/Lex.lean needing `[NoMinOrder β] [DenselyOrdered β]`, β = ℚ), NoMaxOrder
   (`Prod.Lex.noMaxOrder_of_right`), NoMinOrder (its to_dual, `noMinOrder_of_right`), Nonempty (Lex instance).
   Countable is NOT automatic for `Lex`: `haveI : Countable (G ×ₗ ℚ) := inferInstanceAs (Countable (G × ℚ))`
   (or `Function.Injective.countable ofLex.injective`).
   Then `obtain ⟨e⟩ := Order.iso_of_countable_dense (α := G ×ₗ ℚ) (β := ℚ)` (α β implicit, universe-polymorphic).

S3. Extension operator. For `σ : ℚ ≃o ℚ`, `x : ℝ`:
   `cutSet σ x := {y : ℝ | ∃ q : ℚ, (q:ℝ) < x ∧ ((σ q : ℚ) : ℝ) = y}`, `ext σ x := sSup (cutSet σ x)`.
   - nonempty: `exists_rat_lt x`. BddAbove: take `r` from `exists_rat_gt x`; every element is `σ q` with
     `q < r` (`Rat.cast_lt`), so `≤ σ r` (`σ.lt_iff_lt`, `Rat.cast_le`).
   L1 (lower): `(q:ℝ) < x → (σ q : ℝ) ≤ ext σ x`            [`le_csSup`]
   L2 (upper): `x ≤ (r:ℝ) → ext σ x ≤ (σ r : ℝ)`            [`csSup_le`; q < x ≤ r ⇒ σ q < σ r]
   L1' (strict lower): `(q:ℝ) < x → (σ q : ℝ) < ext σ x`    [`exists_rat_btwn` gives q < q' < x; σ q < σ q' ≤ ext]
   L3 (rational points): `ext σ (q:ℝ) = (σ q : ℝ)`.
       ≤ is L2 with r = q. ≥: if `ext σ q < σ q`, pick rational s strictly between (`exists_rat_btwn`),
       p := σ.symm s; σ p = s < σ q ⇒ p < q ⇒ by L1 `s ≤ ext σ q`, contradiction.
   L4: `StrictMono (ext σ)`: x < y ⇒ rationals x < p < q < y (`exists_rat_btwn` twice);
       `ext σ x ≤ σ p < σ q ≤ ext σ y` by L2, monotonicity, L1.
   L5 (composition): `ext σ (ext τ x) = ext (τ.trans σ) x`   (note `(τ.trans σ) q = σ (τ q)`).
       ≤ : `csSup_le`; an element is `σ q` with `(q:ℝ) < ext τ x`; `lt_csSup_iff` (bdd, nonempty) gives
           p < x with `(q:ℝ) < τ p`, so q < τ p, `σ q < σ (τ p) ≤ ext (τ.trans σ) x` by L1.
       ≥ : `csSup_le`; an element is `σ (τ p)` with p < x; L1' gives `(τ p:ℝ) < ext τ x`; L1 for σ at the
           point `ext τ x` gives `σ (τ p) ≤ ext σ (ext τ x)`.
   L6 (identity): `ext (OrderIso.refl ℚ) x = x`.
       ≤ : `csSup_le`, elements are q < x. ≥ : `le_of_forall_rat_lt_imp_le` + L1.
   L7: `extIso σ : ℝ ≃o ℝ` with toFun `ext σ`, invFun `ext σ.symm`; left_inv: L5 then
       `OrderIso.self_trans_symm` and L6; right_inv: `OrderIso.symm_trans_self`; map_rel_iff' := L4.le_iff_le.

S4. Action on ℚ: `act g : ℚ ≃o ℚ := e.symm.trans ((lexMul hL g).trans e)`, i.e. `act g q = e (lexMul g (e.symm q))`.
   - `act 1 = OrderIso.refl ℚ` (OrderIso.ext; simp).
   - `act (g*h) = (act h).trans (act g)` (ext q; `e.symm_apply_apply`; S1 composition).

S5. Assemble: `ρ g := extIso (act g)`, `N := ((e (toLex (1, 0)) : ℚ) : ℝ)`.
   (b) rewrite `act 1`, L6. (c) rewrite `act (g*h)`, L5.
   Key: `ρ g N = ((e (toLex (g, 0)) : ℚ) : ℝ)` by L3 and `e.symm_apply_apply`, `mul_one`.
   (d) `Rat.cast_lt`, `e.lt_iff_lt`, `Prod.Lex.toLex_lt_toLex` : `g < h ∨ g = h ∧ (0:ℚ) < 0`; `lt_irrefl`.
   (a) if `ρ g = ρ h` then `ρ g N = ρ h N`; by (d) neither `g < h` nor `h < g`; `le_antisymm`/`lt_trichotomy`.

## Mathlib facts verified by grep (pinned Mathlib of the checker)
- `Order.iso_of_countable_dense` (Mathlib/Order/CountableDenseLinearOrder.lean:245; implicit α β).
- `Prod.Lex.toLex_le_toLex`, `Prod.Lex.toLex_lt_toLex`, `Prod.Lex.le_iff`, `Prod.Lex.lt_iff`,
  DenselyOrdered / `noMaxOrder_of_right` (+ to_dual) instances (Mathlib/Data/Prod/Lex.lean).
- `exists_rat_btwn`, `exists_rat_gt`, `exists_rat_lt`, `le_of_forall_rat_lt_imp_le`
  (Mathlib/Algebra/Order/Archimedean/Basic.lean); `Rat.cast_lt`, `Rat.cast_le` (Data/Rat/Cast/Order.lean).
- `le_csSup`, `csSup_le`, `lt_csSup_iff` (Order/ConditionallyCompleteLattice/Basic.lean).
- `OrderIso.lt_iff_lt`, `OrderIso.self_trans_symm`, `OrderIso.symm_trans_self` (Order/Hom/Basic.lean),
  `StrictMono.le_iff_le`, `mul_right_inj`, `Function.Injective.countable`.
- No Countable instance for `Lex` was found by grep: supply it by hand (S2).

## Where the difficulty is
- Only bookkeeping: casts ℚ → ℝ inside the set-builder (keep the set as an image of an explicit predicate so
  `rintro _ ⟨q, hq, rfl⟩` works), and `Lex`/`toLex`/`ofLex` unfolding in S1 (use `Lex.rec`/`Prod.Lex.toLex_le_toLex`
  after `obtain ⟨a, q⟩ := ofLex p`). Universe of `G : Type*` is harmless (ℝ, ℚ in Type 0, Cantor iso polymorphic).
- Do not try to build the action on ℝ directly from `G ×ₗ ℝ`: that order is not conditionally complete.
- Statement file imports only five Mathlib modules; the proof file may add `import Mathlib` after the statement import.

## Evidence
Standard theorem (dynamic realization; e.g. Navas, Deroin-Navas-Rivas, Prop. 1.1.8); the argument above is a
complete proof, every step checked by hand (L3 and L5 are the only non-trivial points and use only density of ℚ
and surjectivity of σ, τ).

## Size estimate
150-220 lines of Lean, compile well under a minute. Expected build time for a strong Lean engineer: 1-1.5 h.
