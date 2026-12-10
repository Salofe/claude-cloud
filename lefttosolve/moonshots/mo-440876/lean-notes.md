# mo-440876 Lean notes (phase 1)

Working file: /root/oma/.oma/formal-conjectures/scratch_mo440876_p1.lean (scratch, ephemeral checkout root);
durable copy: Phase1.lean in this folder (statement with its sorry at the top, then namespace OMA.Helpers).
Compile: `/root/leanrun.sh <file> 4000 600` (about 8 s after Mathlib is cached). Status 04:27 UTC: compiles, no errors.

## Proved (all in OMA.Helpers, names prefixed m4408)

(a) basics, FreeC2 n = Monoid.CoprodI (fun _ : Fin n => Multiplicative (ZMod 2))
- `m4408sig n i` := CoprodI.of (ofAdd 1); `m4408sig_mul_self`, `m4408sig_ne_one`, `m4408sig_order` (= 2).
- `m4408_order_two` (x*x=1, x≠1 -> orderOf x = 2), `m4408_conj_order` (orderOf (u*x*u⁻¹) = 2).
- `m4408_c2_cases` (x = 1 or x = ofAdd 1 in Multiplicative (ZMod 2)).
- `m4408c2hom k hk : Multiplicative (ZMod 2) →* K`, `m4408lift k hk : FreeC2 n →* K` (from k i with k i * k i = 1),
  `m4408lift_sig` (value on the generator).
- `m4408_induction` (motive 1, motive x -> motive (sig i * x)), `m4408_gen_list` (g = (L.map sig).prod).

(b) certificate (note 4 of NOTES.md), for G a group, A an AddCommGroup, θ : G →* Perm (X × A):
- `m4408_cert_closure`: if every s ∈ S acts on {x0} × A by a translation, so does every h ∈ closure S.
- `m4408_cert_conj`: then θ (h*s*h⁻¹) (x0,0) = θ s (x0,0) for h ∈ closure S, s ∈ S.
- `m4408_cert_list θ x0 l hl hinj`: if each list element translates the fibre over x0 and the values
  θ (l.get i) (x0,0) are pairwise distinct, then the non-conjugacy clause of the statement holds.
- skew products: `m4408skew pi c h` = (x,v) ↦ (pi x, v + c x) (needs pi∘pi = id, c (pi x) + c x = 0),
  `m4408theta pi c h : FreeC2 n →* Perm (X × A)`, `m4408theta_sig`, `m4408theta_transl` (commutes with translations),
  `m4408theta_fix` (θ g (x0,0) = (x0,a) -> ∀ v, θ g (x0,v) = (x0,v+a)).  So for a billiard: X = vertices of R,
  pi i = move along the i-edge if inside R else stay, c i x = indicator of mirror (x,i) in A = (mirror → ZMod 2).

(c) `m4408good l` := (∀ s ∈ l, orderOf s = 2) ∧ non-conjugacy clause. `m4408good_map` (any φ : G ≃* G),
  `m4408_conj_invariant` (g good -> u*g*u⁻¹ good), `m4408_of_good` (∀ g good -> the statement's body).

(d) `m4408_test`: s0 s1 s0 s1 = s0 * (s1 s0 s1) in FreeC2 2 is good, X = Fin 2, A = ZMod 2 × ZMod 2,
  values computed by `simp only [θ, map_mul, Equiv.Perm.mul_apply, m4408theta_sig]; decide`.

## How to resume / phase 2
- Phase 2 needs plan.md (PROOF COMPLETE): a construction, for every g, of a list and a certificate (X, pi, c, x0).
- Final file: proofs/mo-440876.lean = `import OMAStatements.S_mo_440876`, `import Mathlib`, then the helpers
  (without the statement), then `theorem OMA.solution : type_of% @OMA.S_mo_440876.main := m4408_of_good ...`.
