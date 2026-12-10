# mo-440876 Lean notes

## STATUS 05:02 UTC: DISPROOF COMPLETE AND OFFICIALLY ACCEPTED
- plan.md (COUNTEREXAMPLE w = ababcdbadcdc in W_4) formalized in full: `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440876.main)`.
- Final file: Disproof.lean in this folder (= /root/omaL/proofs/mo-440876.lean, 1151 lines incl. phase-1 helpers);
  official check: lint ok, check.sh verdict accepted (kernel accepted; axioms within propext, Classical.choice,
  Quot.sound), 25 s total; overlap_check 0 of 554 lines, VERDICT OK.  Staged: lefttosolve/push/built/mo-440876/
  (proof.lean + meta.json, kind onmain, lease 50315026-08ff-40e6-b7a4-e51e11a44df2).  NOT filed (main session files).
- Phase2_with_statement.lean = iteration file (statement with sorry on top).
- Structure (namespace OMA.Helpers): m4408rd (free reduction) + m4408rd_spec; m4408_refl_of_order (Lemma A: order 2
  -> p⁻¹ σ_i p); m4408F / m4408phi / m4408phi_B1 / m4408phi_B2 / m4408stab / m4408_fold_fix (Lemma B, fold along the
  walls in H); m4408dfs + m4408dfs_sound + m4408dfs_w (decide +kernel, 2300 DFS nodes) + m4408_lemmaC; m4408rho to
  Perm (Fin 4), m4408tr (6 transpositions), m4408fin1..4 and m4408fin_final (decide), m4408_lemmaD.
- Note: my reduction scheme below (Lemma C there = C_n membership) fails exactly at this w (algo asserts 'LemmaC
  fails' on it), consistent with the counterexample.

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

(e) general DELETION CERTIFICATE (04:34, compiles): a word is `W : List (Fin n × Bool)` (true = deleted letter).
- `m4408wprod W` (product of all letters), `m4408kept W` (kept letters), `m4408refls p W` (list: p_t * sig x_t * p_t⁻¹
  at each deleted position, p_t = p * kept prefix), `m4408conjs p W` (the pairs (p_t, x_t)), `m4408_wprod_eq`.
- `m4408coc pi i x` = Pi.single (x, i) 1 if pi i x = x else 0 (A = X × Fin n → ZMod 2, marks EVERY fixed pair),
  `m4408thD pi hpi` the resulting action, `m4408thD_refl` (value of a reflection at (x0,0) = single (v, i) 1,
  v = (θ p⁻¹ (x0,0)).1, the point reached by walking the letters of p from x0).
- `m4408_deletion_cert pi hpi x0 W hk hfix hnd : m4408good (m4408refls 1 W) ∧ (m4408refls 1 W).prod = m4408wprod W`
  with hk: kept product = 1; hfix: each deleted letter sits at a fixed point of its involution (walking the kept
  prefix from x0 in X); hnd: the pairs (point, letter) are Nodup.  X is ANY type with DecidableEq and involutions.
  So a plan only has to supply, for each g: a flagged word W with product g, a W_n-set X (e.g. X = FreeC2 n with
  the billiard pi i v = if v ∈ R ∧ v*sig i ∈ R then v*sig i else v for a Finset R), and prove hk, hfix, hnd.

(f) reduced words (04:40, compiles): `m4408lp L` = product of a letter list; `m4408wd` (Mathlib CoprodI.Word of a
  reduced list); `m4408red_inj` (reduced lists (List.IsChain (· ≠ ·)) with equal products are equal),
  `m4408red_ne_one`, `m4408lp_cons`, `m4408lp_append`, `m4408_exists_red` (every g has a reduced list),
  `m4408_exists_cycred` (every g is conjugate (u * g * u⁻¹) to a cyclically reduced list: length ≤ 1 or head ≠ last).

(g) `m4408good_hom φ hφ l hl` : good lists transport along injective group homs (subgroup embeddings).

## Math observations from computation (Lean agent, 04:30-04:36; scripts in scratchpad mo440876/)
- Folding view: with X = any W_n-set, kept letters may also bounce; the folded (Stallings) graph of a valid
  configuration is a tree billiard R with loops, so this is the general case, and it is MORE than the no-kept-bounce
  billiard: g = abacad (n=4) has no no-kept-bounce billiard on any rotation of its reduced word, but
  W = a b̂ a ĉ â d̂ (hats deleted) works with X = one point: list [aba, c, a, d] (a free basis of W_4).
- Every reduced word itself (no rotation, no conjugation, no extra letters) admits a valid deletion set:
  checked all reduced words n=3 up to length 10 and n=4 up to length 9 (fold.py; Stallings folding check).
- Moreover some MINIMAL deletion set (size = reflection length, Dyer) is always valid (n=3 len<=10, n=4 len<=8), but
  not every minimal one (n=3 len 8: abab c bac, D={0,1,4,7} gives a, b, (ab)c(ab)⁻¹, c: conjugate). No lexicographic
  tie-break rule (lexmin/lexmax/revlex) is always valid.

## A reduction scheme found by the Lean agent (04:45-05:00; script lean_agent_algo.py in this folder)
Induction on word length over ALL n at once, using reflection subgroups of finite index ("billiard on R"):
- R finite subtree of the Cayley tree containing 1, mirrors M = edges (v, x) with v ∈ R, v·x ∉ R, k = |M|,
  φ : W_k → W_n, mirror (v,x) ↦ v x v⁻¹.  If the billiard walk of the reduced word w of g (letters move along
  edges inside R, bounce at mirrors) returns to 1, then g = φ(β) where β = sequence of mirrors bounced (the same
  algebra as m4408_wprod_eq), and |β| = |w| - (number of moves) < |w| if the walk moves at least once.
- Transport of certificates (no injectivity of φ needed): a deletion certificate (X', pi', flagged word W') for β
  in W_k gives one for g in W_n: X = X' × R, letter x at (y, v): move to (y, v·x) if v·x ∈ R, else act by pi'_(v,x)
  on y; flagged word = W' with each mirror letter (v,x) replaced by v x v⁻¹ (only the middle x carries the flag).
  Fixed pairs ((y,v),x) ↔ (y, mirror) injectively, so Nodup transfers.  So: g good if β good, |β| < |w|.
- Case split for cyclically reduced w (conjugation invariance first), m = |w| ≥ 2:
  (1) all letters distinct: list = the letters (X = one point, all deleted).
  (2) some letter a has even count ≥ 2: R = {1, a} (walk = parity of a's): returns, moves.
  (3) all counts odd and some pair a,b has π_ab(w) (delete other letters, reduce) = (ab)^{±j}, j ≥ 2: R = the
      alternating a,b path through 1 with j vertices (D∞ acts through D_j, t^j trivial): returns, moves.
  (3') some letter a occurs exactly once, w = A a B: g = (A a A⁻¹)(A B); AB lives in W_{S∖a}; certificate of AB
      with a acting trivially, then prepend A, â, A⁻¹. (Valid in all cases, shorter.)
  (4) REMAINING (all counts odd, all pairs π_ab(w) ∈ {ab, ba}): Lemma C (UNPROVEN, checked: n=3 len<=13,
      n=4 len<=10, n=5 len<=8 incl. non-cyclically-reduced words): w admits a deletion of one occurrence of each
      letter with the kept letters reducing to 1 (X = one point).  (4) is the only gap of this scheme.
- End-to-end test of the full recursive algorithm (Stallings-fold check of the final list): every reduced word
  n=3 len<=11, n=4 len<=9, random n=3 len 24 and n=5 len 20 (300 each): all valid.
- If Lemma C gets a proof, the Lean work is: (i) certificate transport along a billiard R (X = X' × FreeC2 n or a
  subtype), (ii) the case analysis on counts/pair projections, (iii) an induction on length over all n.  Estimated
  several hours of Lean.

## How to resume / phase 2
- Phase 2 needs plan.md (PROOF COMPLETE): a construction, for every g, of a list and a certificate (X, pi, c, x0).
- Final file: proofs/mo-440876.lean = `import OMAStatements.S_mo_440876`, `import Mathlib`, then the helpers
  (without the statement), then `theorem OMA.solution : type_of% @OMA.S_mo_440876.main := m4408_of_good ...`.
