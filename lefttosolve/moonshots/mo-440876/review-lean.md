# mo-440876 Lean disproof: skeptical review (10 Dec 2026)

**Verdict: CONFIRMED**

File: lefttosolve/push/built/mo-440876/proof.lean (1151 lines).

## 1. Shape and hygiene
- Imports: `import OMAStatements.S_mo_440876`, `import Mathlib` only.
- Final declaration: `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440876.main)`. It is outside every namespace.
- Statement file byte-identical to upstream main (`curl raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/mo-440876.lean | diff`: no differences).
- Grep for set_option, attribute, `@[`, local, instance, notation, hiding, universe, sorry, axiom, native, implemented_by, extern, unsafe, macro, elab found nothing. The only `open`s are `open OMA.S_mo_440876` (namespace, not hiding) and `open Classical in` on the noncomputable fold def (it only affects decidability of the `if`). All helpers carry fresh `m4408*` names. Nothing redefines FreeC2, orderOf, Subgroup.closure, List.get or Monoid.CoprodI.

## 2. Official pipeline (rerun)
- lint + check.sh: `"verdict": "accepted", "reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound"`. Times: lint 1.06, build 4.22, lean 16.41, total 22.49 s.
- Statement + proof (both import lines stripped) + `#print axioms OMA.disproof` run through /root/leanrun.sh in the pinned FC: `'OMA.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]` (rc=0, 15 s). No sorryAx: the statement's `sorry` does not leak, because only the type of `main` is used.

## 3. Logical chain (statements of the lemmas)
`OMA.disproof`: assume `main`, instantiate n = 4, g = `m4408lp m4408wL` (the product of generators for [0,1,0,1,2,3,1,0,3,2,3,2] = a b a b c d b a d c d c). That gives an ARBITRARY list l with order-2 entries, product w, pairwise non-conjugate entries. Then:
- `m4408_fold_fix l hl`: for any list of order-2 elements, the fold action `m4408phi (closure l)` fixes 1 under l.prod. It uses Lemma A (`m4408_refl_of_order`: order 2 implies conjugate of a generator, proved via the CoprodI normal form) and B2 (a reflection in H fixes the base point).
- `m4408_lemmaC H`: for ANY subgroup H, if `m4408phi H w 1 = 1` then every generator lies in H. Its proof is the general soundness theorem `m4408dfs_sound` (by induction on the word, case split on whether each wall is in H, matching the two Bool branches) plus the closed kernel computation `m4408dfs_w`.
- `m4408_lemmaD`: for any list l of order-2 elements with rho(l.prod) = 1 in S4, closure(l) containing all generators, and pairwise non-conjugate entries, derive False. Steps: closure = whole group, so entries with the same generator type are conjugate in closure(l). The conjugator (P m')⁻¹ P m was checked by hand. Hence at most 4 entries. Each entry maps to a transposition. A product of 1 or 3 transpositions is never 1. For 0, 2 or 4 transpositions with product 1, a nontrivial subset of {0,1,2,3} is invariant under all of them, and therefore under rho(closure l). That subset would then be invariant under rho(a)=(23), rho(b)=(12) and rho(d)=(03), which together generate a transitive group (`m4408fin_final`): contradiction. The length-0 case works too: the closure is trivial, contradicting htop.
- `m4408rho_w`: rho(w) = 1 by `decide` on an explicit closed product of 12 swaps. It is a closed claim and the kernel checked it; I did not recompute it by hand.
Nothing proves a weaker claim: the list is universally quantified (it comes from `h`), lemmaC holds for every subgroup, and lemmaD holds for every list.

## 4. Kernel computations
- `m4408dfs_w : m4408dfs m4408wL.reverse [] [] [] = true` (decide +kernel) is a closed Bool term over Fin 4 lists. Its meaning comes from `m4408dfs_sound`, which is proved for arbitrary H, Y, K, bw, iw, so the Boolean search is soundly tied to the claim "the fold fixes 1 implies all generators are in H". The initial hypotheses (bw, iw empty) are discharged by simp.
- `m4408fin2/3/4` (decide +kernel) and `m4408fin1`, `m4408trn`, `m4408fin_final`, `m4408rho_w` (decide) are closed statements over Fin 6, Fin 4, Bool and Perm (Fin 4).

## Residual risks
None found. Minor: two unused-variable linter warnings (harmless).
