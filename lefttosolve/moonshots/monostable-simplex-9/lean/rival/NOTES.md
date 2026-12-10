# Bridges to the rival statements (10 Dec, finished ~02:20 UTC)

Each `proof-<PR>.lean` is self-contained: `import Mathlib`; our development in
`OMA.Physics.MonostableSimplexNine` (Interface/Assembly definitions, the finished PartA.lean proof of
`exists_gradients`, Part B and Part C as `sorry` between marker lines, `no_falling_tree`, `not_main`, and the
bridge core `ms9R_no_unique`); then the rival statement copied verbatim (checked by script: the block is an exact
substring of stmt-<PR>.lean, ending just before `theorem main`); then the bridge in the rival's namespace.

| PR | theorem | compile (wall) | status |
|---|---|---|---|
| 225762 | `main_proved : ¬ ∃ v : Fin 10 → Vec9, IsMonostable v` (main is already a negation) | ~10 s | done modulo B, C |
| 238900 | `disproof : ¬ ∃ v : Vertices, Nondegenerate v ∧ Monostable v` | ~11 s | done modulo B, C |
| 235781 | `disproof : ¬ ∃ v : Fin 10 → V, Nondegenerate v ∧ Monostable v` | ~10 s | done modulo B, C |
| 227407 | `disproof : ¬ (main's proposition, written out)` | ~9 s | done modulo B, C |
| 226041 | `disproof : ¬ ∃ v u, AffineIndependent ℝ v ∧ BarycentricGradients v u ∧ ∃! i, StableFacet u i` | ~9 s | done modulo B, C |

Only sorries left in every file: `exists_preorder` (Part B) and `pattern_impossible` (Part C).
`#print axioms` on each final theorem: propext, sorryAx, Classical.choice, Quot.sound (sorryAx = B, C only).
No double quotes, no hash commands in code (the `#` lines are markdown headings inside the rivals' own docstrings).

## Method
- `ms9R_no_unique v hv r (hr : ∀ i, StableFacet v i → i = r) : False` (exists_gradients + no_falling_tree).
- For each geometric rival: our `StableFacet` (on the plain-function copy `ms9R_plain v`, l c ↦ v l c) implies the
  rival's stability with the same weights; EuclideanSpace inner via `PiLp.inner_apply`; affine independence
  transported by `AffineIndependent.map'` along `WithLp.linearEquiv 2 ℝ (Fin 9 → ℝ)`.
  - 238900: `LinearIndependent` of `v (j+1) - v 0` -> `affineIndependent_iff_linearIndependent_vsub` at 0 via the
    injective reindexing {x // x ≠ 0} -> Fin 9, x ↦ x - 1 (`LinearIndependent.comp`).
  - 235781: orthogonality to `v j - p`: decompose `v j - p = ∑_{l ≠ i} w l • (v j - v l)`, `inner_sum`.
  - 227407: weights `c j = w (k.succAbove j)`, `Fin.sum_univ_succAbove`.
- 226041: no geometry needed: `no_falling_tree` applied directly to their `u` (sum zero is their first clause;
  injectivity from their equations at (i,i,j) and (j,i,j): 1 vs -1).

## Resume / final assembly
When PartB.lean and PartC.lean are final, run (it rewrites the files in place, idempotent):
  python3 -I assemble.py ../PartB.lean ../PartC.lean proof-225762.lean proof-238900.lean proof-235781.lean proof-227407.lean proof-226041.lean
It replaces the text between `-- MS9-PART-B-BEGIN/END` and `-- MS9-PART-C-BEGIN/END` by the part file's
declarations not already declared in the proof file (shared definitions are skipped; doc comments, attributes and
`set_option ... in` stay glued to their declaration). Tested with sorry stand-ins (compiles) and with the PartB draft
(text only). Then recompile each file with /root/leanrun.sh (Part B/C kernel chunks dominate the time and memory) and
re-run print axioms: expect only propext, Classical.choice, Quot.sound.
Source pieces (ephemeral): scratchpad mono/R/ (ours.body, r<PR>.tail).
