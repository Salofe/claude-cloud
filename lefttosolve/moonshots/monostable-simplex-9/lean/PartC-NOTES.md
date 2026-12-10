# Part C (certificates) -- DONE (10 Dec, ~02:40 UTC)

File: lean/PartC.lean (120 kB). Proves `pattern_impossible` with exactly the Interface.lean type; no sorry.
Compile: 502 s wall via /root/leanrun.sh (pinned Mathlib of /root/oma/.oma/formal-conjectures), peak anonymous
memory 4.2 GB, only linter warnings. Axioms of pattern_impossible: [propext, Classical.choice, Quot.sound].
Shared definitions copied verbatim: dot, parentOf, ancAux, anc, gen.

Structure:
- Generic layer: list-encoded upper triangular integer matrices, `ms9C_F` (quadratic form), fraction-free
  elimination `ms9C_elim` with `a F(U) = (a t0 + r.t)^2 + F(elim)`, checker `ms9C_pd`, soundness `ms9C_pd_sound`
  (F >= 0, and F = 0 -> t = 0). Pattern matrix `ms9C_patU p y` (= 2 sum y_m t_m (t_m - t_par), t_0 eliminated) with
  evaluation lemma `ms9C_F_patU`.
- Weights: 4862 weight vectors in Lean `gen 9` order (C-src/W.json, from certs10.json via C-src/mirror.py, a Python
  mirror of the Lean checker; all weights 1..80), packed base 128 (low digit = y_1) in tables ms9C_W0..ms9C_W32.
- Kernel check: 33 theorems `ms9C_chunk<k>` (150 patterns each, `decide +kernel`, ~15 s each);
  `ms9C_G k` = gen 9 minus first 150 k; `ms9C_step` chains them; `ms9C_G_end : ms9C_G 33 = []`; result `ms9C_gen_ok`.
- Real part: `ms9C_form` (t with sum 0: weighted form >= 0, = 0 only for t = 0) and `pattern_impossible`
  (sum the form over the 9 coordinates, swap sums, every term <= 0 by the hypothesis).
- Negative control: ms9C_check on the first pattern with y_4 set to 0 evaluates to false (kernel).

Regenerate: python3 C-src/gen.py 150 '' out.lean (expects base.lean/final.lean/W.json in the scratchpad mono/C dir;
copies kept here as C-src/*.lean.txt). Pending: nothing.
