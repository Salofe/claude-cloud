# Part C (certificates) -- status log

## 10 Dec ~02:40 UTC
- Generic layer (all proved, compiles): list-encoded upper triangular integer matrices, `ms9C_F` (quadratic form),
  fraction-free elimination `ms9C_elim` with identity `a F(U) = (a t0 + r.t)^2 + F(elim)`, checker `ms9C_pd`
  and soundness `ms9C_pd_sound` (F >= 0 and F = 0 -> t = 0). Pattern matrix `ms9C_patU p y` (2 sum y_m t_m (t_m - t_par),
  t_0 eliminated) with evaluation lemma `ms9C_F_patU`.
- Real part proved (`ms9C_form`, `pattern_impossible` from `ms9C_gen_ok`): compiles in ~8 s with `ms9C_gen_ok` sorried.
- Weights: scratchpad mono/C/W.json (order of Lean `gen 9`, from certs10.json via mirror.py, which checks every
  pattern with a Python mirror of the Lean checker; negative control rejected). Packed base 128, low digit = y_1.
- Kernel cost: ~0.1 s and ~13 MB per pattern inside one decide; 500 patterns > 5 GB. Chunks of 200 (25 theorems,
  ~2.8 GB peak, ~25 s each). `ms9C_G k` = gen 9 with 200 k dropped; `ms9C_step` chains chunks; `ms9C_G 25 = []`.
- Generator: scratchpad mono/C/gen.py 200 '' out.lean (base.lean + tables + chunks + final.lean).

## How to resume
Regenerate with gen.py, compile with /root/leanrun.sh (one Lean process; never above 6000 MB).
