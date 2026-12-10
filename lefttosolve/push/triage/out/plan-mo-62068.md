# plan mo-62068 -- DISPROVE (OMA.disproof : not main), ~20 lines

## Exact formal claim
`main : exists add : VarFun -> VarFun -> VarFun,
  (forall u v, (add u v).a = min u.a v.a /\ (add u v).b = max u.b v.b) /\
  exists G : AddCommGroup VarFun, exists _ : Module R VarFun (w.r.t. G), forall u v, u + v = add u v`
where `VarFun` = (a b : R, hab : a < b, f : Icc a b -> R, hf : f is the restriction of some g with
ContDiffOn R 1 g (Icc a b)).

## Why it is false (genuine mathematics, not a slip)
A group has a neutral element z. For every u: u + z = u, hence u.a = (add u z).a = min u.a z.a,
i.e. u.a <= z.a for EVERY u. But VarFun contains elements with arbitrary left endpoint
(the zero function on [z.a + 1, z.a + 2]). Contradiction. (This is exactly the asker's suspicion:
the domain can never shrink, so there is no identity/inverse.) The Module structure is irrelevant.

## Lean proof (numbered)
1. `intro h; obtain <add, hadd, G, _M, hG> := h`  then `letI := G`.
2. `set z : VarFun := 0` (the zero of G).
3. Build `u : VarFun := { a := z.a + 1, b := z.a + 2, hab := by linarith, f := fun _ => 0,
   hf := <fun _ => 0, contDiffOn_const, fun _ => rfl> }`.
4. `have h1 : u + 0 = u := add_zero u`.
5. `have h2 := (hadd u 0).1`  --  `(add u 0).a = min u.a (0:VarFun).a`.
6. Rewrite `add u 0` as `u + 0` using `(hG u 0).symm`, then `h1`:
   get `u.a = min u.a z.a`; `u.a = z.a + 1` definitionally (use `show`/`simp only` on the structure
   projection), and `min (z.a + 1) z.a = z.a` (`min_eq_right (by linarith)`), so `z.a + 1 = z.a`,
   `linarith` closes.

## Pitfalls
- The instance binder: after `obtain`, use `letI : AddCommGroup VarFun := G` before writing `0`/`+`;
  `hG` was stated under `letI := G`, so `hG u 0 : u + 0 = add u 0` elaborates with the same instance
  (if `rw` complains about instance mismatch, use `have := hG u 0; simp only [...] at this` or
  `calc`/`Eq.trans` with `congrArg VarFun.a`).
- `contDiffOn_const` exists in Mathlib (`ContDiffOn 𝕜 n (fun _ => c) s`).
- Proof-file header: `import OMAStatements.S_mo_62068`, theorem
  `OMA.disproof : ¬ (type_of% @OMA.S_mo_62068.main)`.

## Risk
Mathematically certain. Flag risk for the STATEMENT is medium/high: reviewers may judge the
positive claim as trivially false (one-line refutation).
