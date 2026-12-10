# plan-mo-83962 — PROVE (easy induction; statement likely to be flagged as trivial)

Statement file: lefttosolve/push/triage/snipe_statements/mo-83962.lean, namespace `OMA.S_mo_83962`.

## Exact formal claim
`main : ∀ n k : ℕ, 2 * k ≤ n → P n k 1 = (n.choose k : ℝ)` where (structural recursion on the first argument)
```
P 0 0 _ = 1,  P 0 (k+1) _ = 0,
P (n+1) k q = let prev := if k = 0 then 0 else P n (k-1) q
              if 2*k+2 ≤ n+1 then q*prev + q⁻¹ * P n k q
              else if 2*k+1 = n+1 then q*prev + (1/2)*(1+q⁻¹) * P n k q
              else if 2*k = n+1 then 2*prev else 0
```
Only q = 1 matters: `(1:ℝ)⁻¹ = 1`, `(1/2)*(1+1) = 1`. No junk issues: the hypothesis `2*k ≤ n` keeps every
recursive call inside the range where the induction hypothesis applies (checked below), and the `else 0` branch is
unreachable under `2*k ≤ n+1`.

## Numeric evidence
Python with exact fractions, the Lean recursion verbatim: `P n k 1 = C(n,k)` for all n < 60, 2k ≤ n. True.

## Proof (induction on n, k generalized)
`intro n; induction n with | zero => .. | succ n ih => ..`, each with `intro k hk`.
1. n = 0: `hk : 2*k ≤ 0` gives `k = 0` (`obtain rfl : k = 0 := by omega`); `simp [P]`.
2. n+1: unfold once with `rw [P]` (or `simp only [P]`); `simp only [inv_one, one_mul]` if helpful. Case on k.
   a. k = 0: `prev = 0`. Branch 1 (`2 ≤ n+1`): value `1*0 + 1 * P n 0 1 = P n 0 1 = C(n,0) = 1` by `ih 0 (by omega)`;
      `C(n+1,0) = 1`. Branch 2 (`1 = n+1`, i.e. n = 0): `1*0 + (1/2)*(1+1) * P 0 0 1 = 1`. Branch 3 (`0 = n+1`) impossible.
   b. k = j+1: `prev = P n j 1 = C(n,j)` by `ih j (by omega)` (from `2*(j+1) ≤ n+1`).
      - Branch 1 (`2*(j+1)+2 ≤ n+1`): `P n (j+1) 1 = C(n,j+1)` by `ih (j+1) (by omega)`. Sum is
        `C(n,j) + C(n,j+1) = C(n+1,j+1)`: `Nat.choose_succ_succ' n j` (Mathlib/Data/Nat/Choose/Basic.lean:66).
      - Branch 2 (`2*(j+1)+1 = n+1`, n = 2j+2): same IH (`2*(j+1) ≤ n`), coefficient `(1/2)*(1+1) = 1`, same Pascal identity.
      - Branch 3 (`2*(j+1) = n+1`, n = 2j+1): value `2 * C(2j+1, j)`. Goal `C(2j+2, j+1) = 2*C(2j+1,j)`:
        `Nat.choose_succ_succ' (2j+1) j` then `Nat.choose_symm_half j : (2*j+1).choose (j+1) = (2*j+1).choose j`
        (Mathlib/Data/Nat/Choose/Basic.lean:206); `subst`/`obtain rfl : n = 2*j+1 := by omega` first.
      - Branch 4: contradiction, `omega` (2k ≤ n+1 forces one of the three conditions).
3. Mechanics: after `rw [P]` use `split_ifs with h1 h2 h3` (the `if k = 0` inside `prev` is resolved by
   `cases k` beforehand plus `simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel]`). Rewrite with the
   IH, then `push_cast [Nat.choose_succ_succ']` and `ring` / `norm_num`. Keep casts in ℝ: state the Pascal step as
   `((n+1).choose (j+1) : ℝ) = n.choose j + n.choose (j+1)` via `exact_mod_cast Nat.choose_succ_succ' n j`.

## Difficulty / size
None mathematically. Only care: the shape produced by unfolding `P (n+1) k 1` (a `let` plus nested ifs; use
`dsimp only` to zeta-reduce) and `k - 1` at `k = j+1` (`Nat.add_sub_cancel`). About 40-60 lines, check time seconds.

## Flag risk
High. The MathOverflow question asks whether these polynomials have a name; the statement formalizes only the
asker's side remark `P_{n,k}(1) = C(n,k)`, an immediate induction. Reviewers may reject it as trivial.
