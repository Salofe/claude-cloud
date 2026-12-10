import sys, pickle, re
from math import factorial, comb
W=int(sys.argv[1]); pk=sys.argv[2]; stmt=open(sys.argv[3]).read(); out=sys.argv[4]
tag={5:'184542',6:'184543'}[W]
d=pickle.load(open(pk,'rb'))
K=d['K']; DEG=W  # degree = W
n=2**W
rows=sorted(set(tuple(K[s]) for s in K))
tidx={r:i for i,r in enumerate(rows)}
typ=[[tidx[tuple(K[(u,v)])] for v in range(n)] for u in range(n)]
# L1 = number of successors
def bits(c): return [(c>>(W-1-j))&1 for j in range(W)]
B=[bits(c) for c in range(n)]
def triok(u,v,w):
    U,V,X=B[u],B[v],B[w]
    for j in range(W-2):
        if not ((U[j],U[j+1],U[j+2])<=(V[j],V[j+1],V[j+2])<=(X[j],X[j+1],X[j+2]) and (U[j],V[j],X[j])<=(U[j+1],V[j+1],X[j+1])<=(U[j+2],V[j+2],X[j+2])): return False
    return True
L1=[[sum(1 for w in range(n) if triok(u,v,w)) for v in range(n)] for u in range(n)]
D=d['D']; a1=sum(sum(r) for r in L1)
T='Row'+tag
def t(s): return s.replace('§',tag)
o=[]
w=o.append
# extract statement pieces
rec_rhs=re.search(r'\(a n : ℤ\) = (.*?)\) ∧\n',stmt).group(1)
closed_rhs=re.search(r'\(a n : ℚ\) = (.*?)\) := by',stmt).group(1)
gnum=re.search(r'noncomputable def G : PowerSeries ℚ :=\n  \((.*)\) \* \(\(1 - PowerSeries.X\)',stmt).group(1)
recstart=W+2
w(t(f'''import OMAStatements.S_oeis_a§
import Mathlib

/-!
Proof of the conjectures for A§ ((n+2) X {W} binary arrays whose 3 X 3 subblocks have rows and
columns in lexicographically nondecreasing order).

The condition `Good` of the statement only involves three consecutive rows, so splitting off the
first row (`good_cons§`) gives a transfer recursion on pairs of rows: `T (m + 1) x y` is the sum
of `T m y z` over the rows `z` with `TriOK x y z`, and `a n` is the sum of `T n x y`. On the
binary codes of rows, `TriOK` becomes a Boolean test `Vt§` (each window of three columns compares
as numbers, `TriOK_code§`), and `T` becomes the recursion `G§`.

The {n*n} pairs of codes fall into {len(rows)} types (`typ§`); for `n ≥ 0`,
`G (n + 2) u v = Sum_k Kt (typ u v) k * C(n, k)`, proved by induction using Pascal's rule and the
kernel-checked identities `step_fact§` (the successors of a pair of type `t` have coefficient
sums `Kt t k + Kt t (k + 1)`). Summing over all pairs gives `a (n + 2)` as a combination of
binomials, which expands to the closed form; `a 1` is checked directly. The recurrence and the
generating function follow by comparing coefficients.
-/

namespace OMA.Helpers

open OMA.S_oeis_a§ Finset

/-- A row of the array. -/
abbrev Row§ := Fin {W} → Fin 2

theorem good_cons§ {{m : ℕ}} (x : Row§) (B : Fin (m + 2) → Row§) :
    Good (Fin.cons x B : Fin (m + 3) → Row§) ↔ TriOK x (B 0) (B 1) ∧ Good B := by
  constructor
  · intro h
    refine ⟨?_, fun i j l hj hl => ?_⟩
    · have h1 := h 0 (0 : Fin (m + 2)).succ (1 : Fin (m + 2)).succ
        (by simp only [Fin.val_succ, Fin.val_zero])
        (by simp only [Fin.val_succ, Fin.val_zero, Fin.val_one])
      rwa [Fin.cons_zero, Fin.cons_succ, Fin.cons_succ] at h1
    · have h1 := h i.succ j.succ l.succ (by simp only [Fin.val_succ]; omega)
        (by simp only [Fin.val_succ]; omega)
      rwa [Fin.cons_succ, Fin.cons_succ, Fin.cons_succ] at h1
  · rintro ⟨h0, h⟩ i j l hj hl
    cases i using Fin.cases with
    | zero =>
      have ej : j = (0 : Fin (m + 2)).succ := Fin.ext (by
        simp only [Fin.val_succ, Fin.val_zero] at hj ⊢; omega)
      have el : l = (1 : Fin (m + 2)).succ := Fin.ext (by
        rw [ej] at hl; simp only [Fin.val_succ, Fin.val_zero, Fin.val_one] at hl ⊢; omega)
      subst ej el
      rwa [Fin.cons_zero, Fin.cons_succ, Fin.cons_succ]
    | succ i =>
      have hj0 : (j : ℕ) ≠ 0 := by simp only [Fin.val_succ] at hj; omega
      have hl0 : (l : ℕ) ≠ 0 := by omega
      obtain ⟨j', rfl⟩ : ∃ j' : Fin (m + 2), j = j'.succ :=
        ⟨j.pred (fun e => hj0 (by rw [e]; rfl)), (Fin.succ_pred _ _).symm⟩
      obtain ⟨l', rfl⟩ : ∃ l' : Fin (m + 2), l = l'.succ :=
        ⟨l.pred (fun e => hl0 (by rw [e]; rfl)), (Fin.succ_pred _ _).symm⟩
      rw [Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
      exact h i j' l' (by simp only [Fin.val_succ] at hj; omega)
        (by simp only [Fin.val_succ] at hl; omega)

instance decTriOK§ (x y z : Row§) : Decidable (TriOK x y z) := by
  unfold TriOK Lex3
  infer_instance

/-- The number of ways to continue the rows `x, y` by `m` more rows. -/
noncomputable def T§ (m : ℕ) (x y : Row§) : ℕ := by
  classical
  exact ∑ B : Fin m → Row§,
    if Good (Fin.cons x (Fin.cons y B) : Fin (m + 2) → Row§) then 1 else 0

theorem T_zero§ (x y : Row§) : T§ 0 x y = 1 := by
  classical
  unfold T§
  rw [Fintype.sum_unique, if_pos]
  intro i j l hj hl
  have := l.isLt
  omega

theorem T_succ§ (m : ℕ) (x y : Row§) :
    T§ (m + 1) x y = ∑ z : Row§, if TriOK x y z then T§ m y z else 0 := by
  classical
  unfold T§
  rw [Fintype.sum_equiv (Fin.consEquiv fun _ => Row§).symm _
    (fun p => if Good (Fin.cons x (Fin.cons y (Fin.cons p.1 p.2)) : Fin (m + 3) → Row§)
      then 1 else 0) (fun B => by simp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hv : TriOK x y z
  · rw [if_pos hv]
    refine Finset.sum_congr rfl fun B _ => if_congr ?_ rfl rfl
    rw [good_cons§]
    simp only [Fin.cons_zero, Fin.cons_one]
    exact and_iff_right hv
  · rw [if_neg hv]
    refine Finset.sum_eq_zero fun B _ => if_neg ?_
    rw [good_cons§]
    simp only [Fin.cons_zero, Fin.cons_one]
    exact fun h => hv h.1

theorem a_eq§ (n : ℕ) : a n = ∑ x : Row§, ∑ y : Row§, T§ n x y := by
  classical
  have h1 : a n = ∑ A : Fin (n + 2) → Row§, if Good A then 1 else 0 := by
    unfold a
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [h1, Fintype.sum_equiv (Fin.consEquiv fun _ => Row§).symm _
    (fun p => if Good (Fin.cons p.1 p.2 : Fin (n + 2) → Row§) then 1 else 0)
    (fun A => by simp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_equiv (Fin.consEquiv fun _ => Row§).symm _
    (fun p => if Good (Fin.cons x (Fin.cons p.1 p.2) : Fin (n + 2) → Row§) then 1 else 0)
    (fun A => by simp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold T§
  exact Finset.sum_congr rfl fun B _ => if_congr Iff.rfl rfl rfl

/-- The row with code `c`: the bits of `c`, most significant first. -/
def row§ (c : Fin {n}) : Row§ := fun j => ⟨c.val / 2 ^ ({W-1} - j.val) % 2, Nat.mod_lt _ (by norm_num)⟩

theorem row_injective§ : Function.Injective row§ := by
  decide +kernel

theorem row_bijective§ : Function.Bijective row§ := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨row_injective§, by simp⟩

theorem lex3_iff§ : ∀ a b c a' b' c' : Fin 2,
    Lex3 a b c a' b' c' ↔ 4 * a.val + 2 * b.val + c.val ≤ 4 * a'.val + 2 * b'.val + c'.val := by
  unfold Lex3
  decide

/-- The conditions of `TriOK` on the window of columns `t, t + 1, t + 2`. -/
def Win§ (u v w : Row§) (t : ℕ) (ht : t + 2 < {W}) : Prop :=
  Lex3 (u ⟨t, by omega⟩) (u ⟨t + 1, by omega⟩) (u ⟨t + 2, ht⟩)
      (v ⟨t, by omega⟩) (v ⟨t + 1, by omega⟩) (v ⟨t + 2, ht⟩) ∧
    Lex3 (v ⟨t, by omega⟩) (v ⟨t + 1, by omega⟩) (v ⟨t + 2, ht⟩)
      (w ⟨t, by omega⟩) (w ⟨t + 1, by omega⟩) (w ⟨t + 2, ht⟩) ∧
    Lex3 (u ⟨t, by omega⟩) (v ⟨t, by omega⟩) (w ⟨t, by omega⟩)
      (u ⟨t + 1, by omega⟩) (v ⟨t + 1, by omega⟩) (w ⟨t + 1, by omega⟩) ∧
    Lex3 (u ⟨t + 1, by omega⟩) (v ⟨t + 1, by omega⟩) (w ⟨t + 1, by omega⟩)
      (u ⟨t + 2, ht⟩) (v ⟨t + 2, ht⟩) (w ⟨t + 2, ht⟩)

theorem TriOK_iff§ (u v w : Row§) : TriOK u v w ↔ ∀ t (ht : t + 2 < {W}), Win§ u v w t ht := by
  constructor
  · intro h t ht
    exact h ⟨t, by omega⟩ ⟨t + 1, by omega⟩ ⟨t + 2, ht⟩ rfl rfl
  · intro h j j' j'' h1 h2
    have ht : (j : ℕ) + 2 < {W} := by have := j''.isLt; omega
    have e1 : j' = ⟨j + 1, by clear h1 h2; omega⟩ := Fin.ext h1
    have e2 : j'' = ⟨j + 2, ht⟩ := Fin.ext (by rw [h2, h1])
    subst e1 e2
    exact h j ht

/-- Bit `t` of the code `x`, the most significant first. -/
def bt§ (x t : ℕ) : ℕ := x / 2 ^ ({W-1} - t) % 2

/-- The window test on codes. -/
def WT§ (u v w t : ℕ) : Bool :=
  decide (4 * bt§ u t + 2 * bt§ u (t + 1) + bt§ u (t + 2) ≤
      4 * bt§ v t + 2 * bt§ v (t + 1) + bt§ v (t + 2)) &&
    decide (4 * bt§ v t + 2 * bt§ v (t + 1) + bt§ v (t + 2) ≤
      4 * bt§ w t + 2 * bt§ w (t + 1) + bt§ w (t + 2)) &&
    decide (4 * bt§ u t + 2 * bt§ v t + bt§ w t ≤
      4 * bt§ u (t + 1) + 2 * bt§ v (t + 1) + bt§ w (t + 1)) &&
    decide (4 * bt§ u (t + 1) + 2 * bt§ v (t + 1) + bt§ w (t + 1) ≤
      4 * bt§ u (t + 2) + 2 * bt§ v (t + 2) + bt§ w (t + 2))

theorem Win_iff§ (u v w : Fin {n}) (t : ℕ) (ht : t + 2 < {W}) :
    Win§ (row§ u) (row§ v) (row§ w) t ht ↔ WT§ u.val v.val w.val t = true := by
  simp only [Win§, lex3_iff§, WT§, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  rfl
'''))
# Vt
conj=' && '.join(f'WT§ u v w {i}' for i in range(W-2))
w(t(f'''/-- `TriOK` on codes. -/
def Vt§ (u v w : ℕ) : Bool := {conj}
'''))
# TriOK_code proof
pieces=[]
w(t(f'''theorem TriOK_code§ (u v w : Fin {n}) :
    TriOK (row§ u) (row§ v) (row§ w) ↔ Vt§ u.val v.val w.val = true := by
  rw [TriOK_iff§]
  simp only [Vt§, Bool.and_eq_true]
  constructor
  · intro h'''))
# build nested and: ((W0 ∧ W1) ∧ W2) ...
def nest(xs):
    s=xs[0]
    for x in xs[1:]: s=f'⟨{s}, {x}⟩'
    return s
terms=[f'(Win_iff§ u v w {i} (by norm_num)).1 (h {i} (by norm_num))' for i in range(W-2)]
w(t('    exact '+nest(terms)))
pat=nest([f'h{i}' for i in range(W-2)])
w(t(f'''  · rintro {pat} t ht
    have : {' ∨ '.join(f't = {i}' for i in range(W-2))} := by omega
    rcases this with {' | '.join(['rfl']*(W-2))}'''))
for i in range(W-2):
    w(t(f'    · exact (Win_iff§ u v w {i} ht).2 h{i}'))
w('')
def lst(xs): return '[' + ', '.join(str(x) for x in xs) + ']'
typstr='[' + ',\n   '.join(lst(r) for r in typ) + ']'
L1str='[' + ',\n   '.join(lst(r) for r in L1) + ']'
Ktstr='[' + ', '.join(lst(r) for r in rows) + ']'
w(t(f'''/-- The transfer recursion on codes. -/
def G§ : ℕ → Fin {n} → Fin {n} → ℕ
  | 0, _, _ => 1
  | m + 1, u, v => ∑ w : Fin {n}, if Vt§ u.val v.val w.val then G§ m v w else 0

theorem T_eq_G§ (m : ℕ) : ∀ u v : Fin {n}, T§ m (row§ u) (row§ v) = G§ m u v := by
  induction m with
  | zero => intro u v; rw [T_zero§]; rfl
  | succ m ih =>
    intro u v
    rw [T_succ§, ← row_bijective§.sum_comp]
    simp only [G§]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ih v w]
    exact if_congr (TriOK_code§ u v w) rfl rfl

theorem a_eq_G§ (n : ℕ) : a n = ∑ u : Fin {n}, ∑ v : Fin {n}, G§ n u v := by
  rw [a_eq§, ← row_bijective§.sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← row_bijective§.sum_comp]
  exact Finset.sum_congr rfl fun v _ => T_eq_G§ n u v

/-- The type of a pair of codes. -/
def TYtab§ : List (List ℕ) :=
  {typstr}

/-- The number of continuations of a pair by one row. -/
def L1tab§ : List (List ℕ) :=
  {L1str}

/-- The binomial coefficients of each type. -/
def Kttab§ : List (List ℕ) := {Ktstr}

def typ§ (u v : Fin {n}) : ℕ := (TYtab§.getD u.val []).getD v.val 0

def L1§ (u v : Fin {n}) : ℕ := (L1tab§.getD u.val []).getD v.val 0

def Kt§ (t k : ℕ) : ℕ := (Kttab§.getD t []).getD k 0

'''))
NCH=n//8 if W==6 else 1
CH=n//NCH
def chunked(name, stmt_uv):
    # stmt_uv: statement body in terms of u v
    for i in range(NCH):
        w(t(f'''theorem {name}_c{i}§ : ∀ u v : Fin {n}, {CH*i} ≤ u.val → u.val < {CH*(i+1)} →
    {stmt_uv} := by
  decide +kernel
'''))
    cases=' ∨ '.join(f'u.val / {CH} = {i}' for i in range(NCH))
    pats=' | '.join(['h']*NCH)
    w(t(f'''theorem {name}§ (u v : Fin {n}) :
    {stmt_uv} := by
  have hu := u.isLt'''))
    if NCH==1:
        w(t(f'''  exact {name}_c0§ u v (by omega) (by omega)
'''))
    else:
        w(t(f'''  obtain {pats} : {cases} := by omega'''))
        for i in range(NCH):
            w(t(f'''  · exact {name}_c{i}§ u v (by omega) (by omega)'''))
        w('')
COMB = (W==6)
if not COMB:
    chunked('L1_fact', f'(∑ w : Fin {n}, if Vt§ u.val v.val w.val then 1 else 0) = L1§ u v')
    chunked('base_fact', f'(∑ w : Fin {n}, if Vt§ u.val v.val w.val then L1§ v w else 0) = Kt§ (typ§ u v) 0')
else:
    BB=16384
    E=[sum(r[k]*BB**k for k in range(DEG+1)) for r in rows]
    Esh=[sum((r[k+1] if k+1<=DEG else 0)*BB**k for k in range(DEG+1)) for r in rows]
    maxK=max(max(r) for r in rows)
    maxL1=max(max(r) for r in L1)
    assert n*maxK < BB and n*maxL1 < BB and 2*maxK < BB
    def pw(e): return str(BB**e)
    w(t(f'''/-- The coefficient vector of each type, packed in base {BB}. -/
def Etab§ : List ℕ := {lst(E)}

/-- The shifted coefficient vector of each type, packed in base {BB}. -/
def Eshtab§ : List ℕ := {lst(Esh)}

def E§ (t : ℕ) : ℕ := Etab§.getD t 0

def Esh§ (t : ℕ) : ℕ := Eshtab§.getD t 0

/-- The packed contribution of a successor pair. -/
def CV§ (v w : Fin {n}) : ℕ := 1 + L1§ v w * {pw(1)} + E§ (typ§ v w) * {pw(2)}

/-- The packed value the successors of a pair must add up to. -/
def RV§ (u v : Fin {n}) : ℕ :=
  L1§ u v + Kt§ (typ§ u v) 0 * {pw(1)} + (E§ (typ§ u v) + Esh§ (typ§ u v)) * {pw(2)}

theorem E_fact§ : ∀ u v : Fin {n}, E§ (typ§ u v) =
    {' + '.join(f'Kt§ (typ§ u v) {k} * {pw(k)}' for k in range(DEG+1))} := by
  decide +kernel

theorem Esh_fact§ : ∀ u v : Fin {n}, Esh§ (typ§ u v) =
    {' + '.join(f'Kt§ (typ§ u v) {k+1} * {pw(k)}' for k in range(DEG+1))} := by
  decide +kernel

theorem L1_le§ : ∀ u v : Fin {n}, L1§ u v ≤ {maxL1} := by
  decide +kernel

theorem Kt_le§ : ∀ u v : Fin {n}, ∀ k : Fin {DEG+2}, Kt§ (typ§ u v) k.val ≤ {maxK} := by
  decide +kernel
'''))
    chunked('comb_fact', f'(∑ w : Fin {n}, if Vt§ u.val v.val w.val then CV§ v w else 0) = RV§ u v')
    # Horner-form split and digit decoding
    def horner(xs):
        e=xs[-1]
        for x in reversed(xs[:-1]):
            e=f'{x} + ({e}) * {BB}'
        return e
    def horner_sum(xs):
        e=xs[-1]
        for x in reversed(xs[:-1]):
            e=f'{x} + ({e}) * {BB}'
        return e
    c='Vt§ u.val v.val w.val'
    tm=[f'(if {c} then 1 else 0)', f'(if {c} then L1§ v w else 0)']+[f'(if {c} then Kt§ (typ§ v w) {k} else 0)' for k in range(DEG+1)]
    sm=[f'(∑ w : Fin {n}, if {c} then 1 else 0)', f'(∑ w : Fin {n}, if {c} then L1§ v w else 0)']+[f'(∑ w : Fin {n}, if {c} then Kt§ (typ§ v w) {k} else 0)' for k in range(DEG+1)]
    rv=[f'L1§ u v', f'Kt§ (typ§ u v) 0']+[f'(Kt§ (typ§ u v) {k} + Kt§ (typ§ u v) {k+1})' for k in range(DEG+1)]
    w(t(f'''theorem comb_split§ (u v : Fin {n}) :
    (∑ w : Fin {n}, if {c} then CV§ v w else 0) =
      {horner_sum(sm)} := by
  rw [Finset.sum_congr rfl fun w _ => (show (if {c} then CV§ v w else 0) =
      {horner(tm)} by
    split_ifs
    · rw [CV§, E_fact§ v w]
      ring
    · simp)]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]

theorem RV_split§ (u v : Fin {n}) :
    RV§ u v = {horner(rv)} := by
  rw [RV§, E_fact§ u v, Esh_fact§ u v]
  ring

theorem digit§ (a b x y : ℕ) (ha : a < {BB}) (hb : b < {BB}) (h : a + x * {BB} = b + y * {BB}) :
    a = b ∧ x = y := by
  have e1 : a = b := by
    have h2 := congrArg (· % {BB}) h
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
    exact h2
  refine ⟨e1, ?_⟩
  subst e1
  have h3 : x * {BB} = y * {BB} := by omega
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) h3

theorem sum_le§ (u v : Fin {n}) (f : Fin {n} → ℕ) (c : ℕ) (hf : ∀ w, f w ≤ c) :
    (∑ w : Fin {n}, if Vt§ u.val v.val w.val then f w else 0) ≤ {n} * c := by
  calc (∑ w : Fin {n}, if Vt§ u.val v.val w.val then f w else 0) ≤ ∑ _w : Fin {n}, c :=
        Finset.sum_le_sum fun w _ => by split_ifs; exact hf w; exact Nat.zero_le _
    _ = {n} * c := by simp
'''))
    goals=[f'{sm[0]} = L1§ u v', f'{sm[1]} = Kt§ (typ§ u v) 0']+[f'{sm[k+2]} = Kt§ (typ§ u v) {k} + Kt§ (typ§ u v) {k+1}' for k in range(DEG+1)]
    lines=[]
    lines.append(f'theorem decode§ (u v : Fin {n}) :\n    ' + ' ∧\n    '.join(goals) + ' := by')
    lines.append(f'  have h0 := comb_fact§ u v')
    lines.append(f'  rw [comb_split§, RV_split§] at h0')
    lines.append(f'  have bX0 : {sm[0]} ≤ {n} * 1 :=\n    sum_le§ u v (fun _ => 1) 1 (fun _ => le_refl 1)')
    lines.append(f'  have bX1 : {sm[1]} ≤ {n} * {maxL1} :=\n    sum_le§ u v (fun w => L1§ v w) {maxL1} (fun w => L1_le§ v w)')
    for k in range(DEG+1):
        lines.append(f'  have bY{k} : {sm[k+2]} ≤ {n} * {maxK} :=\n    sum_le§ u v (fun w => Kt§ (typ§ v w) {k}) {maxK} (fun w => Kt_le§ v w ⟨{k}, by norm_num⟩)')
    lines.append(f'  have bL := L1_le§ u v')
    for k in range(DEG+2):
        lines.append(f'  have bK{k} : Kt§ (typ§ u v) {k} ≤ {maxK} := Kt_le§ u v ⟨{k}, by norm_num⟩')
    nd=len(sm)
    for i in range(nd-1):
        lines.append(f'  obtain ⟨e{i}, h{i+1}⟩ := digit§ _ _ _ _ (by omega) (by omega) h{i}')
    lines.append('  exact ⟨' + ', '.join([f'e{i}' for i in range(nd-1)]+[f'h{nd-1}']) + '⟩')
    w(t('\n'.join(lines)+'\n'))
    thnames=['L1_fact','base_fact']+[f'step_fact{k}_' for k in range(DEG+1)]
    for i,(nm,g) in enumerate(zip(thnames,goals)):
        proj='(decode§ u v)' + ''.join(['.2']*i) + ('.1' if i<len(goals)-1 else '')
        w(t(f'''theorem {nm}§ (u v : Fin {n}) :
    {g} := {proj}
'''))
w(t(f'''theorem top_fact§ : ∀ u v : Fin {n}, Kt§ (typ§ u v) {DEG+1} = 0 := by
  decide +kernel
'''))
for k in (range(DEG+1) if not COMB else []):
    chunked(f'step_fact{k}_', f'(∑ w : Fin {n}, if Vt§ u.val v.val w.val then Kt§ (typ§ v w) {k} else 0) =\n      Kt§ (typ§ u v) {k} + Kt§ (typ§ u v) {k+1}')
w(t(f'''theorem step_fact§ (u v : Fin {n}) (k : ℕ) (hk : k < {DEG+1}) :
    (∑ w : Fin {n}, if Vt§ u.val v.val w.val then Kt§ (typ§ v w) k else 0) =
      Kt§ (typ§ u v) k + Kt§ (typ§ u v) (k + 1) := by
  have : {' ∨ '.join(f'k = {i}' for i in range(DEG+1))} := by omega
  rcases this with {' | '.join(['rfl']*(DEG+1))}'''))
for k in range(DEG+1):
    w(t(f'  · exact step_fact{k}_§ u v'))
w('')
w(t(f'''theorem G_one§ (u v : Fin {n}) : G§ 1 u v = L1§ u v := by
  rw [← L1_fact§ u v]
  rfl

theorem G_two§ (u v : Fin {n}) : G§ 2 u v = Kt§ (typ§ u v) 0 := by
  rw [← base_fact§ u v]
  show (∑ w : Fin {n}, if Vt§ u.val v.val w.val then G§ 1 v w else 0) = _
  simp only [G_one§]

theorem G_closed§ (m : ℕ) :
    ∀ u v : Fin {n}, G§ (m + 2) u v = ∑ k ∈ range {DEG+1}, Kt§ (typ§ u v) k * m.choose k := by
  induction m with
  | zero =>
    intro u v
    rw [G_two§]
    simp [Finset.sum_range_succ]
  | succ m ih =>
    intro u v
    have h1 : G§ (m + 1 + 2) u v = ∑ k ∈ range {DEG+1},
        (∑ w : Fin {n}, if Vt§ u.val v.val w.val then Kt§ (typ§ v w) k else 0) * m.choose k := by
      show (∑ w : Fin {n}, if Vt§ u.val v.val w.val then G§ (m + 2) v w else 0) = _
      rw [Finset.sum_congr rfl fun w _ => (show (if Vt§ u.val v.val w.val then
          G§ (m + 2) v w else 0) = ∑ k ∈ range {DEG+1}, (if Vt§ u.val v.val w.val then
          Kt§ (typ§ v w) k else 0) * m.choose k by
        split_ifs
        · exact ih v w
        · simp), Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    have h2 : G§ (m + 1 + 2) u v =
        ∑ k ∈ range {DEG+1}, (Kt§ (typ§ u v) k + Kt§ (typ§ u v) (k + 1)) * m.choose k := by
      rw [h1]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [step_fact§ u v k (Finset.mem_range.mp hk)]
    rw [h2]'''))
for j in range(DEG):
    w(f'    have p{j+1} : (m + 1).choose {j+1} = m.choose {j} + m.choose {j+1} := Nat.choose_succ_succ\' m {j}')
plist=', '.join(f'p{j+1}' for j in range(DEG))
w(t(f'''    simp only [Finset.sum_range_succ, Finset.sum_range_zero, {plist},
      Nat.choose_zero_right, top_fact§ u v]
    ring
'''))
facts=' ∧\n    '.join(f'(∑ u : Fin {n}, ∑ v : Fin {n}, Kt§ (typ§ u v) {k}) = {D[k]}' for k in range(DEG+1))
w(t(f'''theorem D_facts§ :
    {facts} := by
  decide +kernel

theorem a_one§ : a 1 = {a1} := by
  rw [a_eq_G§]
  simp only [G_one§]
  decide +kernel
'''))
rhs=' + '.join(f'{D[k]} * n.choose {k}' for k in range(DEG+1))
dn=', '.join(f'd{k}' for k in range(DEG+1))
w(t(f'''theorem a_closed§ (n : ℕ) :
    a (n + 2) = {rhs} := by
  rw [a_eq_G§]
  simp only [G_closed§ n]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_add_distrib, ← Finset.sum_mul,
    zero_add]
  obtain ⟨{dn}⟩ := D_facts§
  rw [{dn}]
'''))
w('theorem ch1_§ (n : ℕ) : (n.choose 1 : ℚ) = n := by simp\n'.replace('§',tag))
for k in range(2,DEG+1):
    prod=' * '.join(['(n : ℚ)']+[f'((n : ℚ) - {i})' for i in range(1,k)])
    w(t(f'''theorem ch{k}_§ (n : ℕ) : (n.choose {k} : ℚ) = {prod} / {factorial(k)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1).choose {k} = n.choose {k-1} + n.choose {k} from Nat.choose_succ_succ\' n {k-1},
      Nat.cast_add, ih, ch{k-1}_§]
    push_cast
    ring
'''))
chs=', '.join(f'ch{k}_§' for k in range(1,DEG+1))
w(t(f'''theorem closedQ§ (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = {closed_rhs} := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [a_one§]
    norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [a_closed§]
    push_cast
    rw [{chs}]
    simp only [Nat.choose_zero_right, Nat.cast_one]
    ring
'''))
order=DEG+1
rws=', '.join(['closedQ§ n (by omega)']+[f'closedQ§ (n - {i}) (by omega)' for i in range(1,order+1)])
shows=', '.join(f'show {i} ≤ n by omega' for i in range(1,order+1))
w(t(f'''theorem recurrence§ (n : ℕ) (hn : {recstart} ≤ n) :
    (a n : ℤ) = {rec_rhs} := by
  have h : ((a n : ℤ) : ℚ) = (({rec_rhs} : ℤ) : ℚ) := by
    push_cast
    rw [{rws}]
    push_cast [{shows}]
    ring
  exact_mod_cast h
'''))
coef=[(-1)**i*comb(order,i) for i in range(order+1)]
parts=[]
for i,c in enumerate(coef):
    tt=f'C {abs(c)} * (PowerSeries.mk F * PowerSeries.X ^ {i})'
    parts.append(tt if i==0 else (('+ ' if c>0 else '- ')+tt))
keyrhs=' '.join(parts)
# numerator coefficients from gnum via sympy-free parse: compute from data
import re as _re
inner=_re.search(r'PowerSeries.X \* \((.*)\)$',gnum).group(1)
numc={}
for sign,cf,pw in _re.findall(r'([+-]?)\s*(\d+)(?: \* PowerSeries.X(?: \^ (\d+))?)?',inner):
    pass
toks=_re.findall(r'(^|[+-])\s*(\d+)( \* PowerSeries.X( \^ (\d+))?)?',inner)
for sg,cf,xx,_,pw in toks:
    e=0 if not xx else (int(pw) if pw else 1)
    numc[e+1]=(-1 if sg=='-' else 1)*int(cf)
nparts=[]
for e in sorted(numc):
    c=numc[e]
    tt=f'C {abs(c)} * PowerSeries.X ^ {e}'
    nparts.append(tt if not nparts else (('+ ' if c>0 else '- ')+tt))
numrhs=' '.join(nparts)
facts=[]
for i in range(order+1):
    facts.append(f'show {i} ≤ j + {order+1} by omega')
    facts.append(f'show j + {order+1} - {i} = j + {order+1-i} by omega')
for i in range(1,order+1):
    facts.append(f'show ¬ (j + {order+1} = {i}) by omega')
for i in range(1,order+2):
    facts.append(f'show ¬ (j + {i} = 0) by omega')
factstr=',\n      '.join(facts)
crw=', '.join(f'closedQ§ (j + {i}) (by omega)' for i in range(order+1,0,-1))
w(t(f'''open PowerSeries in
theorem gen_fun§ :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  unfold G
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  set F : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hF
  have key : PowerSeries.mk F * (1 - PowerSeries.X) ^ {order} =
      {keyrhs} := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : ({gnum} : ℚ⟦X⟧) =
      {numrhs} := by
    simp only [map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < {order+1}
  · interval_cases k <;> norm_num [hF, closedQ§]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + {order+1} := ⟨k - {order+1}, by omega⟩
    simp only [{factstr},
      if_true, if_false, hF]
    rw [{crw}]
    push_cast
    ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a§.main :=
  ⟨OMA.Helpers.recurrence§, OMA.Helpers.gen_fun§, OMA.Helpers.closedQ§⟩
'''))
open(out,'w').write('\n'.join(o))
print('types',len(rows),'a1',a1,'D',D)
