import OMAStatements.S_oeis_a121255

/-!
Proof of the A121255 conjectures (circuits of length 10 in the naphthalene strip).

* `cnt n s t d` (the multiplicity of `(t, d)` in `walks n s`) satisfies the transfer recursion
  `cnt_succ`; as integers it is the `n`-th iterate of the linear operator `stepOp` applied to the
  indicator `unitVec t` (`cnt_eq`), so `circuits n 10 = Sum_t (stepOp^[n] (unitVec t)) t 10`.
* Certificate: the table `KT` lists the values of `stepOp^[i] (unitVec t)` on all weights `d ≤ 10`
  for `i ≤ 8` (packed in base `2^16`), checked step by step by `decide +kernel` (`KT_step`).
* The polynomial `x^3 (x - 1) (x^2 - 3x + 1)^2` annihilates every `unitVec t` on weights `≤ 10`
  (`annih_check`, from the table), and the weights never decrease, so the circuit counts satisfy
  the recurrence of order 8 of that polynomial (`rec8`). Hence the fourth-order difference of the
  conjecture is constant from index 3 on, and its first values vanish (`diff_zero`).
* The closed form `4 n F(2n - 2)` satisfies the same fourth-order recurrence (`formula_rec`), so it
  agrees with the counts; the series identity follows by comparing coefficients.
-/

namespace OMA.Helpers.A121255

open OMA.S_oeis_a121255 Finset

/-- Multiplicity of `(t, d)` in `walks n s`. -/
def cnt (n : ℕ) (s t : Pair) (d : ℕ) : ℕ := (walks n s).count (t, d)

theorem count_shift (l : List (Pair × ℕ)) (w : ℕ) (t : Pair) (d : ℕ) :
    (l.map (fun v => (v.1, w + v.2))).count (t, d) = if w ≤ d then l.count (t, d - w) else 0 := by
  split_ifs with h
  · have hinj : Function.Injective (fun v : Pair × ℕ => (v.1, w + v.2)) := by
      intro x y hxy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext hxy.1 (by omega)
    have e : (t, d) = (fun v : Pair × ℕ => (v.1, w + v.2)) (t, d - w) := by
      simp only [Prod.mk.injEq, true_and]; omega
    rw [e, List.count_map_of_injective _ _ hinj]
  · apply List.count_eq_zero_of_not_mem
    intro hm
    simp only [List.mem_map] at hm
    obtain ⟨v, -, hv⟩ := hm
    simp only [Prod.mk.injEq] at hv
    omega

theorem cnt_succ (n : ℕ) (s t : Pair) (d : ℕ) :
    cnt (n + 1) s t d =
      ((unitSteps s).map (fun u => if u.2 ≤ d then cnt n u.1 t (d - u.2) else 0)).sum := by
  unfold cnt
  rw [walks, List.count_flatMap]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply]
  exact count_shift _ _ _ _

/-- One step of the transfer operator on integer-valued tables. -/
def stepOp (X : Pair → ℕ → ℤ) : Pair → ℕ → ℤ := fun s d =>
  ((unitSteps s).map (fun u => if u.2 ≤ d then X u.1 (d - u.2) else 0)).sum

/-- The start table of the walks from `t`. -/
def unitVec (t : Pair) : Pair → ℕ → ℤ := fun s d => if s = t ∧ d = 0 then 1 else 0

theorem cnt_eq (n : ℕ) (t : Pair) : ∀ s d, (cnt n s t d : ℤ) = (stepOp^[n] (unitVec t)) s d := by
  induction n with
  | zero =>
    intro s d
    simp only [cnt, walks, List.count_singleton, Function.iterate_zero, id, unitVec]
    by_cases h : s = t ∧ d = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [if_neg h]
      have : ((s, 0) == (t, d)) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
        intro h'
        exact h ⟨h'.1, h'.2.symm⟩
      simp [this]
  | succ n ih =>
    intro s d
    rw [cnt_succ, Function.iterate_succ_apply', stepOp, Nat.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply]
    split_ifs
    · exact ih _ _
    · simp

/-- Linearity of `stepOp` on finite combinations. -/
theorem stepOp_lin (S : Finset ℕ) (q : ℕ → ℤ) (F : ℕ → Pair → ℕ → ℤ) :
    stepOp (fun s d => ∑ i ∈ S, q i * F i s d) = fun s d => ∑ i ∈ S, q i * stepOp (F i) s d := by
  funext s d
  simp only [stepOp]
  generalize unitSteps s = l
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add, Finset.sum_add_distrib]
    congr 1
    split_ifs <;> simp

theorem iter_lin (n : ℕ) (S : Finset ℕ) (q : ℕ → ℤ) (F : ℕ → Pair → ℕ → ℤ) :
    stepOp^[n] (fun s d => ∑ i ∈ S, q i * F i s d) =
      fun s d => ∑ i ∈ S, q i * (stepOp^[n] (F i)) s d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, stepOp_lin]
    funext s d
    simp only [Function.iterate_succ_apply']

/-- Weights never decrease: a table vanishing on weights `≤ D` stays so. -/
theorem iter_vanish (D : ℕ) (n : ℕ) (X : Pair → ℕ → ℤ) (hX : ∀ s d, d ≤ D → X s d = 0) :
    ∀ s d, d ≤ D → (stepOp^[n] X) s d = 0 := by
  induction n with
  | zero => exact hX
  | succ n ih =>
    intro s d hd
    rw [Function.iterate_succ_apply', stepOp]
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨u, -, rfl⟩ := hx
    split_ifs
    · exact ih _ _ (by omega)
    · rfl
def KT : List (List (List ℕ)) := [
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
  [[158456325028528675187087900674, 0, 0, 1208925819614629174771712, 0, 0, 0, 0, 0, 0, 0, 0, 1208925819614629174771712, 0, 0, 1],
   [0, 340282366920938463481821351505477763072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5192296858534827628530496329220096, 0, 0],
   [0, 0, 36893488147419103232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0],
   [22300745198530623142744644092262990680686592, 0, 0, 340282367000166625977638945025312161792, 0, 0, 0, 0, 0, 0, 0, 0, 79228162514264337593543950336, 0, 0, 1208925819614629174706176],
   [0, 0, 0, 0, 340282366920938463481821351505477763072, 0, 0, 5192296858534827628530496329220096, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 340282366920938463463374607431768211456, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1208925819614629174706176, 0, 0, 18446744073709551616, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 36893488147419103232, 0, 0, 281474976710656, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 340282366920938463463374607431768211456, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1208925819614629174706176, 0, 0, 18446744073709551616, 0, 0, 0, 0],
   [22300745198530623142744644092262990680686592, 0, 0, 79228162514264337593543950336, 0, 0, 0, 0, 0, 0, 0, 0, 340282367000166625977638945025312161792, 0, 0, 1208925819614629174706176],
   [0, 1208925819614629174706176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18446744073709551616, 0, 0],
   [0, 0, 1208925819614629174706176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18446744073709551616, 0],
   [1, 0, 0, 65536, 0, 0, 0, 0, 0, 0, 0, 0, 65536, 0, 0, 1]],
  [[5846006549323611673607020956007775454559169675269, 0, 0, 22300745219299810578092880425999605172469760, 0, 0, 0, 0, 0, 0, 0, 0, 22300745219299810578092880425999605172469760, 0, 0, 2923003274661805836724282315489623389686040887299],
   [0, 340282366920938463463374607431768211456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1701411834604692317316873037158841057280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15576890575604482885591488987660288, 0],
   [44601490397061246286698214004140610536079360, 0, 0, 2923003274661805836565825990461094714498952986624, 0, 0, 0, 0, 0, 0, 0, 0, 2923003274661805836565825990461094714498952986624, 0, 0, 22300745198530623143953569911877619855392768],
   [0, 0, 0, 0, 340282366920938463463374607431768211456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 44601490397061246283071436545296723011960832, 0, 0, 340282366920938463463374607431768211456, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1701411834604692317316873037158841057280, 0, 0, 15576890575604482885591488987660288, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 66902235595591869424607154817945084517941248, 0, 0, 680564733841876926926749214863536422912, 0, 0, 0, 0],
   [44601490397061246286698214004140610536079360, 0, 0, 2923003274661805836565825990461094714498952986624, 0, 0, 0, 0, 0, 0, 0, 0, 2923003274661805836565825990461094714498952986624, 0, 0, 22300745198530623143953569911877619855392768],
   [0, 44601490397061246283071436545296723011960832, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 340282366920938463463374607431768211456, 0, 0],
   [0, 0, 66902235595591869424607154817945084517941248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 680564733841876926926749214863536422912, 0],
   [2923003274661805836724282315489623389686040887299, 0, 0, 22300745208915216859814299349323983339257856, 0, 0, 0, 0, 0, 0, 0, 0, 22300745208915216859814299349323983339257856, 0, 0, 158456325028528675187087900674]],
  [[29230032746618058367242823154896233896860408872973, 0, 0, 66902235699437806601348336486628156976398336, 0, 0, 0, 0, 0, 0, 0, 0, 66902235699437806601348336486628156976398336, 0, 0, 14615016373309029183621411577448116948430204436488],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [111503725992653115717349997920158840927551488, 0, 0, 8769009823985417509618249808869019805903315009536, 0, 0, 0, 0, 0, 0, 0, 0, 8769009823985417509618249808869019805903315009536, 0, 0, 66902235595591869430651783916018230391472128],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [111503725992653115717349997920158840927551488, 0, 0, 8769009823985417509618249808869019805903315009536, 0, 0, 0, 0, 0, 0, 0, 0, 8769009823985417509618249808869019805903315009536, 0, 0, 66902235595591869430651783916018230391472128],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [14615016373309029183621411577448116948430204436488, 0, 0, 44601490448984214872046490289445573828608000, 0, 0, 0, 0, 0, 0, 0, 0, 44601490448984214872046490289445573828608000, 0, 0, 5846006549323611673607020956007775454559169675269]],
  [[111074124437148621794730446363463045432134114213922, 0, 0, 178405961982859546396648681604494792341127168, 0, 0, 0, 0, 0, 0, 0, 0, 178405961982859546396648681604494792341127168, 0, 0, 58460065493236116734168733659735410443346641944597],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [289909687580898100865351779756335912246575104, 0, 0, 23384026197294446692288923436145964703210992041984, 0, 0, 0, 0, 0, 0, 0, 0, 23384026197294446692288923436145964703210992041984, 0, 0, 178405961588244985148001781836177071319023616],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [289909687580898100865351779756335912246575104, 0, 0, 23384026197294446692288923436145964703210992041984, 0, 0, 0, 0, 0, 0, 0, 0, 23384026197294446692288923436145964703210992041984, 0, 0, 178405961588244985148001781836177071319023616],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [58460065493236116734168733659735410443346641944597, 0, 0, 111503726200344990058743103061378694097207296, 0, 0, 0, 0, 0, 0, 0, 0, 111503726200344990058743103061378694097207296, 0, 0, 29230032746618058367242823154896233896860408872973]],
  [[379990425706034758770195292887937823779508117831769, 0, 0, 468315650519140269232408745010442029166428160, 0, 0, 0, 0, 0, 0, 0, 0, 468315650519140269232408745010442029166428160, 0, 0, 207533232500988214405522568499420916565463848190007],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [758225336750041186878705341348848895812173824, 0, 0, 61383068767897922567248520499568874303729661116416, 0, 0, 0, 0, 0, 0, 0, 0, 61383068767897922567248520499568874303729661116416, 0, 0, 468315649169143086013353561592512983565598720],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [758225336750041186878705341348848895812173824, 0, 0, 61383068767897922567248520499568874303729661116416, 0, 0, 0, 0, 0, 0, 0, 0, 61383068767897922567248520499568874303729661116416, 0, 0, 468315649169143086013353561592512983565598720],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [207533232500988214405522568499420916565463848190007, 0, 0, 289909688318204254777297303007666390998056960, 0, 0, 0, 0, 0, 0, 0, 0, 289909688318204254777297303007666390998056960, 0, 0, 111074124437148621794730446363463045432134114213922]],
  [[1227661375357958451408986765302903070850176734200041, 0, 0, 1226540990280713634061314110906978795932090368, 0, 0, 0, 0, 0, 0, 0, 0, 1226540990280713634061314110906978795932090368, 0, 0, 686905769545524371622283527888635062816865213481104],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1984766322669225459770764244290210775189946368, 0, 0, 160765180106399321009456638062560658207977991307264, 0, 0, 0, 0, 0, 0, 0, 0, 160765180106399321009456638062560658207977991307264, 0, 0, 1226540985919184272892058902941361879377772544],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1984766322669225459770764244290210775189946368, 0, 0, 160765180106399321009456638062560658207977991307264, 0, 0, 0, 0, 0, 0, 0, 0, 160765180106399321009456638062560658207977991307264, 0, 0, 1226540985919184272892058902941361879377772544],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [686905769545524371622283527888635062816865213481104, 0, 0, 758225339190420710390074326758182170551451648, 0, 0, 0, 0, 0, 0, 0, 0, 758225339190420710390074326758182170551451648, 0, 0, 379990425706034758770195292887937823779508117831769]],
  [[3823288283257642034382912225075984402222415385461346, 0, 0, 3211307322171458314589932223467351051832197120, 0, 0, 0, 0, 0, 0, 0, 0, 3211307322171458314589932223467351051832197120, 0, 0, 2174714436348383542494343904219144640392738598027641],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [5196073631257635192433587391521783429757665280, 0, 0, 420912471551300040461121393688113100320204312805376, 0, 0, 0, 0, 0, 0, 0, 0, 420912471551300040461121393688113100320204312805376, 0, 0, 3211307308588409732662823147231572654567718912],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [5196073631257635192433587391521783429757665280, 0, 0, 420912471551300040461121393688113100320204312805376, 0, 0, 0, 0, 0, 0, 0, 0, 420912471551300040461121393688113100320204312805376, 0, 0, 3211307308588409732662823147231572654567718912],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2174714436348383542494343904219144640392738598027641, 0, 0, 1984766330395363185270587755543589313084719104, 0, 0, 0, 0, 0, 0, 0, 0, 1984766330395363185270587755543589313084719104, 0, 0, 1227661375357958451408986765302903070850176734200041]],
  [[11604323000407369171625060243088136531227462829344317, 0, 0, 8407380981072881981862941909285496938397630464, 0, 0, 0, 0, 0, 0, 0, 0, 8407380981072881981862941909285496938397630464, 0, 0, 6679062482602226336819911295876672240320350687069147],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [13603454571103680117529997930275139514083049472, 0, 0, 1101972234547500800373907543001778642752634947108864, 0, 0, 0, 0, 0, 0, 0, 0, 1101972234547500800373907543001778642752634947108864, 0, 0, 8407380939846044925096410538753356084325384192],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [13603454571103680117529997930275139514083049472, 0, 0, 1101972234547500800373907543001778642752634947108864, 0, 0, 0, 0, 0, 0, 0, 0, 1101972234547500800373907543001778642752634947108864, 0, 0, 8407380939846044925096410538753356084325384192],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [6679062482602226336819911295876672240320350687069147, 0, 0, 5196073654986431835937749653906151654333480960, 0, 0, 0, 0, 0, 0, 0, 0, 5196073654986431835937749653906151654333480960, 0, 0, 3823288283257642034382912225075984402222415385461346]]]

/-- Entry `d` of the packed table: the value of `stepOp^[i] (unitVec t)` at `(s, d)`. -/
def K (i t s d : ℕ) : ℕ := (((KT.getD i []).getD t []).getD s 0) / 65536 ^ d % 65536

/-- One transfer step applied to the table `K i t`. -/
def Kstep (i t : ℕ) (s : Pair) (d : ℕ) : ℤ :=
  ((unitSteps s).map (fun u => if u.2 ≤ d then (K i t u.1 (d - u.2) : ℤ) else 0)).sum

theorem KT_zero : ∀ t s : Pair, ∀ d < 11, (K 0 t s d : ℤ) = unitVec t s d := by
  decide +kernel

theorem KT_step : ∀ i < 8, ∀ t s : Pair, ∀ d < 11, Kstep i t s d = (K (i + 1) t s d : ℤ) := by
  decide +kernel

theorem iter_K (i : ℕ) (hi : i ≤ 8) (t : Pair) :
    ∀ s d, d ≤ 10 → (stepOp^[i] (unitVec t)) s d = (K i t s d : ℤ) := by
  induction i with
  | zero =>
    intro s d hd
    exact (KT_zero t s d (by omega)).symm
  | succ i ih =>
    intro s d hd
    rw [Function.iterate_succ_apply', ← KT_step i (by omega) t s d (by omega), stepOp, Kstep]
    congr 1
    apply List.map_congr_left
    intro u _
    split_ifs
    · exact ih (by omega) _ _ (by omega)
    · rfl

/-- The coefficients of `x^3 (x - 1) (x^2 - 3x + 1)^2 = x^8 - 7x^7 + 17x^6 - 17x^5 + 7x^4 - x^3`. -/
def qc (i : ℕ) : ℤ := [0, 0, 0, -1, 7, -17, 17, -7, 1].getD i 0

theorem annih_check : ∀ t s : Pair, ∀ d < 11,
    ∑ i ∈ range 9, qc i * (K i t s d : ℤ) = 0 := by
  decide +kernel

theorem annih (t : Pair) : ∀ s d, d ≤ 10 →
    (fun s d => ∑ i ∈ range 9, qc i * (stepOp^[i] (unitVec t)) s d) s d = 0 := by
  intro s d hd
  simp only
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [iter_K i (by simp at hi; omega) t s d hd])]
  exact annih_check t s d (by omega)

/-- The circuit counts. -/
def f (n : ℕ) : ℤ := circuits n 10

theorem f_eq (n : ℕ) : f n = ∑ t : Pair, (stepOp^[n] (unitVec t)) t 10 := by
  simp only [f, circuits]
  apply Finset.sum_congr rfl
  intro t _
  exact cnt_eq n t t 10

theorem rec8 (n : ℕ) : ∑ i ∈ range 9, qc i * f (n + i) = 0 := by
  simp only [f_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  have h := iter_vanish 10 n _ (annih t) t 10 le_rfl
  rw [iter_lin] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.iterate_add_apply]

theorem f_small : f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 8 ∧ f 3 = 36 ∧ f 4 = 128 ∧ f 5 = 420 ∧
    f 6 = 1320 ∧ f 7 = 4032 := by
  have h : ∀ i, i ≤ 8 → f i = ∑ t : Pair, (K i t t 10 : ℤ) := by
    intro i hi
    rw [f_eq]
    exact Finset.sum_congr rfl (fun t _ => iter_K i hi t t 10 le_rfl)
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega), h 7 (by omega)]
  decide +kernel

theorem diff_zero (n : ℕ) : difference (fun m => circuits m 10) n = 0 := by
  have key : ∀ m, difference (fun m => circuits m 10) (m + 4) =
      difference (fun m => circuits m 10) (m + 3) := by
    intro m
    have h := rec8 m
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, qc, f] at h
    simp only [difference]
    norm_num at h
    linarith
  have base : ∀ m, m ≤ 3 → difference (fun m => circuits m 10) m = 0 := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := f_small
    simp only [f] at h0 h1 h2 h3 h4 h5 h6 h7
    intro m hm
    interval_cases m <;> simp [difference, h0, h1, h2, h3, h4, h5, h6, h7]
  induction n with
  | zero => exact base 0 (by omega)
  | succ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · exact base (n + 1) (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rw [show m + 3 + 1 = m + 4 by omega, key m, ih]


theorem fib_four (j : ℕ) : (Nat.fib (j + 4) : ℤ) = 3 * Nat.fib (j + 2) - Nat.fib j := by
  have h1 : Nat.fib (j + 4) = Nat.fib (j + 2) + Nat.fib (j + 3) := Nat.fib_add_two
  have h2 : Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 2) := Nat.fib_add_two
  have h3 : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
  push_cast [h1, h2, h3]
  ring

theorem formula_rec (n : ℕ) :
    formula 0 (n + 4) - 6 * formula 0 (n + 3) + 11 * formula 0 (n + 2) - 6 * formula 0 (n + 1) +
      formula 0 n = 0 := by
  rcases n with _ | m
  · simp [formula, stride]
    decide
  · simp only [formula, stride, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have e2 := fib_four (2 * m)
    have e3 := fib_four (2 * m + 2)
    have e4 := fib_four (2 * m + 4)
    rw [show 2 * (m + 1 + 3) = 2 * m + 2 + 4 + 2 by ring, show 2 * (m + 1 + 2) = 2 * m + 2 + 4 by ring,
      show 2 * (m + 1 + 1) = 2 * m + 4 by ring, show 2 * (m + 1) = 2 * m + 2 by ring]
    rw [show 2 * m + 2 + 4 + 2 = 2 * m + 4 + 4 by ring, show 2 * m + 2 + 4 = 2 * m + 2 + 4 by rfl] at *
    rw [show (2 * m + 4 + 4) = (2 * m + 4) + 4 by rfl, e4, e3,
      show 2 * m + 4 = 2 * m + 4 by rfl, show 2 * m + 2 + 2 = 2 * m + 4 by ring] at *
    rw [show 2 * m + 4 = 2 * m + 0 + 4 by ring, e2] at *
    simp only [add_zero] at *
    ring

theorem formula_eq : (fun n => circuits n 10) = formula 0 := by
  have hf := f_small
  simp only [f] at hf
  obtain ⟨h0, h1, h2, h3, -⟩ := hf
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n
      · rw [h0]; rfl
      · rw [h1]; simp [formula, stride]
      · rw [h2]; simp [formula, stride]
      · rw [h3]; simp [formula, stride]; decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have hd := diff_zero m
      have hr := formula_rec m
      simp only [difference] at hd
      rw [ih (m + 3) (by omega), ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)] at hd
      linarith

open PowerSeries in
theorem series_eq : series 10 * (1 - 3 * X + X ^ 2) ^ 2 = 4 * X ^ 2 * (2 - 3 * X) := by
  set F : ℕ → ℤ := fun n => circuits n 10 with hF
  have hs : series 10 = PowerSeries.mk F := rfl
  rw [hs]
  have key : PowerSeries.mk F * (1 - 3 * X + X ^ 2) ^ 2 =
      C 1 * (PowerSeries.mk F * X ^ 0) - C 6 * (PowerSeries.mk F * X ^ 1) +
        C 11 * (PowerSeries.mk F * X ^ 2) - C 6 * (PowerSeries.mk F * X ^ 3) +
        C 1 * (PowerSeries.mk F * X ^ 4) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (4 * X ^ 2 * (2 - 3 * X) : PowerSeries ℤ) = C 8 * X ^ 2 - C 12 * X ^ 3 := by
    simp only [map_ofNat]
    ring
  rw [key, hrhs]
  have hf := f_small
  simp only [f] at hf
  obtain ⟨h0, h1, h2, h3, -⟩ := hf
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k <;> simp only [coeff_C, hF, h0, h1, h2, h3] <;> norm_num [h0, h1, h2, h3]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    have hd := diff_zero j
    simp only [difference] at hd
    simp only [show 0 ≤ j + 4 by omega, show 1 ≤ j + 4 by omega, show 2 ≤ j + 4 by omega,
      show 3 ≤ j + 4 by omega, show 4 ≤ j + 4 by omega, if_true,
      show j + 4 - 0 = j + 4 by omega, show j + 4 - 1 = j + 3 by omega,
      show j + 4 - 2 = j + 2 by omega, show j + 4 - 3 = j + 1 by omega,
      show j + 4 - 4 = j by omega, show ¬ (j + 2 = 0) by omega, show ¬ (j + 1 = 0) by omega,
      coeff_C, if_false, hF]
    linarith

end OMA.Helpers.A121255

theorem OMA.solution : type_of% @OMA.S_oeis_a121255.main :=
  ⟨OMA.Helpers.A121255.diff_zero, OMA.Helpers.A121255.series_eq, OMA.Helpers.A121255.formula_eq⟩
