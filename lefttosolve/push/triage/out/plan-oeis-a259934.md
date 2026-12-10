# oeis-a259934 (36 pts, open, no failures logged)
Formal claim: for every a : N -> N with a 0 = 0 and a n = a(n-1) + d(a n) for all n >= 1 (d = card of divisors),
for every k: a k + a(k+2) = 2 a(k+1) -> d(a(k+1) + d(a(k+1))) = d(a(k+1)).
Proof (pure algebra, a 0 = 0 unused):
- h1 := rec (k+1): a(k+1) = a k + d(a(k+1))   (simp Nat.add_sub_cancel)
- h2 := rec (k+2): a(k+2) = a(k+1) + d(a(k+2))
- AP hypothesis + h1 + h2 give d(a(k+2)) = d(a(k+1)) by omega.
- Then a(k+2) = a(k+1) + d(a(k+1)); so goal LHS = d(a(k+2)) = d(a(k+1)).
Lean: intro a _ h k hk; have h1 := h (k+1) (by omega); have h2 := h (k+2) (by omega); simp at h1 h2 (k+1-1=k);
have e : d (a (k+2)) = d (a (k+1)) := by omega; rw [<- e] ... ; calc / rw [show a (k+1) + d (a (k+1)) = a (k+2) by omega, e].
Careful: d (a(k+2)) occurs inside h2 as atom; omega handles. ~10 lines.
