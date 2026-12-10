# Helper h11 status (10 Dec 2026)

Work list: mse_free idx 110..163, then mo_free idx 899 down to 750.

## MSE idx 110..163 (triaged 01:40 UTC)
- Feasible-looking ids all return desk 409 statement_under_review (proofs not credited), skipped:
  mse-2084716, mse-122690, mse-698138, mse-4269988, mse-298217, mse-3131506, mse-903936, mse-253518,
  mse-3145465, mse-5102549, mse-4782732, mse-5011086, mse-511378, mse-2271294, mse-4265002, mse-1726236.
- The rest are open research questions (odd perfect numbers, Goldbach/twin-prime variants, Giuga,
  Brocard-type, Legendre-type, x^4+y^4+1=z^2, 0/1-digit odd squares, ...): not attempted.

## MO idx 899..750 (probed 01:50-02:05 UTC)
- Desk: 31 proof_pending, 16 reported_solved_elsewhere, 16+ statement_under_review; the remaining free
  ids are research-level (derived categories, flows, Lindelof P-spaces, open NT conjectures).
- Leased and released as too hard: mo-299705 (no known factorization; unanswered), mo-80550 (open,
  checked to n=675), mo-364015 (open existence of an equivariant smooth map), mo-144208 (only partial
  mod-8 answer).
- Formalization quirk (needs user approval, NOT submitted): mo-391223 claims a function dlog recovering
  n mod p^(D-1) from g^n mod p^D for all p, g > 0, D > 0. False without gcd(g, p) = 1: p = 2, g = 2, D = 2
  gives g^2 mod 4 = g^3 mod 4 = 0 but 2 mod 2 /= 3 mod 2 (also g = 1 fails). Disproof would be a gap disproof.
- Note: the account holds at most 10 desk leases in total (too_many_leases); a bulk probe briefly held 10,
  released at once.
