# Helper h10 status (branch claude/oma-pairs-h10)

Work list: mse_free idx 55..109, then mo_free idx 599 down to 450.

## Proofs pushed
(none yet)

## Needs user approval (false/trivial only through a formalization quirk) -- NOT submitted
- mo-444233: false only in degenerate small cases (a or q in {1,2}, e.g. a=q=1 or q=2 with a odd: no u with |2u|<q
  and au = 1 mod q); for coprime a,q >= 3 the strict bounds hold. Desk now reports statement_under_review anyway.
- mo-162370: trivially true (continuous f with f^k = id is a homeomorphism with inverse f^(k-1)); a proof is already
  pending upstream (PR 241626), so skipped.

## Skipped: statement flagged in content/open_review.json (desk: statement_under_review; not credited)
mse-4157573 (proof was accepted locally before the flag was noticed), mse-4263930, mse-3626667, mse-3268475,
mse-3089560, mse-1971626, mse-3626640, mse-2076778, mse-69325, mse-1697145, mse-4848183, mse-2861089, mse-104012,
and all other flagged ids in the range (Genbox AI batch etc).

## Skipped: proof already pending upstream (desk proof_pending), 02:00-03:30 UTC
mse-3550096, mo-145270, mo-339373, mo-89053, mo-394010, mo-480592, mo-233210, mo-88992, mo-114290, mo-118659,
mo-140747, mo-162370, mo-279930, mo-368072, mo-373572, mo-391224, mo-422502, mo-437949, mo-440715, mo-44431,
mo-448408, mo-460494, mo-469786, mo-63626, mo-74632.

## Extra scans beyond the work list (03:00-03:40 UTC container clock)
- All MO/MSE free statements screened with the desk (lease released at once): ~130 free in my range, all open problems.
- Easy-looking ids elsewhere were already taken (proof_pending): mo-298910, mo-423760, mo-217459, mo-260694,
  mo-436622, mo-117877, mo-38044, mo-51819, mo-94992, mo-233553, mo-114290, mo-44431, mse-2049089.R1.H2,
  mo-412276.R1.H2.R1.H1. mo-369735 flagged. Rivals file easy statements and reducers pre-file their own easy steps.
- Searches with no hit (so no disproof/witness): mo-450483 (k<=40 denominators), mo-415350 (d<3e5 via CF),
  mo-406938 (a,b,c<160), mo-26720 (p^k-p collisions <=1e15), mo-336352 (n<=3000), mo-245688, mo-511399,
  mo-450685 (a,b<=4e4), mo-363834 (small groups), mo-268590 (N<=1e10, b<=3000), mo-80550 (n<400),
  mse-16887 (x,y<=6e4), mo-514297 (<=3000), mo-313312 (p<2e5), mo-368284 (n<3e6), mse-3779447 (x<2e6),
  mse-3336724 (k<2e5), mse-3587363, mse-3683851, mse-1803721 (n<3e7), mse-2615963 (n<6e4; composite side
  reduces to a pseudoprime question), mse-4806891 (sides<=1500).

## Skipped: research-level / open (triage notes)
- Counterexample searches came up empty: mse-5097283 (n<5000), mse-3206134 (n<=8, a,d<300), mse-5099977 (n<2e4),
  mse-2751545 (n<2e4), mse-1838931 (p<3000), mse-3897185 (n<400), mse-5153000 (m<1e6), mse-2490483 (p<2e5),
  mse-1464339 (p<2e4), mse-2431879 (O<2e4), mse-3271457 (n<=40), mse-1402023 (n<3000), mse-5049175 (n,m<=40),
  mo-338748 (p<6000), mo-181683 (r<3000), mo-331984 (m<2000), mo-406938 (a,b,c<60), mo-165093 (small states),
  mo-196609 (Prop 3 open; c>3ab case).
- Remaining mse/mo ids in range: open conjectures or need theory Mathlib lacks (see triage).
