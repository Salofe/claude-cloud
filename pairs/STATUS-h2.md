# Helper h2 status (slice 748..1207 of lefttosolve/push/candidates_all.json)

Checked 10 Dec 00:40 UTC.

* Slice is exhausted: 459 of 460 ids are already solved according to https://lefttosolve.com/api/solved
  (22 MB, one request; 2575 of the 2597 ids in candidates_all.json are solved overall).
* The one left in this slice, oeis-a221471 (n^2 = difference of two Lucas numbers), already has a merged
  statement, an open batch PR #191456 (PythonProgrammer77) and an open reduction #154934. Not attempted.
* Whole site: of 18435 OEIS problems only 152 have no statement upstream; about 6110 are stated and not in
  /api/solved. But the merger backlog hides valid rival PRs: examples found
  - oeis-a121255: three open proof PRs (#140331, #164686, #195174); #140331 passes our checker.
  - oeis-a221834: the stated conjecture is false at n = 8 (a(9) = 111, frozenCount 8 = 110); two open
    disproof PRs already (#157068, #229186). Ours compiled too but was not kept (duplicate).
* Lesson: /api/problems listing fields solved/pending are stale; use /api/solved plus a title search of
  open PRs before any work.

## Update 01:55 UTC (h2 stops here)

* No pair produced: nothing in the slice is open, and no uncontested, provable OEIS target was found elsewhere.
* Of 18435 OEIS problems, 152 have no merged statement. `h2_unstated_open_prs.json` lists, for each of them, the
  PRs whose title contains the id (number, state, title, author, created). Most have a pending statement PR
  from another account (possible snipe pool once those statements merge), and several already have proofs
  filed against those pending statements (e.g. oeis-a131649: statement #110247, proof #111193).
* A rival-PR title search over 265 of the stated-but-unsolved ids: 264 already have proof PRs.
* Ideas checked and dropped (with reason):
  - oeis-a394752 (octal game .404, last P-position 286): Grundy values keep growing (max 210 by n = 6000),
    so it is not periodic and the Guy-Smith periodicity theorem cannot give a finite proof.
  - oeis-a073117 (b(n+1) = b(n) + b(n) mod (n+a) eventually arithmetic): true on a in 0..59, b1 in -200..399,
    but transients run up to about 300k steps (a = 24, b1 = -197, slope 73191): open dynamics, no finite proof.
  - oeis-a103990 pending statement #102323: a nested rational recursion; heavy and unmerged.

## Update 00:55 UTC: new slices (candidates_v2 58..85, candidates_v2b 34..67)

* candidates_v2 58..85: 21 of 28 in /api/solved. The other 7 (a322043, a322051, a221471, a286429, a286430,
  a267297, a070931) all have a merged statement upstream (statements/<id>.lean on upstream main, 9 Dec 23:52)
  and open or closed rival PRs (a286429 #131477 and a286430 #166679 are open proof PRs).
* candidates_v2b 34..67: 7 solved; all 27 others already have a merged statement (mostly Sun four-square
  representation conjectures, plus a296179, a082447, a231366, a129817, a139772, a235703, a261878, a262136,
  a397153).
* So no pair can be made from either slice. Tip: test `statements/<id>.lean` in a fresh upstream clone; it is
  faster and more reliable than the site API for the has-statement check.
