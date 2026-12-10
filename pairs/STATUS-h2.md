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
