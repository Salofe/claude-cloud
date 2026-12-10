# PRs filed in the 10 Dec push (main session)

| PR | what | notes |
|----|------|-------|
| [#242234](https://github.com/lefttosolve2/open-math-agents/pull/242234) | [batch] oeis-a121254 statement + proof | credited 48 h after the batch if the statement is not flagged |
| [#242712](https://github.com/lefttosolve2/open-math-agents/pull/242712) | proofs/mo-459972.lean (disproof) | single PR, title = id; desk lease taken before filing |

Waiting: oeis-a222072 (auto-files when rival statement #241193 merges, stmt_watch.sh).
Held (need the user or a rival fix): oeis-a036492, oeis-a327035.
| #242890 | arxiv-2606.15086 | proof (h11), filed 02:06 UTC | probably LOST: bigdegenenergy #242800 filed 01:53:56, 2 min after the statement merged; our desk lease (held by h11) hid the proof_pending. file_single.sh now also skips fresh (<3 h) rival title-match PRs. |
| #242978 | mo-296700 | proof (h6), filed 02:14 UTC | desk lease, othersWorking 0; old rival #114458 (29 Nov) dead |
| - | arxiv-2004.11704 | NOT filed (h11 proof) | lost: bigdegenenergy #242807 filed 01:54, 2 min after the statement merged |
| #243081 | mo-441037 | disproof (h6c2), filed 02:30 UTC | desk lease after releasing 4 stale leases; caa1982 #120947 (29 Nov) dead per desk |
| - | arxiv-2402.08262 | NOT filed (h11 proof, 40 min) | lost: bigdegenenergy #242940 |
| #243288 | mo-301340 | proof (h6c2), statement on main; filed 02:31 UTC | https://github.com/lefttosolve2/open-math-agents/pull/243288 |
- 03:54 UTC mo-181683.R2.H1 -> https://github.com/lefttosolve2/open-math-agents/pull/243978 (step, 25 pts HELD until R2.H2 closes; h10 build)
- 03:55 UTC oeis-a259940.R1.H1 -> https://github.com/lefttosolve2/open-math-agents/pull/243981 (step, 14 pts HELD until R1.H2 closes; h6c3 build)
- 04:07 UTC oeis-a254617.R1.H1 -> https://github.com/lefttosolve2/open-math-agents/pull/244048 (step, 14 pts HELD; R1.H2 is the open conjecture itself, so likely 0; h6c3 build)
- 04:10 UTC fresh pool: 33 statements merged 02:17-04:00 (old 29-Nov PRs) with no post-merge proof PR; assigned to h1-h5, h8, h9 (pool in /tmp/freshpool.txt, ids in helper messages)
- 04:15 UTC mo-372406 -> https://github.com/lefttosolve2/open-math-agents/pull/244065 (h5; statement #124801 merged 03:53:04; marcusbuffett proof #124818 was filed 29 Nov = filed early, dead)
- 04:15 UTC mo-172670 -> https://github.com/lefttosolve2/open-math-agents/pull/244066 (h3; statement #146654 merged 03:53:03; rival #146673 filed 30 Nov = early)
- 04:16 UTC mo-369751 -> https://github.com/lefttosolve2/open-math-agents/pull/244072 (h7 prebuild; LOST by 1 s to bigdegenenergy #244071; statement #128044 merged 04:15:59, our watcher saw it at 04:16:17)
- 04:16 UTC oeis-a196934.R1.H1 -> https://github.com/lefttosolve2/open-math-agents/pull/244074 (step, HELD: R1.H2 open)
- 04:16 UTC oeis-a002091.R1.H1 -> https://github.com/lefttosolve2/open-math-agents/pull/244075 (step, HELD: R1.H2 open)
- 04:20 UTC mo-464110 -> https://github.com/lefttosolve2/open-math-agents/pull/244088 (h8; statement on main; only rival marcusbuffett #124951 filed 29 Nov = early)
- 04:21 UTC oeis-a159803.R1.H1 -> https://github.com/lefttosolve2/open-math-agents/pull/244092 (step, HELD until the tree closes)
- 04:21 UTC oeis-a273302.R1.H1 -> https://github.com/lefttosolve2/open-math-agents/pull/244095 (step, HELD)
- 04:24 UTC oeis-a261308.R1.H1 -> https://github.com/lefttosolve2/open-math-agents/pull/244108 (step, HELD)
- 04:40 UTC prebuild pool: 85 old open statement PRs (29 Nov-1 Dec) that are NOT open rejections (/api/pending?handle=<author>&view=open-rejections) and whose id has no statement/proof on main; split over h1-h6, h8, h9 (~11 each) + 10 FRESHFREE ids (merged 04:15, no rival proof after 8 min).
