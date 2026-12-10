CHOSEN IDS (hard-target job, 03:15 UTC): mo-268590, mo-446506, mo-303500
# Helper h4 status (snipe job, keys from lefttosolve/push/snipe_assign.json)

- oeis-a145819 (#238649): SKIP, open proof PR #115570 (marcusbuffett, title oeis-a145819).
- mo-137395 (#236299): DEAD, mo-137395 is not in the site's MO catalog (data/extra3.json.gz); rival statement fails lint ("not a problem waiting for a statement"), cannot merge. Provable if it ever lints.
- mo-139401 (#236265): DEAD, same lint failure (id not in catalog).
- mo-136671 (#236235): DEAD, same lint failure (id not in catalog).
- mo-162695 (#236234): DEAD, same lint failure (id not in catalog). A full proof was built and compiles (not pushed, lint blocks it).
- mo-7097 (#224268): PUSHED pairs/mo-7097 (DISPROOF, accepted locally). Genuine counterexample: D3 with rotation subgroup.
- oeis-a176898 (#187826): SKIP, Sun's congruence for all primes p > 3: open, infeasible.
DONE (h4 list finished 02:45 UTC); now working on key h6 from its end backwards.
## h6 list, from the end (rival statements in #225914 and #228955; all 12 pass lint)
- mo-386516: SKIP, needs atomless complete Boolean algebras with a rigid complete embedding (research construction).
- mo-381139: SKIP, needs Topology.CWComplex structures and non-CW covering spaces (no Mathlib support).
- mo-181336: SKIP, zig-zag product expander iteration with an eigenvalue limit (research).
- mo-178695: SKIP, C*-correspondences / Hilbert modules (no Mathlib support).
- mo-166286: SKIP, monogenity search in number fields (Algebra.adjoin over rings of integers; deep).
- mo-160695: SKIP, point counts of Fermat-type mapping spaces over finite fields (deep).
- mo-154533: SKIP, Mellin-Barnes inversion limit (analytic, deep).
- mo-151590: SKIP, hypercovers of schemes (no Mathlib support).
- mo-431089: SKIP, Tricomi U twisted convolution on L^2 (deep analysis).
- mo-425441: SKIP, BV harmonic-analysis estimate (deep).
- mo-418244: SKIP, decomposability of dense-tail injective rays in the plane (continuum theory; no complete proof at hand).
- mo-370703: SKIP, recursive-closure permutation groups (research).
h6 list exhausted from the end: nothing provable in the time budget. Need more ids.
## Erdős variants job (02:30 UTC)
- Erdos694.carmichael: SKIP, it is Carmichael's totient conjecture (open; the variant asks for n>0 with a unique totient preimage).
- Erdos125.positive_upper_density: SKIP, open. erdosproblems.com/125 (edited 30 Mar 2026): lower density is 0 (DeepMind), lower density <= 0.696 and |C∩[1,x]| >> x^0.9777 (Hasler-Melfi); no result on the upper density.
- Erdos125.zero_density: SKIP, open (needs upper density 0; unknown, see above).
- Erdos125.zero_lower_positive_upper_density: SKIP, open (lower = 0 is known, but positive upper density is unknown).
- Erdos205.odd_counterexamples: SKIP, open (the catalog says so; the known constructions are divisible by large powers of 2).
- mo-203989 (#243093): staged DISPROOF (class C1 gives A.D' = 1 = c1[A]), but rival proof PRs #243057 and #243067 already exist: file only if both fail.
## Snipe job 2 (#243093, #243207), 03:05 UTC
- mo-130339: SKIP, smooth proper schemes over Z_p and Kähler differentials of global sections (Hodge theory; not doable in Mathlib in 1.5 h).
- mo-231953: SKIP, germs of smooth functions on manifolds (deep differential topology).
- mo-248196: SKIP, supersingular reduction and Galois irreducibility of E[p] over number fields (deep).
- mo-392414: SKIP, rival proof PRs already open (#243080 bigdegenenergy, #243263 Interne52105110).
- mo-489897: SKIP, rival proof PRs already open (#243088 bigdegenenergy, #243232 Interne52105110).
- mo-160992: SKIP, maximal Cohen-Macaulay lattices over k[[t^3,t^4]] with endomorphism rings (heavy commutative algebra).
- mo-366259: SKIP, rival proof PRs already open (#157010, #243165, #243220).
- mo-395384: SKIP, homeomorphism CP^{n+m+1} -> join-type quotient (point-set topology of projective spaces; multi-hour).
- mo-474293: SKIP, rival proof PRs already open (#243164, #243176, #243190).
- oeis-a353063: SKIP, rival proof PRs already open (#243156, #243161, #243178 + batches).
