# MO 314229 (Tiling squares with oblongs) -- attempt by helper h6, 10 Dec 2026, ~1 h

Question: is there N such that the first N oblongs k x (k+1) (k = 1..N) split into >= 2 sets, each tiling a square?
Statement on main: statements/mo-314229.lean (existential). MO question has no answer.

Findings (exhaustive DFS, til.c, first-empty-cell, distinct oblongs, both orientations):
- No square of side < 16 is tiled by distinct oblongs. Side 16: only {2,3,4,5,6,7,9}; 18: {1,3..9}; 20: {1,3,4,5,6,8,9,11};
  counts of tileable SETS per side: 22:2, 24:3, 26:1, 28:7, 30:9, 32:9, 34:7, 36:17 (36 took 1.0e9 nodes). See tileable_sets.txt.
- Areas: k(k+1) is even, so every side is even. N=15: T=1360=24^2+28^2; every 24-set's complement fails to tile 28 (and vice versa).
  N=24: T=5200=24^2+68^2 -> complements fail (tilset2.c, 128-bit rows). Exact cover of {1..N} by known square sets: none for N <= 40.
- Pinwheel compositions (4 arms = oblongs, consecutive pairs (k+1)x(2k+2), or known squares, around a tiled centre; pin.py)
  generate almost no new squares.
- Obstacle: every tiling uses several "glue" pieces of size ~s/8..s/3, so the small pieces are scarce; brute force grows ~2.3x per +2
  in side, hopeless beyond ~44.

If someone resumes: need a structural/scale-invariant construction (or an impossibility argument). Candidate 2-square splits:
N=39 (34,142),(58,134),(86,118); N=48 (28,196),(140,140); N=50 several.
