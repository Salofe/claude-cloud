# w6: unitary perfect, six prime factors (Erdos 1052 node R3.H2.R1.H2)

- Key idea: prune the nested loop as soon as a new part shares a factor with the product P of
  the earlier parts (gcd q P = 1 required to recurse). This is sound because only pairwise
  coprime solutions matter. Loop steps drop from 1,932,573 (unpruned) to 23,114; max single
  loop length 2,032 (fuel 100000). One decide +kernel theorem, whole lemma compiles in ~16 s.
- Python count script: /root/oma/.oma/scratch-w6/count.py (arg 1 = prune, 0 = unpruned).
- Lemma: prebuilt/lemma-upf1052-six.lean (upf1052_six : card ≠ 6). Generic level
  upf1052_lev k g P m N D; coprimality hypotheses as Coprime q_j (P * q_1 * ... * q_{j-1}).
- Task B: reduction R3.H2.R1.H2.R3 (H1: 4..6 factors => 87360; H2: >= 7 factors bound) and
  its H1 proof (upi/upj/upf prefixes).
## If someone resumes
- Same pruning should make seven parts feasible too (test count.py with one more level).
- Seven parts, pruned: 16,488,386 loop steps, exactly one pairwise coprime solution (P=159223155 times last 8704; 8704 = 2^9*17 is not a prime power), so a seven-part lemma needs a prime-power test in the leaf and ~60 split theorems.
- DONE: reduction accepted (verdict-w6-1), H1 proof accepted in 2m11s (verdict-w6-2), overlap OK both; copied to prebuilt with READY marker.
