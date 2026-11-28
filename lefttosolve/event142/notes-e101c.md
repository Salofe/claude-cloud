# e101c notes
- Reduction Erdos101.erdos_101.R1.H2.R3 ACCEPTED (check.sh 94 s) at 20:27 UTC.
- Step proof Erdos101.erdos_101.R1.H2.R3.H1 ACCEPTED at 20:30 UTC.
  Method: our R2.H1 line-count lemma copied as comp101_lines_le (helpers renamed comp101_*);
  M = image of filtered points under p -> line[X p, Y p] (Classical choice of witnesses), card M <= d;
  each line holds <= 4 points of S (5 would be collinear, contradicting NonCollinearFor 5);
  card_biUnion_le + sum_le_card_nsmul.
- Reduction main: split S by the predicate, four-point lines of S inject into lines of S0 union
  image of S1 x S under (p,q) -> line[p,q]; N = max N_H2(eps/2) (ceil(8d/eps)+1).
