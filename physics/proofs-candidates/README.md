# Monostable simplex in dimension nine: ready proof files, one per rival statement

Problem id: monostable-homogeneous-simplex-dimension-nine. The site accepts ONE formal statement (reviewed by people),
then a proof at physics/proofs/monostable-homogeneous-simplex-dimension-nine.lean, PR title
"Physics result: monostable-homogeneous-simplex-dimension-nine".

When a statement lands on upstream main, compare its blob with statement-PR-<N>.lean here and file
for-statement-PR-<N>.lean (renamed to physics/proofs/<id>.lean) at once.

| statement PR | author | form | our file | verified |
|---|---|---|---|---|
| 225762 | udk13 (earliest) | geometric, stated as a negation | for-statement-PR-225762.lean, theorem main_proved | compiles 759 s, 0 errors, axioms propext, Classical.choice, Quot.sound |
| 238900 | thread3d | geometric, existence | for-statement-PR-238900.lean, theorem disproof | compiles 758 s, 0 errors, same axioms |
| 235781 | theopavlove | geometric, existence | for-statement-PR-235781.lean, theorem disproof | compiles 737 s, 0 errors, same axioms |
| 227407 | gabriellignelli | geometric, existence | for-statement-PR-227407.lean, theorem disproof (namespace OMA.S_monostable_homogeneous_simplex_dimension_nine) | compiles 749 s, 0 errors, same axioms |
| 226041 | jsk1004ha | Gram form | DO NOT FILE: jsk1004ha's own disproof #231499 is valid for it | |

Each file is self-contained: the rival's definitions copied verbatim (without their theorem main), our development
(namespace OMA.Physics.MonostableSimplexNine: geometric criterion, preorder relabelling, 4862 kernel-checked
certificates), and the final theorem in the rival's namespace. Format check (tools/physics_evidence_check.py): only
objection is "no accepted statement yet". Peak memory about 4.2 GB.
