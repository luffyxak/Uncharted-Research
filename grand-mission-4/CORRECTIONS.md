# Corrections to earlier rounds
Lean files, programs and logs of the earlier missions are kept exactly as they were. What was wrong in their documents is recorded here; in this release the documents themselves are corrected too.

1. **Fastest heavy ball on the Mission III function: 298 steps, not about 312.** Momentum 0.972008, step 0.227292 first reaches 0.1% of the starting gap at step 298 (ratio 1.0148e-3 at 297, 9.80e-4 at 298).
   Found by the project's own cross-check after Mission III ended and reproduced here with `scripts/best298.py`. The old number came from an incomplete search, whose program and log remain in
   `grand-mission-3/verify/` (`best290.py`, `best290.txt`). It stood in `grand-mission-3/VERIFICATION.md` until release 1.0.
   With 298 the measured factor against Nesterov (155 steps) is at most 1.92. No proved statement is affected: the theorem says "more than 290 for every setting", and 298 is consistent with it.
2. **Ceiling.** Mission III proved 560. The audit's recipe gives 559, proved here (`Bounds/Ceil559.lean`). A better setting and potential give 528, also proved here (`Bounds/Ceil528.lean`).
3. **Nesterov.** Mission III proved 180. The audit's recipe gives 165 for the same function, proved here (`Bounds/Nes165.lean`).

# Corrections to version 0.1 of this round (found by the independent audit, 27 December 2026)
4. **Table 1, Figure 3 and the stress tests were not measured on the full function.** `tests/tower_full.py` had the default `Kmax=100`, which left out all polygon blocks with more than 100 corners, and `tests/first_hit.py` used it. 19, 21, 25 and 29 blocks were missing for the four values of kappa, 19.3%, 20.1%, 21.4% and 22.4% of the starting gap. The paper called the numbers measurements on the function of the theorem. That was false. New numbers:

   | kappa | 0.1: Nesterov | 0.2: Nesterov | 0.1: heavy ball | 0.2: heavy ball, audit setting | 0.2: heavy ball, smallest found | 0.1: ratio | 0.2: ratio |
   | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
   | 10,000 | 5,807 | 5,847 | 17,786 | 17,842 | 17,324 | 3.1 | 3.0 |
   | 30,000 | 11,231 | 11,305 | 61,648 | 63,243 | 62,101 | 5.5 | 5.5 |
   | 100,000 | 22,831 | 22,982 | 294,489 | 305,207 | 218,596 | 12.9 | 9.5 |
   | 300,000 | 43,202 | 43,488 | 883,534 | 917,008 | 668,090 | 20.5 | 15.4 |

   The old heavy-ball column also came from settings that were printed rounded. For kappa = 10,000 the printed setting (0.993888, 0.09485) never reaches the level at all. The full values were not saved, so the old column cannot be repeated exactly. Now every setting is saved to the last digit.
   The stress tests of the lower bound were weaker evidence than described, but not misleading: leaving out nonnegative terms and over-counting the start can only make that test harder. They were run again with all blocks.
5. **"Proved" columns.** For kappa = 10,000 and 30,000 the old table showed values of the formula outside the range of the theorem under the heading "proved". Removed.
6. **"We are not aware of earlier formal lower bounds for momentum methods."** Wrong: two papers that we cited say that their results have Lean proofs (arXiv 2610.09912, 2611.13584). Corrected.
7. **"At every step."** The conclusion said this without the horizon t+1 <= kappa^2 and without the accuracy range. Added everywhere.
8. **The constant 1/16.** It holds only in the limit eps to 0 at fixed kappa, because turning a distance rate into an objective gap costs a factor that depends on kappa. Explained.
9. **Commands.** The two `cd` lines of the paper's appendix did not work one after the other. Repaired and run from a fresh clone.

None of these changes a theorem, a proof or a Lean file.

# Corrections to version 0.2 (found by Pip's review of version 0.2, 27 December 2026)
10. **Who ran the test of the 1,016-variable example.** The contribution statement said the author did. Pip, the author's AI research assistant, did (Nesterov 131 steps, gradient descent 133). Corrected.
11. **Residual.** Appendix B gave 5.3e-15 as the largest residual "in any of these runs". That is our Python solver only. The C++ program's own residual reaches 1.05e-13 in the comparison runs. Both are now reported, each with its program. No hit is affected.
12. **Gradient comparison.** The paper did not say that at 369 of the 41,200 synthetic test points the C++ program missed its own stricter stopping rule. It does now.
13. **"Below" and "at most".** A hit means a gap of at most the level. The abstract, Figure 3 and the text of Section 6 used "below". Made consistent.
14. **Wording.** The threshold 650,000 is approximate. The report's title ("no heavy-ball setting can beat") and "It does not help" said more than is proved: tuning cannot improve the order of growth on these functions; it can improve the constant.

These are wording corrections. No theorem, proof, Lean file, program output or table entry changed.

# Corrections made for release 1.0 (27 December 2026)
15. **The same credit in Mission III.** `grand-mission-3/VERIFICATION.md` credited the test of the 1,016-variable example to the author. Pip, the author's AI research assistant, made it independently at the author's direction: Nesterov's method reached the target in 131 steps, plain gradient descent in 133. The author did not run it personally. Corrected in every document of this release. (Item 10 is the same mistake in the paper.)
16. **298 in Mission III.** The outdated 312 in `grand-mission-3/VERIFICATION.md` is corrected (item 1).

Wording only. No theorem, proof, Lean file, program, raw result or table entry changed.
