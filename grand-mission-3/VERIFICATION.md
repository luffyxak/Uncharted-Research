# How each claim was checked
*Corrected for release 1.0: the fastest heavy ball found is 298 steps, not about 312, and the test of the older example is credited to Pip, who made it. Details: [CORRECTIONS.md](../grand-mission-4/CORRECTIONS.md), items 1 and 15. No theorem, Lean file, program or log of this mission was changed.*

| Claim | Status |
| --- | --- |
| Every setting needs more than 290 steps, Nesterov at most 180 (κ = 1000) | **Lean**, `Tuning.heavy_ball_needs_more_than_290` |
| One fixed setting reaches 0.1% within 560 steps on every function | **Lean**, `Tuning.ceiling_560` |
| Every κ, settings with bounded `γ/(1-β)` | **Lean**, `Tuning.general_kappa` |
| Order κ for all settings and every κ | **open** |
| Nesterov really needs 155, fastest heavy ball found 298 (a first, incomplete search had given about 312) | experiment |
| 500 steps is impossible, or possible, for some function | **open**; above 560 is excluded |
| 530 steps is about the worst for the best single setting | computed with an exploratory program that is not part of this release, not proved |
| 300 and 320 steps are out of reach for this construction | computed, not proved |

## Lean
Lean 4.20.0, Mathlib v4.20.0. No `sorry`, `admit`, `native_decide` or added axiom; the theorems depend only on `propext`, `Classical.choice`, `Quot.sound`. The cells are checked by `decide +kernel`, that is by Lean's kernel itself, with its built-in arithmetic for large integers (GMP).
- **Fresh clone.** The project was cloned into an empty folder and everything was built there with `lake build` (28 hand-written files, 83 generated ones), reusing only the compiled Mathlib. It took 25 minutes on 4 cores without an error. The Lean files have not changed since. They were built again as part of Mission IV: `../grand-mission-4/logs/clean_build_v0.2.log`.
- **Second pass.** The declarations of all hand-written files and of seven generated ones (the shared data, the two summaries, one file of cells for the quadratics, one block) were given to Lean's kernel once more (`verify/Recheck.lean`): `logs/kernel-recheck.txt`. The other generated files were checked twice anyway, in the working copy and in the fresh clone.
- A search for `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` in the Lean files finds nothing.
Reading the statement without trusting the prose: `hb` and `nes` are defined in `Scalar.lean` and `Nes.lean` in three lines each. `hb G β γ x₀ x₀ (t+1)` is the iterate after `t` gradient steps from rest, `nes G β x₀ t` the iterate after `t` gradient calls. `F`, `G`, `x₀` come before `β, γ`, which range over all reals. `IsClass μ 1 F G` is the pair `μ/2|y-x|² ≤ F(y)-F(x)-⟨G(x),y-x⟩ ≤ |y-x|²/2`; `IsClass.hasGradientAt` proves that `G` is the gradient.
Reproduce: `cd grand-mission-3/lean && lake exe cache get && lake build`. With 4 cores about 25 minutes, and about 12 GB of memory.

## Independent of Lean
The scripts read the integers from the Lean files and run heavy ball on the true function, solving the small quadratic programme behind every gradient (residual below 1e-10). The dynamics are coded separately from the generator of the certificates.
- `verify/test290.py`: 660,632 and 488,959 random settings, negative momentum, momentum above 1 and negative steps included: nobody reaches 0.1% by step 290. Smallest ratio seen 1.03e-3. Logs `verify/test290.txt`.
- `verify/edges290.py`: 110,164 corners of certified cells (smallest ratio 1.0002e-3) and 6,000 settings next to the borders `β = 0, 1, 1.699`, `γ = 0`, `γ = 2+2β`: no failure. It also runs the whole function at once: the start has length 1, and the step count equals the number of gradient calls for both methods. Log `verify/edges290.txt`.
- `verify/best290.py`: a short, incomplete search; its best setting needs 311 to 312 steps (`verify/best290.txt`). A later search found 298 (`../grand-mission-4/scripts/best298.py`, `../grand-mission-4/tests/results/kappa1000_best298.log`), so 290 is close to the truth for this function.
- `verify/old_example.c`, log `verify/old_example.txt`: repeats a test of the older 1,016-variable example. The test was made first and independently by Pip, the author's AI research assistant, at the author's direction; the author did not run it personally. Nesterov's method reaches the target in 131 steps, plain gradient descent in 133. Gradient descent with step size 1.9 needs 70.
- The integer checker exists twice, in Python (exploratory code, not part of this release) and in Lean; both accept all 6,983 cells.
A finite sample proves nothing; these runs only try to catch a mistake in the statement or the data.

## Not checked
No other person has read the proofs. No second proof checker was used. For the literature see Mission IV.
