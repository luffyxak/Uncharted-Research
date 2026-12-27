# How each claim was checked

| Claim | Status |
| --- | --- |
| Theorem A (starting pair) | **Lean 4**, `Tuning.one_function_defeats_every_tuning`, file `lean/HeavyBall.lean` |
| Theorem A' (start at rest) | **Lean 4**, `Tuning.one_function_defeats_every_tuning_from_rest`, file `lean/RestStart.lean` |
| Theorem B (random schedules against full knowledge) | paper proof only, `PROOFS.md` |
| Numbers for `T = 2` | floating-point semidefinite programs, not certified |
| "This construction cannot go below about 16" | small-angle calculation, not proved |
| Novelty | not established, see `LITERATURE.md` |

## Lean
- Lean 4.20.0, Mathlib v4.20.0 (commit in `lean/lake-manifest.json`), compiled from source because its download cache was blocked on the build machine.
- No `sorry`, no `native_decide`, no added axioms. Both theorems depend only on `propext`, `Classical.choice`, `Quot.sound` (printed at the end of each file).
- Fresh clone: the twelve files were cloned into an empty folder and built with `lake build`, reusing the compiled Mathlib. (The log is not part of this release.)
- Every declaration of the twelve files was fed to Lean's kernel a second time with the program that is now `../grand-mission-2/verify/Recheck.lean`. All accepted. It is the same kernel, so this guards against a broken build, not against a kernel bug.
- What the statements say, so that a reader need not trust the prose: `f` and its gradient `g` are chosen before `β, γ`; `g` is proved to be the gradient (`HasGradientAt`), 1-Lipschitz, and `f` satisfies the strong convexity inequality with `μ`
  (`IsClass`); the minimiser is the zero of `g`; `hb` is heavy ball as usually written; `β, γ, C, q` are arbitrary reals with `0 < q < 1 - 18μ`.

Reproduce: `cd grand-mission/lean && lake exe cache get && lake build`.

## Independent of Lean
- `verify/region_check.py`: 900,000 random and boundary settings inside the region and about 857,000 outside (seeds 2, 3, 11), with the final constants; the polygon condition computed directly from the complex orbit, the outside case from the roots. No failure.
- `verify/one_function.py`: one actual function, fixed starts, many settings including Polyak's. Final constants:
  - `μ = 1e-3`: 4,682 pieces, 61 settings. Fastest observed rate 0.98539. Theorem: at least 0.98200. Nesterov 0.96838. Polyak's setting does not converge.
  - `μ = 3e-4`: 4,299 pieces, 31 settings. Fastest 0.99942. Theorem: at least 0.99460. Nesterov 0.98268. Polyak's setting does not converge.
- `verify/rest_start.py`: the inequalities behind a first version of Theorem A' on 80 random settings. No failure.
- An early numerical test showed that a first constant, 64, was too weak to be of interest.

## Logs
`logs/region_check.txt`, `logs/one_function_*.txt`, `logs/rest_start_*.txt`: output of the checks above, 26 December 2026.
The build logs of this mission are not part of this release, because they show paths of the build machine.

## Not checked
No other person has read the proofs. Theorem B has not been formalised.
