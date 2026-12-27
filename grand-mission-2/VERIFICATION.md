# How each claim was checked
| Claim | Status |
| --- | --- |
| Theorem 1, error ≥ 1/8 up to `κ/(50000 log κ)` | **Lean**, `Tuning.finite_time_obstruction` |
| Theorem 2, bound at every step | **Lean**, `Tuning.all_time_obstruction` |
| Theorem 3, from step `130 √κ log κ` on | **Lean**, `Tuning.no_acceleration`; that the right side bounds Nesterov's method is textbook, not in Lean |
| Theorem 4, constant 8 | **Lean**, `Tuning.sharp_constant`; that 8 is optimal is Hernanz's theorem, taken from his abstract |
| Theorem 5, dimension one, constant 17 | **Lean**, `Tuning.one_dimension` |
| Theorem 6, no common start in dimension one | **Lean**, `Tuning.one_dimension_no_common_start` |
| Dimension counts, one function for Theorems 1 to 4 | paper remark |
| Visible function at κ = 1000 | experiment |

## Lean
Lean 4.20.0, Mathlib v4.20.0 (commit in `lean/lake-manifest.json`, compiled from source). 34 files, about 7,400 lines, no `sorry`, `admit`, `native_decide` or added axiom. Each theorem depends only on `propext`, `Classical.choice`, `Quot.sound`.
- **Fresh clone.** All 34 files were cloned into an empty folder and built there with `lake build`, reusing only the compiled Mathlib. The Lean files have not changed since. (The log is not part of this release, because it shows paths of the build machine.)
- **Second pass.** Every declaration of the 34 files was given to Lean's kernel again (`verify/Recheck.lean`), one file at a time. All accepted: `logs/kernel-recheck.txt`. A first try with three files at once ran out of memory; that was the machine, not a rejection.
Reading the statements without trusting the prose (`lean/Main.lean` prints them): `hb` is shown there to be heavy ball by definition (`rfl`); `f, g, a` are chosen before `β, γ`; `β, γ` range over all reals; `‖a‖ = 1`, minimiser `0`; `g` is proved to be the gradient of `f` (`HasGradientAt`, in dimension one `HasDerivAt`),
Lipschitz with constant 1, and `IsClass μ 1` is the pair of inequalities `μ/2|y-x|² ≤ f(y)-f(x)-⟨g(x),y-x⟩ ≤ |y-x|²/2`. The last iterates `x_t, x_{t+1}` start from `x_0 = x_1 = a`.
Reproduce: `cd grand-mission-2/lean && lake exe cache get && lake build`.

## Independent of Lean (Python, C)
- `verify/all_time.py` (seeds 1 to 4, 40 and 110 digits), Theorem 2. 1,000 settings outside the resonant region, among them the region's edges at distances down to 1e-25: bound holds, smallest ratio to the bound 3e5. Twelve spirals inside, edges included, up to 6,000 steps:
  about 118,000 published interpolation inequalities (Taylor, Hendrickx, Glineur) hold, and runs at settings that are wrong by `κ^{-14}` stay in the tube. The tube is used to less than 1e-12: the constants are very generous. Log `logs/all_time.txt`.
- `verify/one_dim.py` (seeds 1 to 4, 50 digits), Theorem 5. 6,000 settings, edges included: a cycle with admissible slopes exists for each. One function with six nested cycles was built and run: 60 runs of 6,000 steps at slightly wrong settings stayed on their cycles; 154 settings outside the region: slowest start never faster than `1-17/κ`. Log `logs/one_dim.txt`.
- `verify/piece_check.py`, `verify/spiral_region.py`, `verify/sharp_region.py`: spirals of Theorems 1 and 4. 400,000 and 882,000 settings, no failure; smallest margin for constant 8 is 0.0095. An exploratory scan that is not part of this release: the smallest constant that this construction allows is 6.99, 7.65, 7.89, 7.97 at κ = 1e3 to 1e6.
- `verify/visible.c`, `visible_eval.py`, `visible_attack.py`: the visible function, with the true projection for every block. `results/`.

## Not checked
No other person has read this. The kernel recheck uses Lean's own kernel, not a second implementation. The theorems of other authors are quoted from abstracts.
