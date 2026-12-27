# What was checked, and how
| Claim | Kind of evidence |
| --- | --- |
| A, A', B, C, D (see `PROOFS.md`) | **Lean 4.20.0 + Mathlib v4.20.0**, axioms `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`, no added axiom. Rebuilt from a fresh clone: `logs/clean_build.log` |
| Data behind C and D | exact rational or integer certificates, checked inside Lean |
| Count 10m+13, Proposition 4.8, remark on gradient descent | paper proof only |
| 155, 298, the measured columns of Table 1, stress tests | floating point, particular settings; no optimum is claimed |
| ceiling could be about 525, or 520 with a time-varying potential | floating point, no certificate |
| nobody has published this | not a claim; see `LITERATURE.md` |

## Run it (from the root of the repository)
```
(cd grand-mission-4/lean && lake build)        # everything, ends with statements and axioms (All.lean)
cd grand-mission-4
python3 -m pip install -r requirements.txt
g++ -O3 -std=c++17 tests/full_tower.cpp -o tests/full_tower
python3 tests/validate_oracle.py tests/full_tower 400        # three gradient solvers against each other
python3 tests/first_hit.py settings                          # audit settings, Nesterov, the no-hit case, old shortened function
tests/full_tower 100000 0.99954 0.00534 0 350000             # one of them with Pip's program
python3 tests/first_hit.py search 1e5 600 700 2 62.1 971              # bounded search (1e4: 2000 1500 2; 3e4: 1200 1000 2 62.1 971; 1e5: 600 700 2 62.1 971; 3e5: 300 600 2 62.1 971)
python3 tests/cross_check.py tests/full_tower                # every recorded setting again with Pip's program
python3 tests/tower_full.py 1e5 900 21                       # main theorem against the true dynamics, all blocks
python3 tests/quad_long.py 1e5 10900 1                       # quadratics up to t = kappa^2, 60 digits
python3 scripts/nes165.py                                    # 165 passes, 164 fails, exact arithmetic
python3 scripts/best298.py                                   # smallest hit known on the kappa = 1000 function
python3 paper/make_tables.py && python3 paper/figures.py && (cd paper && latexmk -pdf main.tex)
```
Versions: Lean 4.20.0, Mathlib v4.20.0 (`c211948581bde9846a99e32d97a03f0d5307c31e`), Python 3.13.18, packages in `requirements.txt`, g++ with `-O3 -std=c++17` on x86-64 (long double = 80 bit).
Mathlib's download cache was blocked on the build machine, so Mathlib came from an earlier build of the same commit there; every file of this project was compiled again. That takes about 40 minutes on four cores and up to 3 GB for each large certificate file.
The random runs use fixed seeds and fixed numbers of tries, so they repeat exactly on the same library versions.

## Version 1.0: what was and was not repeated
- **Not repeated:** the Lean build, the long searches, the stress tests and the drawing of the figures. No file they depend on changed: the two Lean projects have the fingerprints of the versions that were compiled (`../PROVENANCE.md`).
- **Paper:** compiled again and every page looked at. Statements, equations, proofs, tables and captions are identical to 0.2.2. Rendered pages 1 to 14 and 18 differ from 0.2.2 only in the version label.
- **Repeated from a clean copy:** `make_tables.py` (tables identical); `nes165.py` (165 passes, 164 fails); `cross_check.py` (13 recorded settings, "different: 0"); `validate_oracle.py` (41,200 points, 0 disagreements); Pip's own simulator on the same 13 settings (13 / 13, logs identical byte for byte) and Pip's exact check of 165; `../grand-mission-3/verify/old_example.c` (131 and 133).
- **In part:** at kappa = 1000 the first hits 298 (heavy ball) and 155 (Nesterov), and at kappa = 10,000 the hits 5,847, 17,842 and 17,324 with the Python solver. For these and for `validate_oracle.py` the unchanged Python code ran in the plain interpreter, without Numba's compiler. The other rows of Table 1 were repeated with the two C++ programs only.
- **Not repeated:** Pip's exact check of the 528-step certificate (its earlier log is in `pip-checks/audit-logs/`; Lean checks the same certificate).

## Version 0.2.2: what was and was not repeated
- **Not repeated:** the Lean build and the long searches, because nothing they depend on changed. Every Lean file, certificate, raw result, table and Mission III file had the same git hash as in 0.2.1.
- **Repeated:** paper compiled and every page looked at; all statements, equations, proofs, tables and captions compared with 0.2.1; plotted coordinates of all four figures compared, identical; `nes165.py`, `best298.py`, `make_tables.py`, `first_hit.py settings`, `cross_check.py` (13 settings, "different: 0") and `validate_oracle.py` (41,200 points, 0 disagreements) run again from a clean copy, with the known results.

## Version 0.2.1: what was and was not repeated
- **Not repeated:** the Lean build and the long searches. No Lean file, program or measured value changed. The files were compared by hash: the whole of `grand-mission-3/` against the end of Mission III, and `grand-mission-4/lean/` against versions 0.1 and 0.2. Two clean builds of ours (0.1 and 0.2) and Pip's own build of 0.1 cover these bytes.
- **Repeated:** paper compiled, all pages looked at; tables made again from the raw results (identical); figures drawn again; listed settings, cross-check, 165 and 298 run from an unpacked copy.
- **Pip's review of 0.2** (programs and logs in `pip-checks/`): all 13 recorded settings give the same first hit in Pip's original program; 240 fresh random settings and 2,000 fresh quadratic settings without a failure; the certificate for 528 and the count 165 checked again in exact arithmetic.
- **Residuals.** Each program has its own. Ours (Python): at most 5.3e-15 in the searches and listed settings, 9.7e-15 in the stress tests. The C++ program: at most 1.05e-13 in `tests/results/cross_check.log`, 8.3e-14 in Pip's own runs, with no unresolved gradient in the 13 recorded runs.
- **Gradient comparison.** Its 41,200 points are synthetic. At 369 of them (blends of the two launch planes) the C++ program did not meet its own stricter stopping rule; the two programs still agree there within 2.1e-7.

## Version 0.2: the full function
Version 0.1 measured first hits on a function without its large polygon blocks (`CORRECTIONS.md`, item 4). Now:
- Pip's program (`tests/full_tower.cpp`, long double) and ours (`tests/tower_full.py`, double, other formulas) give the same first hit in all listed cases, for heavy ball and Nesterov, on the complete and on the shortened function;
- both agree on 41,200 single gradients, and ours agrees with the old solver that lists all corners wherever listing is possible;
- a hit needs a computed crossing. No crossing gives `None` ("no hit"), never the cap and never 0;
- `scripts/best298.py` had the same weakness in principle (cap + 1 for no hit) and was repaired; its result did not change;
- the audit's own scripts were run again; seven of eight logs are identical byte for byte, the eighth differs only in the last digits (at most 5e-11 in the ratios).

## Audit of the usual traps
- **Order of quantifiers.** In Lean, `forall b c t` stands inside `exists f g x0`. B and C the same. D is the other way round on purpose: one setting, then every function.
- **Time index.** `hb ... (t+1)` is after `t` gradient steps. C covers t = 0..290, so the first hit is at 291 or later. D says 528 steps are enough for every t >= 528.
- **Start.** The same `x0` for heavy ball and Nesterov, both at rest. In C it has length 1. In A it does not (scale it if you like: both sides are quadratic in scale).
- **Dips.** All lower bounds are for every single t, not for two neighbouring steps and not for a limit.
- **Parameters.** All real b and c, negative and huge ones included. No measure-zero exceptions.
- **Edge cases tried:** c = 0, b = 0, b = 1, b > 1, b < 0, the borders 1-b = 399 mu and c = 100(1-b), which `tower_full.py` samples more often.
- **Baselines.** Gradient descent (b = 0, c = 1) reaches eps in at most kappa log(1/eps) steps on any function of the class, so A' is sharp in order, up to the constant 802.
- **Not circular.** `tower_full.py` finds each gradient by projection or by solving the block's quadratic programme; it never uses the claimed path.
