# How to repeat everything
All commands start in the folder that contains `grand-mission-3/` and `grand-mission-4/` (the root of the repository).

## 1. Needed
Linux on x86-64 (the C++ program uses 80-bit long double), Python 3.13 with the packages of `grand-mission-4/requirements.txt`, g++, `elan` (it installs Lean 4.20.0 from `lean-toolchain`), a TeX distribution with latexmk and the packages newtx, inconsolata, tex-gyre and titlesec (on Ubuntu 24.04: `latexmk texlive-latex-extra texlive-fonts-extra texlive-plain-generic tex-gyre`).

## 2. The formal proofs
```
cd grand-mission-4/lean
lake exe cache get     # downloads compiled Mathlib v4.20.0
lake build             # about 40 minutes on four cores, up to 3 GB for a large certificate file
```
The build ends by printing the statements and the axioms of the seven main theorems (`All.lean`). Expected: "Build completed successfully", and for each theorem only `propext`, `Classical.choice`, `Quot.sound`. Compare with `grand-mission-4/logs/statements_and_axioms_v0.2.txt`. (`lake exe cache get` could not be tried on the build machine, where the download is blocked; there, Mathlib had been built earlier from the same commit.)

## 3. The numbers
```
cd grand-mission-4
python3 -m pip install -r requirements.txt
g++ -O3 -std=c++17 tests/full_tower.cpp -o tests/full_tower
python3 tests/first_hit.py settings                    # overwrites tests/results/settings.json with the same first hits
python3 tests/cross_check.py tests/full_tower          # 13 recorded settings, both programs: "different: 0"
python3 tests/validate_oracle.py tests/full_tower 400  # 41,200 synthetic points, 0 disagreements
python3 tests/tower_full.py 1e5 900 21                 # random settings against the bound of Theorem 1.1
python3 tests/quad_long.py 1e5 10900 1                 # quadratics up to t = kappa^2
python3 scripts/nes165.py                              # 165 passes, 164 fails
python3 scripts/best298.py                             # smallest hit known at kappa = 1000: 298
```
Expected first hits (Nesterov; heavy ball at the audit setting; smallest heavy-ball hit found):

| kappa | Nesterov | audit setting | smallest found |
| ---: | ---: | ---: | ---: |
| 10,000 | 5,847 | 17,842 | 17,324 |
| 30,000 | 11,305 | 63,243 | 62,101 |
| 100,000 | 22,982 | 305,207 | 218,596 |
| 300,000 | 43,488 | 917,008 | 668,090 |

The setting (0.993888, 0.09485) at kappa = 10,000 gives no hit within 30,000 steps. These are measurements for particular settings, not optima.

Optional, long: the searches, `python3 tests/first_hit.py search KAPPA N1 N2 2 [62.1 971]` with (KAPPA, N1, N2) = (1e4, 2000, 1500) without the last two numbers, and (3e4, 1200, 1000), (1e5, 600, 700), (3e5, 300, 600) with them.

## 4. The paper
```
cd grand-mission-4
python3 paper/make_tables.py     # tables from tests/results, identical to the ones supplied
python3 paper/figures.py         # figures
cd paper && latexmk -pdf main.tex
```

## 5. Pip's checks
`pip-checks/README.md` describes the separate checks by Pip, the author's AI research assistant, and how to repeat them.

## 6. Unchanged proof files
`git rev-parse HEAD:grand-mission-4/lean HEAD:grand-mission-3/lean` prints the fingerprints of the two Lean projects. They must equal the ones in `../PROVENANCE.md`, which belong to the files that were compiled.
