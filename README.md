# Uncharted Research Project

Independent, AI-assisted mathematical research in optimization, with Lean-verified proofs and reproducible experiments.

**Akshay Menpara**, founder and research lead<br>
Independent Researcher, India · [akshaymenapara@gmail.com](mailto:akshaymenapara@gmail.com)

[Paper (PDF)](grand-mission-4/paper/main.pdf) · [Formal proofs](grand-mission-4/lean) · [Experiments](grand-mission-4/tests) · [Raw results](grand-mission-4/tests/results) · [Literature](grand-mission-4/LITERATURE.md) · [Verification](grand-mission-4/VERIFICATION.md) · [Reproduce](grand-mission-4/REPRODUCE.md) · [Cite](#how-to-cite)

> **Status:** AI-assisted research preprint, version 1.0, 27 December 2026. **Not peer reviewed.** No specialist has confirmed that the results are new, and we do not claim priority. Not submitted to a journal or preprint server.

## Purpose

The project asks precise questions about widely used methods and answers them in a form that others can check. A person sets the direction and the standards, AI assistants do most of the technical work, and a statement is called *proved* only if Lean's kernel accepts it or a written proof is given and named as such. Measurements are labelled as measurements. Errors that were found stay on record in [CORRECTIONS.md](grand-mission-4/CORRECTIONS.md).

## Main result: one function against every tuning

Polyak's heavy-ball method has two parameters, a momentum $\beta$ and a step $\gamma$:

```math
x_{t+1} = x_t + \beta\,(x_t - x_{t-1}) - \gamma\,\nabla f(x_t), \qquad x_{-1} = x_0 .
```

It was known that for every fixed pair $(\beta,\gamma)$ some smooth strongly convex function makes it slow. Those functions are chosen *after* the parameters. In practice the function comes first and the parameters are tuned to it. The paper studies that order.

**Theorem** (Theorem 1.1 and Corollary 1.2 of the paper). For every condition number $\kappa \ge 10^5$ there are one explicit function $F$, which is 1-smooth and $1/\kappa$-strongly convex in $O(\log \kappa)$ variables, and one starting point at rest, such that for every accuracy $\varepsilon$ with $e^{-\kappa} \le \varepsilon \le \kappa^{-12}$:

- **heavy ball**, for *all* real $\beta$ and $\gamma$, needs at least $\kappa \log(1/\varepsilon)/802$ steps before the objective gap is at most $\varepsilon$ times the initial gap;
- **Nesterov's method**, with its standard constant parameters, is at or below that level from step $\sqrt{\kappa} \log(2/\varepsilon)$ on.

Gradient descent needs at most $\lceil \kappa \log(1/\varepsilon) \rceil$ steps, so on this function the best tuning gains at most a constant factor over it.

<p align="center"><img src="docs/one-block.png" width="720" alt="Left: iterates for three step sizes, each running around its own octagon after a common start. Right: the height coordinate falls below two thresholds after the first two steps."></p>

*One building block. Two fixed pushes send every step size in an interval onto its own polygon, where it keeps circling (Figure 1 of the paper).*

### At condition number 1000

| Statement, for accuracy 0.1% of the initial gap | Steps | Status |
| --- | ---: | --- |
| On one function and start, every heavy-ball setting needs more than | 290 | proved in Lean |
| On the same function and start, Nesterov's method needs at most | 165 | proved in Lean |
| One fixed heavy-ball setting solves *every* function of the class within | 528 | proved in Lean |
| Smallest heavy-ball hit found on that function | 298 | measured |
| First hit of Nesterov's method on that function | 155 | measured |

Whether some function forces every setting to take more than 500 steps is **open**: the answer lies between 291 and 528.

### Limits

- **Extreme accuracy.** The condition $\varepsilon \le \kappa^{-12}$ is far beyond ordinary use: near $\kappa = 6.5 \cdot 10^5$ it means below $10^{-69}$. The theorem is about orders of growth and is not a practical comparison.
- **Weak constants.** The proved bound exceeds Nesterov's guarantee only from about $\kappa = 6.5 \cdot 10^5$ on.
- **Finite horizon.** The underlying bound is proved for steps $t$ with $t + 1 \le \kappa^2$.
- **Few variables, many pieces.** The function has $O(\log \kappa)$ variables but on the order of $\kappa$ affine pieces.
- **Constant parameters only.** Time-varying parameters, restarts and adaptive choices are not covered.
- **Constant accuracy.** A second theorem covers it for about $\kappa/(50000 \log \kappa)$ steps, with a function of order $\kappa^{14}$ variables.
- **Novelty.** Compared only with the literature we could find and read. We do not claim to be first.

### Measured first hits

Accuracy $\varepsilon = \kappa^{-12}$ on the complete function. These are floating-point results for particular settings, not optima, and the first two rows lie outside the range of the theorem.

| $\kappa$ | Nesterov | Heavy ball, smallest found | Ratio |
| ---: | ---: | ---: | ---: |
| 10,000 | 5,847 | 17,324 | 3.0 |
| 30,000 | 11,305 | 62,101 | 5.5 |
| 100,000 | 22,982 | 218,596 | 9.5 |
| 300,000 | 43,488 | 668,090 | 15.4 |

Settings and raw records: [`tests/results`](grand-mission-4/tests/results). Version 0.1 of the paper had measured a shortened function by mistake; the old and new numbers are in [CORRECTIONS.md](grand-mission-4/CORRECTIONS.md).

### Prior work

Non-acceleration of heavy ball, and the rotating polygon used here, are due to [Goujaud, Taylor and Dieuleveut](https://arxiv.org/abs/2307.11291). [Hernanz](https://arxiv.org/abs/2611.12310) found the best worst-case rate constant and a finite-iteration bound, for functions that depend on the tuning. [Pasechnyuk-Vilensky and Takáč](https://arxiv.org/abs/2610.09912) have exact rates with Lean proofs, and [Orvieto](https://arxiv.org/abs/2612.10227) has a bound on first hitting times of the objective. Section 2 of the paper and [LITERATURE.md](grand-mission-4/LITERATURE.md) say what is and is not new relative to these and other works.

## The four missions

| Mission | What it settled | Where |
| --- | --- | --- |
| **I** | One smooth function on which no constant setting converges at a rate better than $1 - 18/\kappa$, for $\kappa \ge 1000$. The slowness is asymptotic, with no step count. | [Proofs](grand-mission/PROOFS.md) · [Lean](grand-mission/lean) · [Checks](grand-mission/VERIFICATION.md) |
| **II** | The same with one start at rest and explicit step counts, the constant 8 in place of 18, and a version in one variable with constant 17. The functions with step counts are enormous. | [Proofs](grand-mission-2/PROOFS.md) · [Lean](grand-mission-2/lean) · [Checks](grand-mission-2/VERIFICATION.md) |
| **III** | At $\kappa = 1000$: more than 290 steps for every setting, at most 180 for Nesterov, and a ceiling of 560. **The goal of 500 steps was not reached.** | [Proofs](grand-mission-3/PROOFS.md) · [Lean](grand-mission-3/lean) · [Checks](grand-mission-3/VERIFICATION.md) |
| **IV** | The result above, for every $\kappa \ge 10^5$, and the sharper numbers 165 and 528 at $\kappa = 1000$. | [Paper](grand-mission-4/paper/main.pdf) · [Proofs](grand-mission-4/PROOFS.md) · [Lean](grand-mission-4/lean) · [Checks](grand-mission-4/VERIFICATION.md) |

An older example from Mission II, with 1,016 variables, showed why a slow rate is not enough: Pip, the author's AI research assistant, tested it independently at the author's direction, and Nesterov's method reached 0.1% in 131 steps, plain gradient descent in 133. That test helped refine the question that followed, which is about *first* hits.

The project has also worked on unrelated questions. They are not part of this repository.

## Quick start

```sh
git clone https://github.com/luffyxak/Uncharted-Research.git
cd Uncharted-Research
```

Run the following from the root of the clone. The numerical part needs Linux on x86-64, Python 3.13 and `g++`.

```sh
cd grand-mission-4
python3 -m pip install -r requirements.txt
g++ -O3 -std=c++17 tests/full_tower.cpp -o tests/full_tower
python3 scripts/nes165.py                              # the count 165: True at 165, False at 164
python3 tests/first_hit.py settings                    # first hits at the listed settings
python3 tests/cross_check.py tests/full_tower          # the same settings in a second, independent program
python3 tests/validate_oracle.py tests/full_tower 400  # three gradient solvers against each other
```

Expected: the hits of the table above, `different: 0` from the cross-check and `disagreements 0` from the last command. Each took under a minute on four cores.

The formal proofs need [`elan`](https://github.com/leanprover/elan), which installs Lean 4.20.0 from the `lean-toolchain` file:

```sh
cd grand-mission-4/lean
lake exe cache get   # compiled Mathlib v4.20.0
lake build           # about 40 minutes on four cores; imports Mission III's project
```

Expected: `Build completed successfully`, and for each of the seven main theorems only the axioms `propext`, `Classical.choice` and `Quot.sound`. The printed statements should match [`statements_and_axioms_v0.2.txt`](grand-mission-4/logs/statements_and_axioms_v0.2.txt). All other commands are in [REPRODUCE.md](grand-mission-4/REPRODUCE.md), and [PROOFS.md](grand-mission-4/PROOFS.md) maps each statement to its Lean name.

## Repository structure

```text
grand-mission-4/      Mission IV: the current paper and its evidence
  paper/              PDF, LaTeX source, figures, tables
  lean/               Lean 4 project: Tower (main theorem), Const, Bounds
  tests/              simulators, searches, raw results
  scripts/            exact arithmetic, smallest hit at condition number 1000
  logs/               build logs, printed statements and axioms
  pip-checks/         separate checks by Pip, the author's AI research assistant
grand-mission-3/      Mission III, imported by Mission IV's Lean project
grand-mission-2/      Mission II
grand-mission/        Mission I
PROVENANCE.md         fingerprints of the proof files, what was left out
CITATION.cff          citation data
LICENSES.md           which licence covers which file
SHA256SUMS            checksum of every file
```

## Version history of the paper

| Version | Change |
| --- | --- |
| **1.0** | First public release. Only labels, the paragraph on sources and this history changed in the paper; two outdated statements in Mission III's documents corrected. |
| **0.2.2** | Presentation only: page design, typography, redrawn figures from the same data. |
| **0.2.1** | Editorial pass: author and AI statements, wording of definitions, reproducibility section. |
| **0.2** | Experiments repeated on the complete function, prior work corrected, scope spelled out. |
| **0.1** | First complete draft. |

All are dated 27 December 2026; the versions before 1.0 were internal drafts. No theorem, proof or Lean file changed after version 0.1. Details: [CHANGELOG.md](grand-mission-4/CHANGELOG.md) and [PROVENANCE.md](PROVENANCE.md).

## Contributions and use of AI

**Akshay Menpara** conceived, initiated and directed the project, set its objectives and standards, commissioned and reviewed independent AI-assisted verification, and decides what is released. He does not claim to have derived the mathematics or to have run the computations personally.

Two AI assistants worked under his direction. Both are software, not authors.

- **Claude**, made by Anthropic, developed the constructions and proofs, wrote the Lean code and the programs, ran the experiments, searched the literature and drafted the manuscript. In the first mission Claude proposed the heavy-ball method as the topic, at the author's request; the author set the targets of Missions II to IV.
- **Pip**, the author's AI research assistant, independently tested the numbers, made its own Lean build of version 0.1, compared the literature and reviewed the manuscript. One of Pip's reviews found the experimental error corrected in version 0.2.

The conventional proofs, the literature section and the interpretation have been checked by AI assistants only. Full statement: [CONTRIBUTIONS.md](grand-mission-4/CONTRIBUTIONS.md).

## Feedback from specialists

Corrections and criticism are welcome, above all on three questions:

1. Is the combination new: one common function and start, $O(\log \kappa)$ variables, and an explicit bound on the first hitting time?
2. Are the conventional proofs in Section 4 of the paper correct and readable?
3. Does the result matter, and what would make it matter more?

Please write to [akshaymenapara@gmail.com](mailto:akshaymenapara@gmail.com).

## How to cite

> Akshay Menpara. *One function against every tuning: finite-time lower bounds for the heavy-ball method with a logarithmic-dimensional construction.* Research preprint, version 1.0, 29 December 2026. Not peer reviewed. https://doi.org/10.5281/zenodo.25758441

The preprint is on Zenodo under this DOI. There is no arXiv number. The same data are in [CITATION.cff](CITATION.cff).

## Licence

Code and Lean proofs: [Apache License 2.0](LICENSE). Paper, documents, figures and raw results: [CC BY 4.0](LICENSE-CC-BY-4.0.txt). [LICENSES.md](LICENSES.md) lists the files and what is not covered.
