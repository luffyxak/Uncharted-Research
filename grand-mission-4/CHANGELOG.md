# Changelog of the paper and its evidence
Versions 0.1 to 0.2.2 were internal drafts. Their files, reviews and working notes are not part of this release, so a few rows describe files that are not here.

## 1.0, 27 December 2026 (first public release)
Reason: preparation for release. No theorem, proof, equation, reference, measured value, table entry, Lean file, test program or raw result changed against 0.2.2 (`../PROVENANCE.md`).

| File | Change |
| --- | --- |
| `paper/main.tex`, `paper/main.pdf` | version label "Research Preprint" instead of "Research Preprint Draft"; the paragraph on sources names this repository and how to check that the Lean files are the compiled ones; "preprint" for "draft" in the AI statement; version history entry |
| `../grand-mission-3/VERIFICATION.md` | the test of the 1,016-variable example credited to Pip instead of the author; the outdated 312 corrected to 298 |
| `CORRECTIONS.md` | items 15 and 16 |
| `CONTRIBUTIONS.md`, `REPRODUCE.md`, `VERIFICATION.md`, `LITERATURE.md`, `../grand-mission/VERIFICATION.md`, `../grand-mission-2/`, `../grand-mission-3/` (documents only) | references to files outside this release removed or explained |
| `pip-checks/README.md`, `../grand-mission/LITERATURE.md`, `../PROVENANCE.md`, `../CITATION.cff` | new |
| `scripts/` | two programs left out that need files outside this release: the comparison of drafts, and the generator of `Bounds/Ceil528.lean` (its certificate is in the Lean file and is checked there) |

## 0.2.2, 27 December 2026 (internal draft)
Reason: the author's request for a presentation pass. Layout only: no theorem, proof, equation, reference, qualification, table entry, Lean file, test program or raw result changed.

| File | Change |
| --- | --- |
| `paper/main.tex` | **Fonts:** Times-compatible text (newtx) with matching mathematics, Inconsolata for code, instead of Latin Modern. **Page:** text width 155 mm, less space at the top, running head with short title and preprint label, line spacing 1.03. **Title block:** regular weight instead of bold, two sizes, compact author and version lines. **Abstract:** three paragraphs instead of one, same words. **Headings:** one hierarchy; opening words of long paragraphs set as run-in headings; steps and cases of proofs start on a new line; items (a) and (b) in the proof of Lemma 4.7 on lines of their own. **Links:** dark blue instead of invisible. **Breaks:** no widows or orphans, statements kept on one page, command list on one page with its comments aligned. **Text added:** version label, date line, a row for version 0.2.1 in the commit table, "versions 0.2.1 and 0.2.2" in the sentence on compared hashes, the version history entry |
| `paper/figures.py`, `paper/fig/` | all four figures drawn at printed size in a matching typeface; Figure 1 (a) with equal axis ranges and its legend beside it; the plotted coordinates and all words are the same as before |
| `paper/refs.bib`, `paper/main.bbl` | the capital in "Łojasiewicz" protected (it was printed in lower case in two titles); addresses in text type |
| `paper/main.pdf` | compiled again, 18 pages (was 19) |
| `REPRODUCE.md`, `VERIFICATION.md` | version number, LaTeX packages, pointers |
| `../README.md`, `../docs/` | new front page with Figure 1 as a picture |

## 0.2.1, 27 December 2026 (internal draft)
Reason: Pip's review of version 0.2 and the author's instructions for a final editorial pass. No theorem, proof, Lean file, test program, raw result or table entry changed.

| File | Change |
| --- | --- |
| `paper/main.tex` | author block and label "Research Preprint Draft; Not Peer Reviewed"; new statements on author contributions and AI assistants, placed after the conclusion; abstract rewritten with keywords; "at most" and "larger than" as in the definition of a hit; threshold 650,000 marked as approximate; residuals given separately for the Python and the C++ program; the 369 synthetic gradient points disclosed; the 1,016-variable test attributed to Pip, with both numbers; conclusion with limits; reproducibility section points to the reviewer package instead of the private repository address; Table 2 explains its sources; version history |
| `paper/figures.py`, `paper/fig/scaling.pdf` | Figure 3, left: axis label "first hitting step" (was "first step below ..."); same data |
| `paper/main.pdf` | compiled again, 19 pages |
| `PROOFS.md`, `LITERATURE.md` | same wording corrections, version number |
| `CORRECTIONS.md` | items 10 to 14 |
| `VERIFICATION.md` | what was and was not repeated; residuals and synthetic points |
| `scripts/gen_nes.py` | relative path; output identical |
| `CONTRIBUTIONS.md`, `REPRODUCE.md` | new: who did what; full instructions |

## 0.2, 27 December 2026 (internal draft)
Reason: Pip's independent audit of version 0.1. No Lean file, theorem or proof changed.

| File | Change |
| --- | --- |
| `tests/tower_full.py` | all polygon blocks; gradients by projection and a support oracle instead of listed corners; relative residuals; tests against the true start gap; fixed number of settings instead of a time limit |
| `tests/first_hit.py` | rewritten: complete function, explicit no-hit results for both methods, listed settings and repeatable search, all settings saved to the last digit |
| `tests/full_tower.cpp` | new: Pip's simulator, plus a gradient mode and clearer output |
| `tests/validate_oracle.py` | new: compares three gradient solvers |
| `tests/cross_check.py` | new: every recorded setting again with Pip's program |
| `tests/quad_long.py` | fixed number of settings instead of a time limit |
| `tests/results/` | new: all raw results and logs |
| `tests/v0.1/` | the old programs and logs on the shortened function, marked as superseded |
| `scripts/best298.py` | no hit is no longer reported as cap + 1; fixed number of tries; wording ("smallest found") |
| `requirements.txt` | new: package versions |
| `paper/main.tex` | version 0.2: Section 6 with Table 1 and Figure 3 rewritten, Table 2 and Appendix B new, Section 2 corrected, scope paragraph after Corollary 1.2, remark after Theorem 1.3, limits, question on the constant, conclusion, commands, version history, author and AI statements |
| `paper/refs.bib` | published versions of three references, revised versions of four, two new references |
| `paper/make_tables.py`, `paper/tab_*.tex` | new: tables made from the raw results |
| `paper/figures.py`, `paper/fig/scaling.pdf`, `paper/fig/kappa1000.pdf` | Figure 3 from the new data |
| `paper/main.pdf`, `paper/main.bbl` | compiled again |
| `logs/*_v0.2.*` | new: second clean Lean build |
| `PROOFS.md`, `VERIFICATION.md`, `LITERATURE.md`, `CORRECTIONS.md` | brought in line |
| `CHANGELOG.md` | new |

## 0.1, 27 December 2026 (internal draft)
First complete version of this round.
