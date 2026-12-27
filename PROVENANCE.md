# Where these files come from
Release 1.0, 27 December 2026. The project was developed in a private repository. This one starts with the release and holds the files that belong to the published work.

## The proof files are the ones that were compiled
| Lean project | Fingerprint (git tree hash) | Compiled |
| --- | --- | --- |
| `grand-mission-4/lean` | `8690dbb9d25a41cff2f905b2d0057cac889b1271` | from a fresh clone for versions 0.1 and 0.2, and independently by Pip for version 0.1 |
| `grand-mission-3/lean` | `0fffc025f63b682ec627831709e13f56d408595c` | with Mission III, and again with Mission IV, which imports it |
| `grand-mission-2/lean` | `a50e3591efab915c70b699fce0157f6275da8cf6` | with Mission II |
| `grand-mission/lean` | `43baf293aad2695cce0bd93fe17b9f7fbf4fe2d4` | with Mission I |

`git rev-parse HEAD:grand-mission-4/lean` prints the fingerprint of a folder in your clone. It covers the name and every byte of each file in it. The Lean projects were not compiled again for release 1.0, because no proof file changed.

`SHA256SUMS` lists a checksum for every other file: `sha256sum -c SHA256SUMS`.

## Changed against the reviewed version 0.2.2
The LaTeX source in labels, the paragraph on sources and the version history; the README and the documents listed in [CHANGELOG.md](grand-mission-4/CHANGELOG.md). All statements, equations, written proofs, tables, figures, programs in `tests/`, raw results and logs are the same.

## Left out
Working notes, internal reports, exploratory search code, the text of the AI reviews, build logs that show paths of the build machine, and rounds of the project on unrelated questions. None of this is needed to check a claim.

Some comments inside proof files and programs still name files that are not here. They were left alone so that the files stay identical to the checked ones:
- `explore/...` and `scripts/emit_ceil.py` in Lean files: the programs that *found* certificates. Lean checks the certificates themselves.
- `../verify/run3/Recheck.lean` in the two copies of `Recheck.lean`: the same program under an older path. Usage: `lake env lean --run ../verify/Recheck.lean Main`.
- `../audit/...` in `grand-mission-4/tests/full_tower.cpp`: now `grand-mission-4/pip-checks/previous-independent/numerical-audit/full_tower.cpp`.
- `REPORT` or "round" in some comments: internal reports and earlier stages of the project.

## Work of others
No file of Mathlib or of another project is included. Lean, Mathlib and the Python packages are downloaded by the reader and keep their own licences. `Recheck.lean` follows the method of the Lean community's `lean4checker`: it replays compiled declarations through Lean's kernel with `Lean.Replay`. Results of others are credited in Section 2 of the paper and in the `LITERATURE.md` files.
