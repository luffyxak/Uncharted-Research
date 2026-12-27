# Separate checks by Pip, the author's AI research assistant
Programs and numerical logs of Pip's review of version 0.2, unchanged. The first hits, the certificate for 528 steps and the count 165 were checked here with programs that do not use the project's own code. These are software checks. They are not human peer review.

| File | What it checks |
| --- | --- |
| `previous-independent/numerical-audit/full_tower.cpp` | Pip's original simulator of the complete function, in long double arithmetic. `../tests/full_tower.cpp` is based on it; the comment at its top gives the path this file had in the development record |
| `independent_replay.py` | the 13 recorded settings with that simulator; output in `audit-logs/`, summary in `audit-logs/independent-replay.log` |
| `previous-independent/numerical-audit/ceiling_exact_528.py` | the certificate behind Theorem 1.5 (528 steps) in exact rational arithmetic |
| `nesterov165_exact.py` | the count 165 of Theorem 1.4 in exact arithmetic |
| other files in `audit-logs/` | the project's own programs, run again by Pip with fresh seeds |

## Repeat them
In an empty folder outside the repository, with `REPO` set to the path of the clone:
```
mkdir -p new audit-logs
ln -s "$REPO/grand-mission-4" new/grand-mission-4 && ln -s "$REPO/grand-mission-3" new/grand-mission-3
g++ -O3 -std=c++17 "$REPO/grand-mission-4/pip-checks/previous-independent/numerical-audit/full_tower.cpp" -o independent-full-tower
python3 "$REPO/grand-mission-4/pip-checks/independent_replay.py"          # ends with: TOTAL 13 / 13
python3 "$REPO/grand-mission-4/pip-checks/nesterov165_exact.py"           # 164 False, 165 True
python3 "$REPO/grand-mission-4/pip-checks/previous-independent/numerical-audit/ceiling_exact_528.py"   # needs sympy; ends with PASS
```
