# What was known, and who gets credit
State of 26 December 2026. **No new literature search was made for Mission III.** Novelty is **not established.** The sources below are the ones recorded in Missions I and II, plus textbook methods. The later and fuller comparison is [Mission IV's](../grand-mission-4/LITERATURE.md).

| Source | What it gives | Used here for |
| --- | --- | --- |
| Goujaud, Taylor, Dieuleveut, arXiv 2307.11291 | for every heavy-ball setting a function on which it cycles or is slow | the starting point: orbits on polygons, one setting at a time |
| Hernanz, arXiv 2611.12310 (abstract) | best worst-case rate `1 - c(κ)/κ`, `c → 8`; slowly shrinking spirals | explains why shrinking orbits exist below `γ/(1-β) ≈ 7.9` |
| Pasechnyuk-Vilensky, Takáč, arXiv 2610.09912 (abstract) | exact rate for Polyak's setting; one function worst at every horizon for that setting | related finite-time view for one setting |
| Drori, Teboulle 2014; Taylor, Hendrickx, Glineur 2017 | performance estimation; when values and gradients come from a function of the class | the search for blocks and the interpolation inequality in `Ceiling.lean` |
| Lessard, Recht, Packard 2016; Taylor, Van Scoy, Lessard 2018 | proving rates with a quadratic potential found by a semidefinite programme | the method of the ceiling theorem |
| Polyak 1964; Nesterov 1983, 2004 | heavy ball; the accelerated method and its guarantee | the two methods compared; `nes_rate` is the textbook argument |
| Mathlib v4.20.0, Clarabel, SciPy/HiGHS, Numba | software | Lean library, convex solvers |
| Missions I and II of this project | one function against all settings, eventually or from `130 √κ log κ` steps | the block function (`Block.lean`), the sum, the bounds for quadratics |

**What was not found in these sources:** one block that follows the same gradient sequence for a whole box of settings; the mixture weighted by share of the starting gap at a fixed tolerance; the certified cover of the whole plane in Lean with integer Taylor models; the pair 290 / 560.
**What is not:** heavy ball's failure for single settings, orbits, spirals, potentials found by semidefinite programmes, the interpolation inequality.
Somebody who knows this literature should check before any claim of priority.
