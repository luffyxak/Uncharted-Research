# What was known, and who gets credit
State of 26 December 2026. **No new literature search was made for Mission II.** Only the abstract pages of papers already known from Mission I were opened. So novelty is **not established**. The later and fuller comparison is [Mission IV's](../grand-mission-4/LITERATURE.md).

| Source | What it shows | Relation to this round |
| --- | --- | --- |
| Goujaud, Taylor, Dieuleveut, arXiv 2307.11291 (Math. Program. 2025) | for every setting a function on which heavy ball cycles or is slow; stable cycles | the polygon orbit and its stability are theirs |
| Hernanz, arXiv 2611.12310 (abstract read again) | best worst-case rate over all settings is `1 - c(κ)/κ`, `c(κ) → 8`, in every dimension from two up; "a tuning that is faster than 1−8/κ on quadratics follows a slowly decaying spiral on some function of two variables" | **the constant 8 and the decaying spirals are his.** There the function is chosen after the setting. Theorem 4 has one function and one start for all settings. His matching upper bound shows that our 8 is asymptotically exact |
| Fotopoulos, Helcig, Deck, Alsbach, arXiv 2610.25104 (abstract read again) | no acceleration over the class of functions of **one** variable | **first in dimension one.** Function chosen after the setting. Theorem 5 has one function for all settings and an explicit constant |
| Pasechnyuk-Vilensky, Takáč, arXiv 2610.09912 (abstract read again) | exact rate for Polyak's setting; for that setting one function in dimension five is worst at every horizon; starts at rest | "one function, every horizon" already exists there, for one setting. Theorems 1 to 3 need all settings |
| "Sharp Initialization Guarantees", arXiv 2610.10369 | attracting cycles, one setting at a time | used only as background |
| Taylor, Hendrickx, Glineur 2017 | when values and gradients come from a function of the class | used in `verify/all_time.py` |
| Nesterov 2004 | the accelerated guarantee in Theorem 3 | |
| Mission I, `../grand-mission/` | one function for all settings, constant 18, "eventually" | improved here |

**What was not found in these sources:** the order of quantifiers (one function and one start at rest against all settings) with an explicit iteration count; growing spirals that pay for the number of pieces; the scale-nested function of one variable; the area argument for large momentum; the formal proofs.
**What is not:** heavy ball's failure as such, the constant 8, polygon cycles, spirals, dimension one.
The abstracts were read, not the full papers. Somebody who knows this literature should check before any claim of priority.
