# Published work we compared with (read 26 and 27 December 2026)
Searches used only general topics, names, titles and arXiv addresses. "Read" says how much we saw: *text* = the paper's text (long papers in the part the reader returned), *record* = abstract page or publisher record.

| Work | Read | What it proves | Order of choice |
| --- | --- | --- | --- |
| Polyak 1964, doi 10.1016/0041-5553(64)90137-5 | record | the method, quadratic tuning | |
| Ghadimi, Feyzmahdavian, Johansson 2014, arXiv 1412.7457 | record | global linear convergence for a range of parameters | |
| Lessard, Recht, Packard 2016, doi 10.1137/15M1009597 | record | rates by small semidefinite programmes; one function on which Polyak's tuning cycles (as reported in later papers) | tuning, then function |
| Badithela, Seiler, ACC 2019, 4081-4085 | record | exact limit of convergence for Polyak's tuning | tuning, then function |
| Drori, Teboulle 2014; Taylor, Hendrickx, Glineur 2017 | record | performance estimation; smooth strongly convex interpolation | |
| Taylor, Van Scoy, Lessard, ICML 2018 | record | best rate a quadratic potential can prove | |
| Danilova, Kulakova, Polyak 2020, doi 10.1007/978-3-030-35502-9_9 (arXiv 1811.00658) | record | heavy ball is not monotone | |
| Drori, Taylor 2022, J. Complexity 68, doi 10.1016/j.jco.2021.101590 | record | exact oracle complexity (distance) | |
| Wang, Lin, Wibisono, Hu, ICML 2022, arXiv 2206.11872 | text | acceleration under a condition on how the Hessian changes; version 3 has an erratum with one more condition | |
| **Goujaud, Taylor, Dieuleveut 2025, Math. Programming, doi 10.1007/s10107-025-02269-2 (arXiv 2307.11291, 2023)** | text | every tuning has worst-case rate >= (1-C/k)/(1+C/k), C > 50/3; polygon cycles in the plane | tuning, then function |
| Goujaud, Taylor, Dieuleveut 2025, arXiv 2502.19916 | text | two open problems (dimension one; neither cycle nor potential) | tuning, then function |
| Kassing, Weissmann 2024, arXiv 2410.16849 (version 2, Jan 2026) | record | local acceleration for smoother functions | |
| **Ma, Zhang, Sept 2026, arXiv 2609.08656** | record | convex case: no predetermined schedule reaches T^-2 | schedule, then function |
| **Pasechnyuk-Vilensky, Takac, Oct 2026, arXiv 2610.09912 (version 2)** | text | exact rate of Polyak's tuning; one function in dimension 5 and one start for all horizons; which tunings converge; **states that the results have Lean proofs** | tuning, then function |
| Fotopoulos, Helcig, Deck, Alsbach, Oct 2026, arXiv 2610.25104 | text | no acceleration in dimension one | tuning, then function |
| **Hernanz, Nov 2026, arXiv 2611.12310 (version 2)** | text | best rate 1-c(k)/k, c -> 8, also from rest; **finite-iteration bound**: at least (k/8-1) log(1/eps) - 1 iterations to shrink the distance by eps, on a function for the tuning | tuning, then function |
| Pasechnyuk-Vilensky, Takac, Nov 2026, arXiv 2611.13584 | text | exact constants for stationary parameters of a wider momentum family; **states that the results have Lean proofs** | tuning, then function |
| Orvieto, Dec 2026, arXiv 2612.10227 | text | heavy ball accelerates on classes with controlled higher derivatives; Theorem 7.4: **first hitting time of half the objective gap** from equal starts is at least of order sqrt(k) log k over an analytic class | tuning from class data, then function |
| Liu, Wu, Sun, Chen, Li, Qu, Oct 2026, arXiv 2610.10369 | text | matching bounds for the radius of guaranteed convergence; gradient warm-up | tuning, then function |
| He, Zhang, Sept 2026, arXiv 2609.09743 | record | convex case: randomised schedules beat O(1/T) | other class and method |
| Note by an AI system prompted by W. Gao, Sept 2026 (web.stanford.edu/~gwz) | text | convex case: T^(-3/2) lower bound for predetermined schedules; not peer reviewed, not cited in the paper | schedule, then function |
| Li, Wang, He, Wu, Xu, Wen 2024, arXiv 2403.11437 | record | Lean 4 proofs of convergence of first-order methods | |

## Candid comparison
- **Not new:** that heavy ball does not accelerate on the class; the rotating polygon (Goujaud, Taylor, Dieuleveut); spirals, starts at rest and finite-iteration bounds (Hernanz); one instance for all horizons for a fixed tuning, and Lean proofs about momentum methods (Pasechnyuk-Vilensky, Takac); first hitting times of the objective (Orvieto); orthogonal sums; potentials from semidefinite programmes; interpolation.
- **What we did not find elsewhere:** one function and one start fixed before every constant setting, with an explicit first-hitting bound of order k log(1/eps); a single 3-variable block that beats an interval of step sizes from one start at rest; hence O(log k) variables (but of order k affine pieces). All this for k >= 1e5, eps between e^-k and k^-12, up to step k^2. A certified pair 290/165 and a certified ceiling 528 at k = 1000.
- **How much that is worth:** the reversal of quantifiers can be had from the known results by a covering argument with a very large sum; the content is that it can be made explicit, small and finite-time. An expert may see the block as a natural extension of the known cycles.
- **Versions 0.2.1 to 1.0** made no new search. Pip compared the literature separately in the reviews of versions 0.1 and 0.2.
- **Limits of the search:** public indexes only, one evening, no specialist asked. This is no claim of being first.
- **Not opened:** the two public Lean packages of Pasechnyuk-Vilensky and Takac (our page reader could not open that site). What we say about them is what their papers say.
