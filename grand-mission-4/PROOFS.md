# Where the proofs are
The complete conventional proof of the main theorem is Section 4 of `paper/main.pdf`. This page maps statements to Lean and says what each one rests on.

Normalisation: L = 1, mu = 1/kappa. Heavy ball `x(t+1) = x(t) + b (x(t)-x(t-1)) - c grad f(x(t))`, start at rest `x(-1) = x(0)`. In Lean `hb g b c x0 x0 (t+1)` is the iterate after `t` steps, so index `s` in statement B means `s-1` steps.

| Statement (order of quantifiers as written) | Lean | Status |
| --- | --- | --- |
| **A.** For every kappa >= 1e5 there are one F and one x0 such that for all real b, c and every t with t+1 <= kappa^2: F(x_t) >= kappa^-6 (1-200/kappa)^(2t) F(x0); Nesterov: F <= 2 (1-1/sqrt kappa)^t F(x0) | `Tuning.universal` (`Tower/Main.lean`) | Lean + paper proof |
| **A'.** Same F, x0: for e^-kappa <= eps <= kappa^-12, every setting has a gap larger than eps F(x0) at every step before kappa log(1/eps)/802; Nesterov is at or below eps F(x0) from step sqrt(kappa) log(2/eps) on | `Tuning.first_hitting` (`Tower/Hit.lean`) | Lean + paper proof |
| Number of variables 18m+33, 2^m between kappa and 2 kappa | `Tuning.universal_dim` | Lean; the smaller count 10m+13 only on paper |
| **B.** For every kappa >= 1000 one f and one start: every setting has f(x_t) >= f(x_0)/64 for every t with t+1 <= kappa/(50000 log kappa) | `Tuning.Const.constant_accuracy` | Lean; the paper has an outline. Because the bound is >=, it speaks about hitting times only for eps < 1/64, e.g. 1/128. The function has order kappa^14 variables. |
| **C.** kappa = 1000: one F, one start at distance 1, every setting above 0.1% for all t <= 290, Nesterov at most 0.1% at t = 165 | `Tuning.heavy_ball_290_nesterov_165` | Lean, with certificates |
| **D.** kappa = 1000: momentum 0.8765, step 0.792 brings every function of the class, from every start at rest, to 0.1% for all t >= 528 | `Tuning.Ceil528.ceiling_528` | Lean, with a certificate |
| D with 559 (audit's recipe) | `Tuning.ceiling_559` | Lean |
| Launch obstruction in continuous time (Proposition 4.8) | none | paper proof only |

## The idea of A in ten lines
1. If friction a = 1-b is large against c, the flattest quadratic is slow. If a is below about 400/kappa, everything oscillates for a very long time; a ladder of quadratics keeps one coordinate away from zero at each step.
2. In between, put the start at the centre of a regular K-gon. Two fixed pushes, -R w and R(2w - w^2) with w = e^(2 pi i/K), R = 1/|1-w|^2, send every step size c to the point S w^t of its own circle, S = cR, at once.
3. From then on the corner w^t is the gradient, and S w^t - S w^(t-1) turns by exactly the right angle: 2 - w - 1/w = 1/R.
4. Friction moves the orbit by at most S^2 sin(pi/K)/9 for ever (Lemma "lock"); it stays inside the cone in which the corner w^t is the active one, for 1.4 <= S <= 3.15.
5. A third coordinate, the height, falls by between 280R and 812R in the first step and by more than 812R in all later ones ("gate"). So the pushes are active only once.
6. One K covers a factor 2.25 of step sizes. K = 4, 6, 8, 12, 16, ... covers all: about 2 log2 kappa blocks.
7. The height starts at 200 R^2 kappa. This costs the factor kappa^-6 (with much room).

## Read these limits with the statements
- A and A' hold for kappa >= 1e5, t+1 <= kappa^2 and eps in [e^-kappa, kappa^-12]. The guaranteed heavy-ball count exceeds Nesterov's guarantee from kappa of approximately 650,000.
- "O(log kappa)" counts variables. The polygons have 14*2^m-10 corners in total, the largest 4*2^m.
- C and D together say 291 <= T* <= 528 at kappa = 1000, 0.1%. 500 is open. The measured 298 and 155 are not proofs.
- No statement, proof or Lean file changed between versions 0.1 and 1.0.
