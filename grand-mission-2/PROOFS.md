# Statements and proofs

`L = 1`, `κ = 1/μ`, heavy ball: `x_{t+2} = x_{t+1} + β(x_{t+1} - x_t) - γ∇f(x_{t+1})`, "at rest" means `x_1 = x_0`.
"In the class" means: finite-dimensional Euclidean space, `f` differentiable, `μ`-strongly convex, gradient 1-Lipschitz, minimiser `0`.
In Theorems 1 to 4 the order is always: **first `f` and the start `a`, `|a| = 1`, then every real `β`, `γ`.** Nothing is assumed about `β`, `γ` (negative, huge and unstable values included).

## Statements
**Theorem 1 (constant error up to `κ / log κ`).** For `κ ≥ 1000` there are `f` in the class and `a` such that for all `β, γ` and all `t ≤ κ / (50000 log κ)`: `|x_t| ≥ 1/8`, from rest at `a`.
*Lean:* `Tuning.finite_time_obstruction`. The bound passes `√κ` only when `κ ≥ 2.1·10^12`.

**Theorem 2 (every iteration count).** For `κ ≥ 1000` there are `f`, `a` such that for all `β, γ` and **all** `t`: `max(|x_t|, |x_{t+1}|) ≥ κ^{-22} (1 - 10/κ)^t`.
*Lean:* `Tuning.all_time_obstruction`. Two consecutive iterates are needed: already on a quadratic one iterate can hit the minimiser exactly and leave again.

**Theorem 3 (the explicit time).** With the `f`, `a` of Theorem 2, for all `β, γ` and all `t ≥ 130 √κ log κ`: `max(|x_t|, |x_{t+1}|) > κ (1 - 1/(2√κ))^t`.
*Lean:* `Tuning.no_acceleration`. The right side is at least the classical guarantee for the distance in Nesterov's constant-momentum method on the same `f` from the same `a`:
`f(y_t) - f* ≤ (1-1/√κ)^t (f(a)-f*+μ|a|²/2) ≤ (1-1/√κ)^t (1+μ)/2`, so `|y_t| ≤ √(κ+1) (1-1/√κ)^{t/2} ≤ κ (1-1/(2√κ))^t`. (This last remark is textbook and is not part of the Lean statement.)
So from an explicit iteration on, no fixed heavy-ball setting keeps up with the guarantee of the accelerated method. For `κ = 1000` that iteration is 28,398.

**Theorem 4 (constant 8).** For `κ ≥ 1000` there are `f`, `a` and a ball around `a` such that for all starts `x_0, x_1` in the ball (rest at `a` included), all `β, γ`, all `C` and all `0 < q < 1 - 8/κ` some `t` has `|x_t| > C q^t`.
*Lean:* `Tuning.sharp_constant`. For large `κ` the claim fails with any fixed number below 8: Hernanz (arXiv 2611.12310) gives one setting with rate `1 - c(κ)/κ`, `c(κ) → 8`, on the whole class.
So 8 is asymptotically the exact constant for one fixed function as well. The upper half of this sentence is his theorem, not ours and not in our Lean files.

**Theorem 5 (dimension one, constant 17).** For `κ ≥ 1000` there is one differentiable `f: ℝ → ℝ`, all slopes of `f'` between `μ` and `1`, such that for all `β, γ` the set of starting pairs `(x_0, x_1)` for which the iterates are not `O(q^t)` for any `q < 1 - 17/κ` has positive area.
*Lean:* `Tuning.one_dimension`. The good starts depend on the setting.

**Theorem 6 (that dependence is unavoidable).** In dimension one, for every `f` in the class and every starting pair there is a step `γ ∈ [1, κ]` such that with `β = 0` the iterates are exactly `0` from `x_2` on. *Lean:* `Tuning.one_dimension_no_common_start`.
So one variable is enough to defeat every setting, but two or more are needed to do it from one common start. How many are enough for a common start is open. Theorem 2 uses at most `4(3 + (⌈5κ^14⌉+1)²)` dimensions, Theorem 1 the same with `κ^7`; Theorem 4 uses finitely many, not computed.

Theorems 1 to 4 can be given one common `f`: put the functions side by side in orthogonal blocks and scale the starts to norm `1/√3`. Each bound then loses the factor `√3`. (Remark, not in Lean.)

## Tools
**T1, orthogonal sums.** If `f(x) = Σ w_i² f_i(x_i/w_i)`, heavy ball runs separately in each block with the same `β, γ`, and `|x_t| ≥ w_i |x^i_t|`. The class is preserved. A start with `N` blocks has weights of size `1/√N`.

**T2, three quadratics.** `|x|²·μ/2`, `|x|²·8μ`, `|x|²/2`. With `q_t` the iterates from `1, 1` on curvature `λ`, `g = γλ`:
real roots give monotone behaviour, `γ > 2(1+β)` makes the curvature-1 block grow, and for the remaining large momentum we use the identity
`q_{t+1}² - (1+β-g) q_t q_{t+1} + β q_t² = g β^t` (`q_form`): the form is multiplied by `β` in each step, so for `β ≥ (1-9μ)²` two consecutive `q` cannot both be small.
What is left is the *resonant region* `0 ≤ β ≤ (1-9μ)²`, `p(1-9μ) ≥ 0`, `γ ≤ 2(1+β)`, `p` the characteristic polynomial for curvature `μ` (`all_cases`).

**T3, spirals.** Let `ω = e^{2πi/K}`. If heavy ball is given gradient values `μx + (1-μ)G` with `G_t = ρ^t ω^t`, then `x_t = z ρ^t ω^t` with `z = γ(1-μ) / (1+β-γμ - ρω - β/(ρω))`.
These data come from a function in the class as soon as `z - 1` lies strictly inside the normal cone of the regular `K`-gon at the vertex `1`: `(Re z - 1) sin(π/K) > |Im z| cos(π/K)`.
The function is `μ|x|²/2 + (1-μ)·(sup of affine functions, smoothed)`, `InterpInf.lean`; strict inequality leaves a tube around the orbit in which the gradient does not change.
- `ρ = 1 - 8μ`, decaying: for every resonant setting some `K` works (`exists_orbit8`; the choice of `K` is a table for `γ > 0.44` and a small-angle estimate below).
- `ρ = 1 + γ/32`, growing: works when `1-β ≤ γ/64` (`exists_spiral`).
The rotating polygon orbit is due to Goujaud, Taylor and Dieuleveut; slowly decaying spirals appear in Hernanz's paper. We use them for all settings at once.

**T4, from rest.** A start at rest is not on the spiral. We choose the start `z ρω` and give the first step one different gradient `h` so that the second point is right. To make this one function, a second coordinate with curvature about `2μ` is added, started at height `Λ`:
it falls in the first step and never returns to its first value (`q_never_back`), so the first gradient and all later ones sit at different heights and the interpolation inequalities hold.

## Proof of Theorem 1
If `γ t ≤ 450 log κ` or the setting is not resonant with small friction, one of the three quadratics still has `|q_t| ≥ 1/4` (`setting_cases`). Otherwise use the growing spiral. A grid of width `κ^{-7}` has about `25κ^14` cells, so each block has weight about `κ^{-7}/12`, and
the block starts at relative size `κ^{-4}`. But it grows like `(1+γ/32)^t ≥ e^{γt/37} ≥ κ^{12}`, which pays for both. ∎

## Proof of Theorem 2
Outside the resonant region: T2. Inside: grid of width `κ^{-14}`, one decaying spiral per cell (T3, T4). All constants are explicit (`decay_piece`): on settings within `κ^{-14}` the block keeps `|x_t| ≥ κ^{-7}(1-8/κ)^t` for all `t`, because the error between the true orbit and the
prescribed one obeys the same linear recursion, whose roots are at most `1-9μ`, and therefore stays inside the shrinking tube. Weight `κ^{-14}/12`, together `κ^{-22}`. ∎

## Proof of Theorem 3
With `s = μ^{1/2} ≤ 0.03163`: `log(1-s/2) ≤ -s/2` and `log(1-10μ) ≥ -10.102 μ ≥ -0.3196 s`. So the quotient of the two sides is at least `exp(0.1804 s t - 23 log κ) > 1` once `s t ≥ 130 log κ`. ∎

## Proof of Theorem 4
The region that the quadratics leave open is compact. Each of its settings has a decaying spiral with ratio strictly larger than `1-8μ` (strictness of the cone condition). Because the tube is open, the same function and start work for nearby settings and nearby starts. Finitely many suffice; add the quadratics; rescale to `|a| = 1`. ∎

## Proof of Theorem 5
Let `ρ = 1-17μ` and let `R` be the compact set of settings for which both roots of the `μ`-polynomial are at most `ρ` in modulus.
1. *Cycles.* For a setting in `R`, `x_t = cos(2π(t+1/4)/K) - m` is an exact orbit for the gradients that the recursion prescribes. Its points are visited in pairs half a step apart, so the difference quotients of the gradient between neighbouring points take only two values,
   `((1+β)(1-cos θ) ± (1-β) sin θ cot(θ/4))/γ`, `θ = 2π/K`. For a suitable `K` both lie strictly between `μ` and `1` (`regC_K`), so an increasing function with slopes strictly inside `(μ,1)` runs through the data, and `m` can be chosen so that it vanishes at `0`.
2. *One function.* A cycle survives small changes of setting and start (`cyc_stable`), so finitely many cycles cover `R`. Shrink the `i`-th by a factor `s^i`, `s` small, so that all of them fit on one line around `0`, with a linear core left at `0` (`exists_multi`).
3. *Settings outside `R`.* If `|β| > ρ²`: one step multiplies areas by `|β|`, so the set of pairs with `|x_t| ≤ Cρ^t` for all `t` has area at most `const·(ρ²/|β|)^t → 0`. Almost every start is slow (`slow_pos_of_large`).
   Otherwise the `μ`-polynomial has a real root `|r| ≥ ρ`, the other root `s` satisfies `|s| < 1`, and `x_{t+1} - s x_t` shrinks at most by `|r|` per step on a small square of starts: near the core if `|r| < 1`, and with a fixed or alternating sign if `r ≥ 1` or `r ≤ -1` (`real_case`). ∎

## Proof of Theorem 6
`β = 0`, `γ = x_1/f'(x_1)`. ∎
