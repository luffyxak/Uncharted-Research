# Statements and proofs

Notation. `F(μ,L)`: functions on a Euclidean space that are `μ`-strongly convex with `L`-Lipschitz gradient. Everything is scaled to `L = 1`; `κ = 1/μ`.
Heavy ball with step `γ` and momentum `β`: `x_{t+1} = x_t + β(x_t - x_{t-1}) - γ ∇f(x_t)`.

## Theorem A. One function defeats every tuning of heavy ball
Let `0 < μ ≤ 1/1000`. There are a finite-dimensional space, one `f` in `F(μ,1)` with minimiser 0, and one open ball `U` of starting pairs `(x_0, x_1)`,
such that for **every** `(β,γ)` in `R²`, every start in `U`, every `C` and every `q < 1 - 18/κ`, the bound `|x_t| ≤ C q^t` fails for some `t`.

So the best setting for this very `f`, found with full knowledge of `f`, is still no faster than `1 - 18/κ`. Gradient descent with step 1 has rate `1 - 1/κ` on every `f`; Nesterov's method has `1 - 1/√κ`.
Known before (Goujaud, Taylor, Dieuleveut, arXiv 2307.11291): for every `(β,γ)` there is a function, chosen after `(β,γ)`. The order of the quantifiers is what changes.

**Proof.**
*1. Orthogonal sums.* For `f(x) = Σ f_i(x^i)` on a product space, heavy ball runs every `f_i` separately with the same `(β,γ)`, and `f` is in `F(μ,1)` if all `f_i` are. So it is enough to find finitely many
`f_i` with starts such that every `(β,γ)` is defeated by at least one of them.

*2. Settings outside `R = {35.67μ ≤ 1-β, 8.9(1-β) ≤ γ ≤ 2(1+β)}`.* Take `f_1 = μ|x|²/2`, `f_2 = |x|²/2` on the plane, start near `(0, 1)`, so that `3|u_0| ≤ |u_1|`. On `λ|x|²/2` the iterates satisfy
`u_{t+2} = (1+β-γλ) u_{t+1} - β u_t`. Let `p(z) = z² - (1+β-γλ) z + β`.
- `γ > 2(1+β)`, `λ = 1`: `p(-1) < 0`, so there is a real root `≤ -1`.
- `γ ≤ 2(1+β)`, `1-β < 35.67μ`, `λ = 1`: the product of the roots is `β > 1-35.67μ > (1-18μ)²`. `V_t = u_{t+1}² - (1+β-γ)u_{t+1}u_t + βu_t²` satisfies `V_t = β^t V_0`, which excludes `|u_t| ≤ C q^t`.
- `γ < 8.9(1-β)`, `1-β ≥ 35.67μ`, `λ = μ`: `p(1-18μ) = μ(-18(1-β) + 324μ + γ(1-18μ)) ≤ 0`, so there is a real root `≥ 1-18μ`.

In each case the start has a component along the slow root, or is itself a pure solution with ratio at least 3 and diverges.

*3. The polygon function.* For `K ≥ 4` let `P_K` be the regular polygon with vertices `ω^j`, `ω = e^{2πi/K}`, and `Π` the projection on it. `F_K(x) = |x|²/2 - dist(x,P_K)²/2` is convex and 1-smooth with gradient `Π`,
so `f_K = μ|x|²/2 + (1-μ)F_K` is in `F(μ,1)`, with gradient `μx + (1-μ)Π(x)` and minimiser 0. **It does not depend on `(β,γ)`.**
If `Π(zω^t) = ω^t` for all `t`, then `x_t = zω^t` is a heavy-ball orbit exactly when `z = γ(1-μ)/D`, `D = 1+β-γμ - ω - βω̄`. The condition `Π(zω^t) = ω^t`, with room to spare, says that `z-1` lies strictly inside the
normal cone at the vertex 1: `|Im z| cos(π/K) < (Re z - 1) sin(π/K)`. With `s = 1-cos(2π/K)` and `d = 1-β` this is
`((2-d)s - γμ)² + d² s(2-s) < γ(1-μ)(2(s-d) - γμ)`.   (*)

*4. A polygon for every setting in `R`.* Put `G = γ(1-μ) < 4`. The numbers `s_K = 2sin²(π/K)` start at `s_4 = 1`, tend to 0, and `s_{K+1} ≥ (16/25) s_K` for `K ≥ 4` (concavity of the sine). So some `K` has `0.2048 G ≤ s < 0.32 G` (for `K = 4` because `s = 1 > G/4`). As `d ≤ γ/8.9` and `γμ ≤ γ/1000`, we have `d < 2s` and `2d + γμ ≤ 0.22597 G`.
The left side of (*) is at most `4s² - 4ds² + 2d²s ≤ 4s²`, the right side is at least `G(2s - 0.22597G)`, and `4s² < 2Gs - 0.22597G²` holds on the whole window.

*5. Stability.* While the iterates stay close to `zω^t`, `Π` returns the vertex and the error `e_t = x_t - zω^t` obeys `e_{t+1} = e_t + β(e_t-e_{t-1}) - λe_t` with `λ = γμ`. The energy
`(1-λ)|e_t-e_{t-1}|² + λ|e_t|²` does not grow when `β² ≤ 1-λ`, which holds on `R`. As `λ ≥ 317μ²` there, small initial errors stay small for ever.
`z` is continuous in `(β,γ)`. So for each `(β_0,γ_0)` in `R` one polygon and one ball of starts keep `|x_t| ≥ 1` for all settings in a neighbourhood of `(β_0,γ_0)`.

*6. Compactness.* `R` is compact, so finitely many neighbourhoods cover it. Sum the corresponding polygon functions and the two quadratics. ∎

**Remarks.** (a) The failure is robust: a ball of starts, not a special start. (b) The start is a pair `(x_0,x_1)`, as in the 2023 paper. For the start at rest see Theorem A'.
(c) A schedule that first runs gradient descent and then switches to heavy ball escapes this `f`, because heavy ball does accelerate close to the minimiser. The theorem is about constant settings.
(d) The dimension is finite but not controlled well by this proof. (e) The constant 18 is not sharp. This construction cannot go below about 16, because polygons need `γ > 8(1-β)`, and the outside argument then loses a factor 2. For one function per setting the sharp constant is 8 (LITERATURE.md); it needs decaying spirals instead of cycles.

## Theorem A'. The same from a start at rest
Heavy ball is usually started with `x_0 = x_1`. Let `0 < μ ≤ 1/1000`. There are a finite-dimensional space, one `f` in `F(μ,1)` with minimiser `x*`, a point `a` and `δ > 0` such that for **every** `(β,γ)` in `R²`, all starts with
`|x_0-a| < δ`, `|x_1-a| < δ` (so in particular every start at rest near `a`), every `C` and every `q < 1 - 18/κ`, the bound `|x_t-x*| ≤ C q^t` fails for some `t`.

**Proof.** Steps 1, 2 and 6 as before, with new pieces.
*Quadratic pieces.* Start both near `(1,1)`, so `|u_1| ≥ (1-18μ)|u_0| > 0`. In step 2 the start either has a component along the slow root, or is a pure solution `u_t = ρ^t u_0` with `|ρ| = |u_1|/|u_0| ≥ 1-18μ`. Both are slow.
*Polygon pieces.* Fix `(β_0,γ_0)` in `R`, the polygon `K`, `z`, and a small tube radius `m`. The idea is to push the iterate onto the orbit with prescribed gradients, and to hide the pushing steps from the rest of the function in one extra coordinate `η`.
- *Plane.* From `x_0 = x_1 = 0` run heavy ball with the gradient `μx + (1-μ)ω^t` at step `t`, wherever `x` is. The error against `zω^t` obeys the homogeneous recursion with curvature `μ`. Its energy (step 5) shrinks by the factor `1-μ²` per step for all settings in `R`,
  so there is one `N` after which the error is below `m`, for all settings near `(β_0,γ_0)`.
- *Extra coordinate.* On `kη²/2` from rest at `Λ` the iterates are `Λ r_t`, with `r_t → 0`. `r_{t+1}` is a polynomial in `k` of degree `t`, so all but countably many `k` in `(μ,2μ)` give `r_s ≠ r_t` for `s ≠ t` and `r_s ≠ 0` (`s,t ≥ 1`).
  So the first `N` positions are at distance at least `ρΛ` from each other, from all later positions, and from 0, for some `ρ > 0`.
- *The function.* Let `c = (k-μ)/(1-μ)`, `Y_s = (x_s, Λr_s)`, `G_s = (ω^s, cΛr_s)` for `1 ≤ s ≤ N`. On the convex set `P_K × R` put
  `A(w) = max( (1-c)/(2c) |w_2|² , max_s [ ⟨Y_s - G_s, w - G_s⟩ + |w - G_s| + c(1-c)Λ²r_s²/2 ] )`,
  and let `Π(y)` be the minimiser of `|y-w|²/2 + A(w)`. Then `μ|y|²/2 + (1-μ) max_w(⟨y,w⟩ - |w|²/2 - A(w))` is in `F(μ,1)` with gradient `μy + (1-μ)Π(y)`.
  If `η` is at distance `r ≥ g_0` from `Λr_s`, the `s`-th term at the point `(ω, cη)` is below the first one, because it loses `c(1-c)r²/2` and gains at most `B + 2 + r`, with `B` independent of `Λ`. So for `Λ ≥ 2g_0/ρ`:
  (I) `Π(y) = G_s` whenever `|y - Y_s| ≤ 1` (the term `|w-G_s|` gives this room), and
  (II) `Π(x,η) = (ω^t, cη)` whenever `x` is in the tube at `zω^t` and `η` keeps distance `g_0` from all `Λr_s`.
- *Nearby settings and starts.* Up to a fixed time the iterates move continuously with setting and start. Afterwards the plane part stays in the tube and `η` stays small, both by the energy. So (I) applies up to time `N`, (II) after it,
  the iterates follow a rotating orbit for ever, and they converge to nothing. ∎

*Caveat.* The `Λ` in this proof is huge (in the tests of a similar version up to `10^32`, `verify/rest_start.py`), so the orbit is tiny compared with the starting distance and the failure shows only after many steps. In Theorem A the start and the orbit have comparable size.

## Theorem B. Knowing the function is worth nothing against a random schedule
Fix a horizon `T`. For a schedule `h` in `R^T` and an instance `I = (f, x_0, x*)`, `f` convex and 1-smooth on some `R^n`, `|x_0-x*| ≤ 1`, let `e_h(I) = f(x_T) - f(x*)` after `x_{t+1} = x_t - h_t ∇f(x_t)`. Then

`min over laws ν of h: sup_I E_{h~ν} e_h(I)   =   sup_I inf_h e_h(I)`.

Left: a random schedule drawn before anything is seen. Right: the best schedule chosen with full knowledge of `f`, `x_0` and `x*`. Every randomised adaptive rule lies between the two, so it has the same optimal value. A deterministic adaptive rule cannot be better.

**Proof.** `≥` is clear. For `≤` let `V` be the right side.
*Orthogonal sums are mixtures.* For instances `I_j` and weights `λ_j ≥ 0`, `Σλ_j = 1`, the function `f(x) = Σ λ_j f_j(x^j/√λ_j)`, started at `(√λ_j x_0^j)`, is an instance, and gradient descent runs each `f_j` with the same `h`. So `e_h(I) = Σ λ_j e_h(I_j)`.
*Bounded schedules.* Let `H ⊂ R^T` be compact and `V_H = sup_I min_{h∈H} e_h(I)`. `e_h(I)` is continuous in `h` and uniformly bounded on `H`. For finitely many instances the minimax theorem gives
`min_ν max_j ∫e_h(I_j)dν = max_λ min_h Σλ_j e_h(I_j) ≤ V_H`. So the weak-* closed sets `{ν : ∫e_h(I)dν ≤ V_H}` have the finite intersection property in the compact space of laws on `H`, and one `ν` works for all `I`.
*All schedules.* Let `I_0` be the sum, with equal weights, of `|x|²λ/2` for `T+1` values of `λ` in `[1/2,1]`. For each `h` one of these `λ` stays away from all `1/h_t`, so `e_h(I_0) → ∞` as `|h| → ∞`. Mixing `I` with weight `ε` on `I_0` confines good `h` to a compact `H_ε`, so
`V ≥ sup_I min_{H_ε} ((1-ε)e_h(I) + ε e_h(I_0)) ≥ (1-ε)V_{H_ε}` (outside `H_ε` the second term alone exceeds what `h = 0` gives, and `H_ε` does not depend on `I`).
Let `ε → 0`; a limit of the optimal laws exists because `I_0` keeps them tight, and `∫e_h(I)dν` can only drop in the limit since `e_h(I) ≥ 0` is continuous. ∎

The same proof works for any method whose coefficients are fixed numbers (momentum schedules, proximal steps, `μ`-strongly convex functions, squared distance or squared gradient norm as the error, nonconvex smooth functions with `f(x_0)-f*` as the budget).

**Consequences.** (i) A lower bound for all adaptive and random step rules is the same thing as one function that is hard for all schedules. (ii) With Theorem 2 of Divilkovskiy (arXiv 2612.38130) for every `f` there is a schedule with `f(x_T)-f* ≤ (2/9)T^{-51/40}`.
(iii) One function on a Hilbert space is hard at all horizons `T = 2^j` at once, up to a factor of order `log²T` (weights of order `1/j²`). (iv) It fails in fixed dimension: in dimension 1 a schedule that knows `f` is exact after one step.

**Numbers for `T = 2`** (floating-point semidefinite programs, not certified): best fixed schedule 0.065946; optimum in Theorem B between 0.063846 and 0.064069; lower bound for all first-order methods 0.061894.

## What is checked how
- Theorem A: Lean 4, `Tuning.one_function_defeats_every_tuning` in `lean/HeavyBall.lean`.
- Theorem A': Lean 4, `Tuning.one_function_defeats_every_tuning_from_rest` in `lean/RestStart.lean`. Logs and details: `VERIFICATION.md`.
- Theorem B: on paper only.
- Numbers for `T = 2`: computed.
