# How the proof works
Notation: `L = 1`, `μ = 1/κ = 1/1000`, momentum `β`, step `γ`, `a = 1-β`. `x_t` is the iterate after `t` gradient steps, `x_{-1} = x_0`. Gaps are measured in thousandths of 1000, so "0.1% of the start" is the value 1.

## 1. Shape of the function
`F(x) = Σ_k λ_k/2 |x_k|² + Σ_j f_j(x_j)`, an orthogonal sum. Heavy ball runs each summand separately with the same `β, γ`. The quadratics start with gaps 560, 326, 3, 17, 1.05; block `j` starts with gap at most `s_j`, and `Σ s_j ≤ 86`. So `F(x_0) < 1000`, and it is enough to show that at every step `t ≤ 290` the quadratics together, or one block, are above 1. (`Combine.lean`; the start is scaled to length 1 at the end.)

## 2. One block for a box of settings
`f(x) = μ/2 |x|² + (1-μ) h(x)`, with `h(x) = max_p (<p,x> - |p|²/2 - A(p))` over the convex hull of 0 and points `p_1..p_n`. Where `p_k` is the maximiser, the gradient is `μ x + (1-μ) p_k`. That happens exactly when `<x - p_k, p_l - p_k> ≤ A_l - A_k` for all `l`.
Fix a sequence of indices (a launch, then a cycle). With these gradients prescribed, `x_t` is an explicit linear function of the data. If the inequalities above hold along it, heavy ball really produces this path, and `h(x_t) ≥ |p_k|²/2`-type bounds keep the value high. The data were found by a semidefinite programme over the Gram matrix for several settings at once, then sharpened by sequential linear programming, then rounded to integers over 2^16.
`Block.lean`: from the inequalities to the function. `Blk.lean` (`blk_sound`): from integers and checked cells to the function.

## 3. From one setting to a cell
In a small rectangle of settings write `β = β_0 + h_1 ε_1`, `γ = γ_0 + h_2 ε_2`, `|ε_i| ≤ 1`. The products `<x_t, p_l>` satisfy a linear recursion, so they are polynomials in `ε_1, ε_2`. The checker carries their Taylor coefficients up to degrees 7 and 3 in integers and drops the rest.
What is dropped enters the exact recursion as a small force. Its effect is bounded by the impulse response of heavy ball: at most `2/(1-β)` per unit for `β < 1` (`Imp.lean`). So each cell gives an inequality in integers that covers every setting inside. All coefficients for all points sit in one large integer, which makes a step of the recursion a handful of operations; this is why Lean's kernel can do 7,000 cells of 291 steps. (`Pack`, `Checker`, `Sem`, `Taylor`, `CellSound`.)
The quadratics are treated the same way with one row each (`Qd.lean`). To avoid overflow they are normalised by a factor per step, and the threshold shrinks accordingly.

## 4. The plane
- `β < 0`: `Neg*.lean`. Two real modes; for small steps either curvature 1, 1.75 or 16 stays away from zero at every step.
- `γ ≤ 0`, `γ ≥ 2+2β`: some coordinate grows. `β ≥ 1.699`: growth of curvature 1 or 16. Tiny steps with `β ≤ 1.0036`: the iterates have not moved yet. `(1-β)` large against `γ`: a slow real mode. (`Outer.lean`)
- The rest, `0 ≤ β ≤ 1.7`, `0 ≤ γ ≤ 5.42`: 233 columns, each a tree of rectangles whose leaves are one of the cases above, a quadratic cell (4,960) or a block cell (2,023). `Cover.lean` proves that an accepted tree covers its column; `Cert/T*.lean` and `Cert/B*.lean` contain the trees, cells and checks.

## 5. Nesterov
`Nes.lean`. Blocks: the usual potential `f(x_t) + μ/2|v_t|²` shrinks by `1-√μ` per step; from rest it starts at most at twice the gap. Quadratics with curvature `ℓ ≥ μ`: complex roots of modulus `ρ`, `ρ² = (1-ℓ)(1-√μ)/(1+√μ)`, hence `|x_t| ≤ ρ^t (1 + t√ℓ)`. Together at step 180: at most `0.45 + 0.0062·86 < 0.984`, below `F(x_0)/1000 ≥ 0.907 + Σ/1000`. Precisely, `0.45 + 0.0062 B ≤ (907.05 + B)/1000` for `B ≤ 86`.

## 6. The ceiling
For `β = 0.88, γ = 0.738` there is a potential `V_t = h(x_t) + q(x_t, x_{t-1}, p_t)`, with `h = f - μ/2|x|²`, `p` its gradient and `q` a quadratic form, such that `V_{t+1} ≤ 0.9874 V_t` for every function of the class, `V_0 ≤ 1.19 gap_0` and `gap_t ≤ V_t`. The form and the multipliers of the six interpolation inequalities were found by a semidefinite programme, rounded to rationals, and verified through explicit sums of squares. `1.19·0.9874^560 < 0.001`.

## 7. Every κ
On `μ/2|x|²` with `x = 2γμ/(1-β)`: if `2x ≤ 1-β`, there is a real mode decaying no faster than `1-x`; otherwise the step is so small that the iterate moves at most ballistically, `1 - γμ n²/2`. Both keep the gap above 0.1% while `n γ μ ≤ (2/3)(1-β)`.
