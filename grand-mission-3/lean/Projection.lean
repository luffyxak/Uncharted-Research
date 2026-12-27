import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The function class, and the function `|x|²/2 - dist(x,C)²/2` whose gradient is the projection on `C`. -/

namespace Tuning
open InnerProductSpace

/-- `f` has gradient `g`, is `μ`-strongly convex and `L`-smooth
(for differentiable convex `f` the upper bound is equivalent to an `L`-Lipschitz gradient). -/
structure IsClass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ L : ℝ) (f : E → ℝ) (g : E → E) : Prop where
  lower : ∀ x y, μ / 2 * ‖y - x‖ ^ 2 ≤ f y - f x - ⟪g x, y - x⟫_ℝ
  upper : ∀ x y, f y - f x - ⟪g x, y - x⟫_ℝ ≤ L / 2 * ‖y - x‖ ^ 2

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The field `g` in `IsClass` really is the gradient. -/
lemma IsClass.hasGradientAt [CompleteSpace E] {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsClass μ L f g) (hμ : 0 ≤ μ) (hL : 0 ≤ L) (x : E) : HasGradientAt f (g x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hball : Metric.ball (0 : E) (c / (L + 1)) ∈ nhds (0 : E) :=
    Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [hball] with v hv
  have hv' : ‖v‖ < c / (L + 1) := by simpa using hv
  have h1 := h.lower x (x + v)
  have h2 := h.upper x (x + v)
  simp only [add_sub_cancel_left] at h1 h2
  have h3 : (toDual ℝ E) (g x) v = ⟪g x, v⟫_ℝ := by simp
  rw [h3, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [sq_nonneg ‖v‖])]
  have h4 : ‖v‖ * (L + 1) < c := by rwa [lt_div_iff₀ (by positivity)] at hv'
  nlinarith [norm_nonneg v, sq_nonneg ‖v‖]

/-- In the class the gradient is `L`-Lipschitz, so `IsClass μ L` is the usual class of smooth strongly convex functions. -/
lemma IsClass.lipschitz {μ L : ℝ} {f : E → ℝ} {g : E → E} (h : IsClass μ L f g) (hμ : 0 ≤ μ) (hL : 0 < L) (x y : E) :
    ‖g x - g y‖ ≤ L * ‖x - y‖ := by
  have key : ∀ x y, ‖g y - g x‖ ^ 2 ≤ 2 * L * (f y - f x - ⟪g x, y - x⟫_ℝ) := by
    intro x y
    set v := g y - g x with hv
    have h1 := h.lower x (y - (1 / L) • v)
    have h2 := h.upper y (y - (1 / L) • v)
    have h3 : 0 ≤ μ / 2 * ‖y - (1 / L) • v - x‖ ^ 2 := by positivity
    have e1 : y - (1 / L) • v - y = -((1 / L) • v) := by abel
    have e2 : y - (1 / L) • v - x = (y - x) - (1 / L) • v := by abel
    rw [e1, inner_neg_right, inner_smul_right, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
    rw [e2, inner_sub_right, inner_smul_right] at h1
    have h4 : ⟪g y, v⟫_ℝ - ⟪g x, v⟫_ℝ = ‖v‖ ^ 2 := by
      rw [← inner_sub_left, ← hv, real_inner_self_eq_norm_sq]
    have h5 : L / 2 * ((1 / L) ^ 2 * ‖v‖ ^ 2) = 1 / L * ‖v‖ ^ 2 / 2 := by field_simp; ring
    rw [h5] at h2
    have h6 : 1 / L * ‖v‖ ^ 2 / 2 ≤ f y - f x - ⟪g x, y - x⟫_ℝ := by
      rw [← h4] at h2 ⊢
      rw [e2] at h3
      linarith
    have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ 2 * L)
    have h8 : 2 * L * (1 / L * ‖v‖ ^ 2 / 2) = ‖v‖ ^ 2 := by field_simp; ring
    linarith
  have h1 := key x y
  have h2 := key y x
  rw [norm_sub_rev] at h1
  have h3 : ⟪g x, y - x⟫_ℝ + ⟪g y, x - y⟫_ℝ = -⟪g x - g y, x - y⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  have h4 := real_inner_le_norm (g x - g y) (x - y)
  have h5 : ‖g x - g y‖ ^ 2 ≤ L * (‖g x - g y‖ * ‖x - y‖) := by nlinarith
  rcases le_or_lt (‖g x - g y‖) (L * ‖x - y‖) with hh | hh
  · exact hh
  exfalso
  have h6 : 0 < ‖g x - g y‖ := lt_of_le_of_lt (by positivity) hh
  nlinarith

variable {C : Set E}

lemma exists_proj (hne : C.Nonempty) (hc : IsComplete C) (hconv : Convex ℝ C) (x : E) :
    ∃ p ∈ C, ∀ w ∈ C, ⟪x - p, w - p⟫_ℝ ≤ 0 := by
  obtain ⟨p, hp, h⟩ := exists_norm_eq_iInf_of_complete_convex hne hc hconv x
  exact ⟨p, hp, (norm_eq_iInf_iff_real_inner_le_zero hconv hp).1 h⟩

lemma proj_unique {x p p' : E} (hp : p ∈ C) (h : ∀ w ∈ C, ⟪x - p, w - p⟫_ℝ ≤ 0)
    (hp' : p' ∈ C) (h' : ∀ w ∈ C, ⟪x - p', w - p'⟫_ℝ ≤ 0) : p = p' := by
  have h1 := h p' hp'
  have h2 := h' p hp
  have h3 : ⟪x - p, p' - p⟫_ℝ + ⟪x - p', p - p'⟫_ℝ = ‖p - p'‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
  have h4 : ‖p - p'‖ ^ 2 ≤ 0 := by linarith
  have h5 : ‖p - p'‖ = 0 := by nlinarith [norm_nonneg (p - p')]
  exact sub_eq_zero.1 (norm_eq_zero.1 h5)

/-- `μ|x|²/2 + (1-μ)(⟪x,Px⟫ - |Px|²/2)` with gradient `μ x + (1-μ) P x`. -/
lemma isClass_proj {P : E → E} (hP : ∀ x, P x ∈ C) (hPv : ∀ x, ∀ w ∈ C, ⟪x - P x, w - P x⟫_ℝ ≤ 0)
    {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    IsClass μ 1 (fun x => μ / 2 * ‖x‖ ^ 2 + (1 - μ) * (⟪x, P x⟫_ℝ - ‖P x‖ ^ 2 / 2))
      (fun x => μ • x + (1 - μ) • P x) := by
  have key : ∀ x y, 0 ≤ (⟪y, P y⟫_ℝ - ‖P y‖ ^ 2 / 2) - (⟪x, P x⟫_ℝ - ‖P x‖ ^ 2 / 2) - ⟪P x, y - x⟫_ℝ ∧
      (⟪y, P y⟫_ℝ - ‖P y‖ ^ 2 / 2) - (⟪x, P x⟫_ℝ - ‖P x‖ ^ 2 / 2) - ⟪P x, y - x⟫_ℝ
        ≤ ‖y - x‖ ^ 2 / 2 := by
    intro x y
    have a1 := hPv y (P x) (hP x)
    have a2 := hPv x (P y) (hP y)
    have a3 := real_inner_self_nonneg (x := P x - P y)
    have a4 := real_inner_self_nonneg (x := (y - P y) - (x - P x))
    simp only [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right] at a1 a2 a3 a4 ⊢
    have c1 := real_inner_comm x y
    have c2 := real_inner_comm x (P x)
    have c3 := real_inner_comm x (P y)
    have c4 := real_inner_comm y (P x)
    have c5 := real_inner_comm y (P y)
    have c6 := real_inner_comm (P x) (P y)
    constructor <;> linarith
  have quad : ∀ x y : E, ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫_ℝ = ‖y - x‖ ^ 2 := by
    intro x y
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
    have c1 := real_inner_comm x y
    linarith
  constructor
  · intro x y
    have h2 := (key x y).1
    have h3 := quad x y
    simp only [inner_add_left, inner_smul_left, conj_trivial]
    nlinarith
  · intro x y
    have h2 := (key x y).2
    have h3 := quad x y
    simp only [inner_add_left, inner_smul_left, conj_trivial]
    nlinarith

/-- `λ|x|²/2`. -/
lemma isClass_quad {μ l : ℝ} (h0 : μ ≤ l) (h1 : l ≤ 1) :
    IsClass μ 1 (fun x : E => l / 2 * ‖x‖ ^ 2) (fun x => l • x) := by
  have quad : ∀ x y : E, ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫_ℝ = ‖y - x‖ ^ 2 := by
    intro x y
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
    have c1 := real_inner_comm x y
    linarith
  constructor
  · intro x y
    have h3 := quad x y
    have h4 := sq_nonneg ‖y - x‖
    simp only [inner_smul_left, conj_trivial]
    nlinarith
  · intro x y
    have h3 := quad x y
    have h4 := sq_nonneg ‖y - x‖
    simp only [inner_smul_left, conj_trivial]
    nlinarith

end
end Tuning
