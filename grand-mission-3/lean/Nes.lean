import Sum
import Quad

/-! Nesterov's method with the usual constant momentum, one gradient per step, on the class with `L = 1`. -/

namespace Tuning
open InnerProductSpace

/-- `nes g β x₀ t` is the iterate after `t` gradient calls (step `1/L = 1`). -/
def nes {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) (β : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | 1 => x₀ - g x₀
  | t + 2 => nes g β x₀ (t + 1) + β • (nes g β x₀ (t + 1) - nes g β x₀ t) - g (nes g β x₀ (t + 1) + β • (nes g β x₀ (t + 1) - nes g β x₀ t))

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- one step of the potential argument -/
lemma nes_step {μ α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hμ : α ^ 2 = μ) {f : E → ℝ} {g : E → E} (h : IsClass μ 1 f g) (f0 : f 0 = 0)
    {x v y : E} (hy : (1 + α) • y = x + α • v) :
    f (y - g y) + μ / 2 * ‖(1 - α) • v + α • y - α⁻¹ • g y‖ ^ 2 ≤ (1 - α) * (f x + μ / 2 * ‖v‖ ^ 2) := by
  have u := h.upper y (y - g y)
  have l1 := h.lower y x
  have l2 := h.lower y 0
  rw [show y - g y - y = -g y by abel, inner_neg_right, norm_neg, real_inner_self_eq_norm_sq] at u
  rw [f0, zero_sub, zero_sub, inner_neg_right, norm_neg] at l2
  have cv : ‖(1 - α) • v + α • y‖ ^ 2 ≤ (1 - α) * ‖v‖ ^ 2 + α * ‖y‖ ^ 2 := by
    have e : (1 - α) * ‖v‖ ^ 2 + α * ‖y‖ ^ 2 - ‖(1 - α) • v + α • y‖ ^ 2 = α * (1 - α) * ‖v - y‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
      have c1 := real_inner_comm y v
      rw [c1]; ring
    have : 0 ≤ α * (1 - α) * ‖v - y‖ ^ 2 := mul_nonneg (mul_nonneg hα.le (by linarith)) (sq_nonneg _)
    linarith
  have ex : μ / 2 * ‖(1 - α) • v + α • y - α⁻¹ • g y‖ ^ 2 = μ / 2 * ‖(1 - α) • v + α • y‖ ^ 2 - α * ⟪g y, (1 - α) • v + α • y⟫_ℝ + 1 / 2 * ‖g y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm, ← hμ, Real.norm_of_nonneg (by positivity)]
    field_simp; ring
  have key : (1 - α) * ⟪g y, x - y⟫_ℝ - α * ⟪g y, y⟫_ℝ + α * ⟪g y, (1 - α) • v + α • y⟫_ℝ = 0 := by
    have e : x = (1 + α) • y - α • v := by rw [hy]; abel
    rw [e]
    simp only [inner_add_right, inner_sub_right, inner_smul_right]; ring
  have n1 : 0 ≤ (1 - α) * (μ / 2 * ‖x - y‖ ^ 2) := mul_nonneg (by linarith) (by rw [← hμ]; positivity)
  have m1 := mul_le_mul_of_nonneg_left l1 (by linarith : 0 ≤ 1 - α)
  have m2 := mul_le_mul_of_nonneg_left l2 hα.le
  have m3 := mul_le_mul_of_nonneg_left cv (by rw [← hμ]; positivity : 0 ≤ μ / 2)
  rw [ex]
  nlinarith

/-- Nesterov's guarantee, from rest: `f(x_t) ≤ (1-√μ)^t (f(x₀) + μ/2 ‖x₀‖²)` -/
theorem nes_rate {μ α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hμ : α ^ 2 = μ) {f : E → ℝ} {g : E → E} (h : IsClass μ 1 f g) (f0 : f 0 = 0) (x₀ : E) (t : ℕ) :
    f (nes g ((1 - α) / (1 + α)) x₀ t) ≤ (1 - α) ^ t * (f x₀ + μ / 2 * ‖x₀‖ ^ 2) := by
  set β := (1 - α) / (1 + α) with hβ
  have a1 : (1 + α) ≠ 0 := by linarith
  have hE : ∀ t, f (nes g β x₀ (t + 1)) + μ / 2 * ‖nes g β x₀ t + α⁻¹ • (nes g β x₀ (t + 1) - nes g β x₀ t)‖ ^ 2 ≤ (1 - α) ^ (t + 1) * (f x₀ + μ / 2 * ‖x₀‖ ^ 2) := by
    intro t
    induction t with
    | zero =>
      have := nes_step hα hα1 hμ h f0 (x := x₀) (v := x₀) (y := x₀) (by module)
      have e : (1 - α) • x₀ + α • x₀ - α⁻¹ • g x₀ = x₀ + α⁻¹ • (x₀ - g x₀ - x₀) := by module
      rw [e] at this
      simpa [nes] using this
    | succ t ih =>
      set x := nes g β x₀ (t + 1) with hx
      set z := nes g β x₀ t with hz
      have hy : (1 + α) • (x + β • (x - z)) = x + α • (z + α⁻¹ • (x - z)) := by
        rw [smul_add α z, smul_inv_smul₀ hα.ne', smul_add, smul_smul, hβ, mul_div_cancel₀ _ a1]; module
      have := nes_step hα hα1 hμ h f0 hy
      set y := x + β • (x - z) with hyy
      have hn : nes g β x₀ (t + 1 + 1) = y - g y := rfl
      have e : (1 - α) • (z + α⁻¹ • (x - z)) + α • y - α⁻¹ • g y = x + α⁻¹ • (y - g y - x) := by
        have e2 : y = (1 + α)⁻¹ • (x + α • (z + α⁻¹ • (x - z))) := by rw [← hy, inv_smul_smul₀ a1]
        have e3 : α⁻¹ • (α • y) = y := inv_smul_smul₀ hα.ne' y
        have e4 : (1 - α) • (z + α⁻¹ • (x - z)) + α • y - x - α⁻¹ • (y - x) = 0 := by
          rw [e2]
          match_scalars <;> field_simp <;> ring
        calc _ = ((1 - α) • (z + α⁻¹ • (x - z)) + α • y - x - α⁻¹ • (y - x)) + (x + α⁻¹ • (y - g y - x)) := by module
          _ = _ := by rw [e4, zero_add]
      rw [e] at this
      rw [hn]
      calc _ ≤ _ := this
        _ ≤ (1 - α) * ((1 - α) ^ (t + 1) * (f x₀ + μ / 2 * ‖x₀‖ ^ 2)) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = _ := by ring
  cases t with
  | zero => simp only [nes, pow_zero, one_mul]; have : 0 ≤ μ / 2 * ‖x₀‖ ^ 2 := by rw [← hμ]; positivity
            linarith
  | succ t =>
    have : 0 ≤ μ / 2 * ‖nes g β x₀ t + α⁻¹ • (nes g β x₀ (t + 1) - nes g β x₀ t)‖ ^ 2 := by rw [← hμ]; positivity
    linarith [hE t]

omit [InnerProductSpace ℝ E] in
/-- on a quadratic -/
lemma nes_quad [Module ℝ E] (l β : ℝ) (a : E) (t : ℕ) : nes (fun x : E => l • x) β a t = nes (fun x : ℝ => l * x) β 1 t • a := by
  have : ∀ t, nes (fun x : E => l • x) β a t = nes (fun x : ℝ => l * x) β 1 t • a ∧ nes (fun x : E => l • x) β a (t + 1) = nes (fun x : ℝ => l * x) β 1 (t + 1) • a := by
    intro t
    induction t with
    | zero => constructor <;> simp only [nes] <;> module
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      simp only [nes]; rw [ih.1, ih.2]; simp only [smul_eq_mul]; module
  exact (this t).1

/-- scalar bound for complex roots: `|x_t| ≤ ρ^t (1 + t √l)` -/
lemma nes_scalar {α l ρ s : ℝ} (hα : 0 < α) (hα1 : α < 1) (hl : α ^ 2 ≤ l) (hl1 : l ≤ 1) (hs : 0 ≤ s) (hsl : s ^ 2 = l) (hρ : 0 ≤ ρ)
    (hρ2 : ρ ^ 2 = (1 - l) * ((1 - α) / (1 + α))) (t : ℕ) :
    |nes (fun x : ℝ => l * x) ((1 - α) / (1 + α)) 1 t| ≤ ρ ^ t * (1 + t * s) := by
  set β := (1 - α) / (1 + α) with hβ
  set x := nes (fun x : ℝ => l * x) β 1 with hx
  have a1 : 0 < 1 + α := by linarith
  have rec2 : ∀ t, x (t + 2) = 2 * ((1 - l) / (1 + α)) * x (t + 1) - ρ ^ 2 * x t := by
    intro t
    have : x (t + 2) = x (t + 1) + β • (x (t + 1) - x t) - l * (x (t + 1) + β • (x (t + 1) - x t)) := rfl
    rw [this, hρ2, hβ, smul_eq_mul]; field_simp; ring
  have x0 : x 0 = 1 := rfl
  have x1 : x 1 = 1 - l := by show (1 : ℝ) - l * 1 = _; ring
  set P := (1 - l) / (1 + α) with hP
  have P0 : 0 ≤ P := div_nonneg (by linarith) a1.le
  have PQ : P ^ 2 ≤ ρ ^ 2 := by
    rw [hρ2, hP, hβ, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) a1]
    have : (1 - l) * ((1 - l) * (1 + α)) ≤ (1 - l) * ((1 - α) * (1 + α) ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    nlinarith
  have Pρ : P ≤ ρ := abs_le_of_sq_le_sq' PQ hρ |>.2
  have en : ∀ t, x (t + 1) ^ 2 - 2 * P * x (t + 1) * x t + ρ ^ 2 * x t ^ 2 = (ρ ^ 2) ^ (t + 1) * l := by
    intro t
    induction t with
    | zero =>
      rw [zero_add, x0, x1, pow_one, hρ2, hP, hβ]; field_simp; ring
    | succ t ih =>
      rw [rec2, pow_succ (ρ ^ 2) (t + 1)]; linear_combination ρ ^ 2 * ih
  have st : ∀ t, |x (t + 1)| ≤ ρ * |x t| + ρ ^ (t + 1) * s := by
    intro t
    have h1 : (x (t + 1) - P * x t) ^ 2 ≤ (ρ ^ (t + 1) * s) ^ 2 := by
      have h2 := en t
      have h3 : (ρ ^ (t + 1) * s) ^ 2 = (ρ ^ 2) ^ (t + 1) * l := by rw [mul_pow, hsl, ← pow_mul, ← pow_mul, mul_comm 2]
      have h4 : 0 ≤ (ρ ^ 2 - P ^ 2) * x t ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      rw [h3, ← h2]; linarith
    have h5 : |x (t + 1) - P * x t| ≤ ρ ^ (t + 1) * s := abs_le_of_sq_le_sq h1 (by positivity)
    calc |x (t + 1)| = |P * x t + (x (t + 1) - P * x t)| := by ring_nf
      _ ≤ |P * x t| + |x (t + 1) - P * x t| := abs_add _ _
      _ ≤ _ := add_le_add (by rw [abs_mul, abs_of_nonneg P0]; exact mul_le_mul_of_nonneg_right Pρ (abs_nonneg _)) h5
  induction t with
  | zero => rw [x0]; simp
  | succ t ih =>
    calc |x (t + 1)| ≤ ρ * |x t| + ρ ^ (t + 1) * s := st t
      _ ≤ ρ * (ρ ^ t * (1 + t * s)) + ρ ^ (t + 1) * s := by have := mul_le_mul_of_nonneg_left ih hρ; linarith
      _ = _ := by push_cast; ring

end

section sum
variable {ι : Type} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
omit [Fintype ι] in
lemma nes_dsum (g : ι → E → E) (β : ℝ) (x₀ : PiLp 2 (fun _ : ι => E)) (i : ι) (t : ℕ) : nes (dsum g) β x₀ t i = nes (g i) β (x₀ i) t := by
  have : ∀ t, nes (dsum g) β x₀ t i = nes (g i) β (x₀ i) t ∧ nes (dsum g) β x₀ (t + 1) i = nes (g i) β (x₀ i) (t + 1) := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      simp only [nes, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, dsum_apply]
      rw [ih.1, ih.2]
  exact (this t).1
end sum

end Tuning
