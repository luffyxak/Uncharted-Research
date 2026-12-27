import Block
import Quad
import Sum

/-! Rescaling a function: heavy ball follows. -/

namespace Tuning
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma isClass_scale {μ L w : ℝ} (hw : 0 < w) {f : E → ℝ} {g : E → E} (h : IsClass μ L f g) :
    IsClass μ L (fun x => w ^ 2 * f (w⁻¹ • x)) (fun x => w • g (w⁻¹ • x)) := by
  have key : ∀ x y : E, w ^ 2 * f (w⁻¹ • y) - w ^ 2 * f (w⁻¹ • x) - ⟪w • g (w⁻¹ • x), y - x⟫_ℝ
      = w ^ 2 * (f (w⁻¹ • y) - f (w⁻¹ • x) - ⟪g (w⁻¹ • x), w⁻¹ • y - w⁻¹ • x⟫_ℝ) := by
    intro x y
    rw [← smul_sub, inner_smul_left, inner_smul_right, conj_trivial]
    field_simp; ring
  have nrm : ∀ x y : E, w ^ 2 * ‖w⁻¹ • y - w⁻¹ • x‖ ^ 2 = ‖y - x‖ ^ 2 := by
    intro x y
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  constructor
  · intro x y
    have := mul_le_mul_of_nonneg_left (h.lower (w⁻¹ • x) (w⁻¹ • y)) (sq_nonneg w)
    show _ ≤ w ^ 2 * f (w⁻¹ • y) - w ^ 2 * f (w⁻¹ • x) - ⟪w • g (w⁻¹ • x), y - x⟫_ℝ
    rw [key, ← nrm]; linarith
  · intro x y
    have := mul_le_mul_of_nonneg_left (h.upper (w⁻¹ • x) (w⁻¹ • y)) (sq_nonneg w)
    show w ^ 2 * f (w⁻¹ • y) - w ^ 2 * f (w⁻¹ • x) - ⟪w • g (w⁻¹ • x), y - x⟫_ℝ ≤ _
    rw [key, ← nrm]; linarith

omit [InnerProductSpace ℝ E] in
lemma hb_scale [Module ℝ E] {w : ℝ} (hw : w ≠ 0) (g : E → E) (β γ : ℝ) (a b : E) (t : ℕ) :
    hb (fun x => w • g (w⁻¹ • x)) β γ (w • a) (w • b) t = w • hb g β γ a b t := by
  have : ∀ t, hb (fun x => w • g (w⁻¹ • x)) β γ (w • a) (w • b) t = w • hb g β γ a b t ∧
      hb (fun x => w • g (w⁻¹ • x)) β γ (w • a) (w • b) (t + 1) = w • hb g β γ a b (t + 1) := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show hb (fun x => w • g (w⁻¹ • x)) β γ (w • a) (w • b) (n + 2) = w • hb g β γ a b (n + 2)
      simp only [hb]
      rw [ih.1, ih.2, inv_smul_smul₀ hw]
      module
  exact (this t).1

end Tuning
