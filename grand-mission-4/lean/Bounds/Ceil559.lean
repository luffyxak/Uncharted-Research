import Ceiling

/-! The Mission III ceiling with the last rounding step done exactly: 559 instead of 560. -/

namespace Tuning
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Ceiling.** For condition number 1000, heavy ball with momentum `0.88` and step `0.738` brings EVERY function of the class (minimum `F 0 = 0`)
to 0.1% of its initial gap within 559 gradient steps, from every start at rest. -/
theorem ceiling_559 {F : E → ℝ} {G : E → E} (hF : IsClass (1 / 1000) 1 F G) (F0 : F 0 = 0) (G0 : G 0 = 0) (x₀ : E) (t : ℕ) (ht : 559 ≤ t) :
    F (hb G (88 / 100) (738 / 1000) x₀ x₀ (t + 1)) ≤ F x₀ / 1000 := by
  set X := hb G (88 / 100) (738 / 1000) x₀ x₀ with hX
  set H : E → ℝ := fun x => F x - 1 / 1000 / 2 * ⟪x, x⟫_ℝ with hH
  set p : E → E := fun x => G x - (1 / 1000 : ℝ) • x with hp
  have int : ∀ x y, H x + ⟪p x, y - x⟫_ℝ + 1 / (2 * (1 - 1 / 1000)) * ‖p y - p x‖ ^ 2 ≤ H y := by
    intro x y; have := hF.interp (by norm_num) x y; simp only [hH, hp, real_inner_self_eq_norm_sq]; exact this
  have H0 : H 0 = 0 := by simp [hH, F0]
  have p0 : p 0 = 0 := by simp [hp, G0]
  have ia : ∀ x, 1 / (2 * (1 - 1 / 1000)) * ⟪p x, p x⟫_ℝ ≤ H x := by
    intro x; have := int 0 x; rw [H0, p0, inner_zero_left, sub_zero, ← real_inner_self_eq_norm_sq] at this; linarith
  have ib : ∀ x, H x - ⟪x, p x⟫_ℝ + 1 / (2 * (1 - 1 / 1000)) * ⟪p x, p x⟫_ℝ ≤ 0 := by
    intro x; have := int x 0; rw [H0, p0, zero_sub, zero_sub, inner_neg_right, norm_neg, ← real_inner_self_eq_norm_sq, real_inner_comm] at this; linarith
  have nx : ∀ t, X (t + 2) = ((939631 / 500000) : ℝ) • X (t + 1) + ((-(22 / 25)) : ℝ) • X t + ((-(369 / 500)) : ℝ) • p (X (t + 1)) := by
    intro t
    show X (t + 1) + (88 / 100 : ℝ) • (X (t + 1) - X t) - (738 / 1000 : ℝ) • G (X (t + 1)) = _
    simp only [hp]; module
  have dec : ∀ t, H (X (t + 1)) + lyP (X (t + 1)) (X t) (p (X (t + 1))) ≤ (4937 / 5000) ^ t * ((23789593 / 20000000) * F x₀) := by
    intro t
    induction t with
    | zero =>
      have := lyP_start x₀ (p x₀) (ia x₀) (ib x₀)
      have e : H x₀ + 1 / 1000 / 2 * ⟪x₀, x₀⟫_ℝ = F x₀ := by simp only [hH]; ring
      rw [e] at this
      rw [pow_zero, one_mul]; exact this
    | succ t ih =>
      set x := X (t + 1) with hx
      set y := X t with hy
      set z := X (t + 2) with hz
      have hzz : z = ((939631 / 500000) : ℝ) • x + ((-(22 / 25)) : ℝ) • y + ((-(369 / 500)) : ℝ) • p x := nx t
      have lin : ∀ w, ⟪z, w⟫_ℝ = (939631 / 500000) * ⟪x, w⟫_ℝ + (-(22 / 25)) * ⟪y, w⟫_ℝ + (-(369 / 500)) * ⟪p x, w⟫_ℝ := by
        intro w; rw [hzz]; simp only [inner_add_left, real_inner_smul_left]
      have c1 := lin (p z)
      have c2 := lin (p x)
      have n1 : ‖p x - p z‖ ^ 2 = ⟪p x, p x⟫_ℝ - 2 * ⟪p x, p z⟫_ℝ + ⟪p z, p z⟫_ℝ := by
        rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      have n2 : ‖p z - p x‖ ^ 2 = ⟪p x, p x⟫_ℝ - 2 * ⟪p x, p z⟫_ℝ + ⟪p z, p z⟫_ℝ := by rw [← n1, norm_sub_rev]
      have j4 := int z x
      have j5 := int x z
      rw [n1, inner_sub_right, real_inner_comm, real_inner_comm z] at j4
      rw [n2, inner_sub_right, real_inner_comm, real_inner_comm x] at j5
      rw [c1] at j4
      rw [c2] at j5
      have j2 := ib z
      rw [c1] at j2
      have := lyP_step x y (p x) (p z) (by have := ib x; linarith) (ia x) (by linarith) (ia z) (by linarith) (by linarith)
      rw [← hzz] at this
      calc _ ≤ _ := this
        _ ≤ (4937 / 5000) * ((4937 / 5000) ^ t * ((23789593 / 20000000) * F x₀)) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by ring
  have h1 := dec t
  have h2 := lyP_low (X (t + 1)) (X t) (p (X (t + 1)))
  have h3 : F (X (t + 1)) = H (X (t + 1)) + 1 / 1000 / 2 * ⟪X (t + 1), X (t + 1)⟫_ℝ := by simp only [hH]; ring
  have h4 : 0 ≤ F x₀ := by
    have := hF.lower 0 x₀; rw [F0, G0, inner_zero_left, sub_zero, sub_zero, sub_zero] at this
    exact le_trans (by positivity) this
  have h5 : ((4937 / 5000) : ℝ) ^ t * (23789593 / 20000000) ≤ 1 / 1000 := by
    calc ((4937 / 5000) : ℝ) ^ t * (23789593 / 20000000) ≤ (4937 / 5000) ^ 559 * (23789593 / 20000000) := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht) (by norm_num)
      _ ≤ 1 / 1000 := by norm_num
  calc F (X (t + 1)) ≤ (4937 / 5000) ^ t * ((23789593 / 20000000) * F x₀) := by rw [h3]; linarith
    _ = (4937 / 5000) ^ t * (23789593 / 20000000) * F x₀ := by ring
    _ ≤ 1 / 1000 * F x₀ := mul_le_mul_of_nonneg_right h5 h4
    _ = _ := by ring

end Tuning

#print axioms Tuning.ceiling_559
