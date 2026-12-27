import AllTime

/-! From an explicit iteration on, every fixed heavy-ball setting is worse than the classical accelerated guarantee. -/

namespace Tuning
open InnerProductSpace

/-- Numerical comparison of the two bounds. -/
lemma versus_bound {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) {t : ℕ} (ht : 130 * √(1 / μ) * Real.log (1 / μ) ≤ t) :
    1 / μ * (1 - √μ / 2) ^ t < μ ^ 22 * (1 - 10 * μ) ^ t := by
  obtain ⟨s, hs⟩ : ∃ s, s = √μ := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 h0
  have hsq : s * s = μ := by rw [hs]; exact Real.mul_self_sqrt h0.le
  have hs1 : s ≤ 0.03163 := by
    rw [hs]; exact (Real.sqrt_le_sqrt h1).trans (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (1 / μ) := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; exact Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  have hlogμ : Real.log μ = -L := by rw [hL, one_div, Real.log_inv, neg_neg]
  have hinv : √(1 / μ) = 1 / s := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, hs]
  rw [hinv, ← hL] at ht
  have hts : 130 * L ≤ t * s := by
    have := mul_le_mul_of_nonneg_right ht hs0.le
    have e : 130 * (1 / s) * L * s = 130 * L := by field_simp
    linarith
  have hts0 : 0 ≤ t * s := by linarith
  have p1 : 0 < 1 - s / 2 := by linarith
  have p2 : 0 < 1 - 10 * μ := by linarith
  have l1 : Real.log (1 - s / 2) ≤ -(s / 2) := by have := Real.log_le_sub_one_of_pos p1; linarith
  have l2 : -(0.3196 * s) ≤ Real.log (1 - 10 * μ) := by
    have a1 := Real.one_sub_inv_le_log_of_pos p2
    have a2 : (1 - 10 * μ)⁻¹ ≤ 1 + 10.102 * μ := by
      rw [inv_le_iff_one_le_mul₀ p2]
      have : μ * μ ≤ μ * (1 / 1000) := mul_le_mul_of_nonneg_left h1 h0.le
      linarith
    have a3 : μ ≤ s * 0.03163 := by rw [← hsq]; exact mul_le_mul_of_nonneg_left hs1 hs0.le
    linarith
  rw [← hs]
  have e1 : 1 / μ * (1 - s / 2) ^ t = Real.exp (L + t * Real.log (1 - s / 2)) := by
    rw [Real.exp_add, hL, Real.exp_log (by positivity), mul_comm (t : ℝ), Real.exp_mul, Real.exp_log p1, Real.rpow_natCast]
  have e2 : μ ^ 22 * (1 - 10 * μ) ^ t = Real.exp (22 * -L + t * Real.log (1 - 10 * μ)) := by
    have e3 : Real.exp (22 * -L) = μ ^ 22 := by
      rw [← hlogμ, show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.exp_log (pow_pos h0 _)]
    rw [Real.exp_add, e3, mul_comm (t : ℝ), Real.exp_mul, Real.exp_log p2, Real.rpow_natCast]
  rw [e1, e2]
  apply Real.exp_lt_exp.2
  have k1 := mul_le_mul_of_nonneg_left l1 (Nat.cast_nonneg (α := ℝ) t)
  have k2 := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α := ℝ) t)
  linarith

/-- **No fixed tuning of heavy ball is accelerated after an explicit number of iterations.**
For every `κ = 1/μ ≥ 1000` there are one `μ`-strongly convex, `1`-smooth function `f` on a finite-dimensional Euclidean space, with
minimiser `0`, and one start `a` with `‖a‖ = 1`, such that for **every** momentum `β`, **every** step `γ` and **every**
`t ≥ 130 √κ log κ`, heavy ball from rest at `a` satisfies `max (‖x_t‖, ‖x_{t+1}‖) > κ (1 - 1/(2√κ))^t`.
The right side bounds the distance to the minimiser for Nesterov's constant-momentum method on the same `f` and start. -/
theorem no_acceleration {μ : ℝ} (h0 : 0 < μ) (hμ : μ ≤ 1 / 1000) :
    ∃ (ι : Type) (_ : Fintype ι) (f : PiLp 2 (fun _ : ι => V) → ℝ)
      (g : PiLp 2 (fun _ : ι => V) → PiLp 2 (fun _ : ι => V)) (a : PiLp 2 (fun _ : ι => V)),
      (∀ x, HasGradientAt f (g x) x) ∧ (∀ x y, ‖g x - g y‖ ≤ ‖x - y‖) ∧ IsClass μ 1 f g ∧ g 0 = 0 ∧ ‖a‖ = 1 ∧
        ∀ β γ : ℝ, ∀ t : ℕ, 130 * √(1 / μ) * Real.log (1 / μ) ≤ t →
          1 / μ * (1 - √μ / 2) ^ t < max ‖hb g β γ a a t‖ ‖hb g β γ a a (t + 1)‖ := by
  obtain ⟨ι, hι, f, g, a, c1, c2, c3, c4, c5, h⟩ := all_time_obstruction h0 hμ
  exact ⟨ι, hι, f, g, a, c1, c2, c3, c4, c5, fun β γ t ht => (versus_bound h0 hμ ht).trans_le (h β γ t)⟩

end Tuning

#print axioms Tuning.no_acceleration
