import Tower.Main

/-! The main theorem as a statement about first hitting times. -/

namespace Tuning
open InnerProductSpace Real

/-- a power of two near `κ` -/
lemma exists_scale {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1) : ∃ m : ℕ, 1 ≤ 2 ^ m * μ ∧ 2 ^ m * μ ≤ 2 := by
  obtain ⟨n, h2, h3⟩ := exists_nat_pow_near (x := 1 / μ) (y := 2) (by rw [le_div_iff₀ h0]; linarith) (by norm_num)
  refine ⟨n + 1, ?_, ?_⟩
  · have := mul_lt_mul_of_pos_right h3 h0
    rw [one_div_mul_cancel h0.ne'] at this; exact this.le
  · have := mul_le_mul_of_nonneg_right h2 h0.le
    rw [one_div_mul_cancel h0.ne'] at this
    rw [pow_succ]; linarith

/-- **First hitting times.** One function, one start at rest. For every accuracy `ε` between `e^{-κ}` and `κ^{-12}`, every real pair `(β, γ)`
and every single step `t`: if the gap after `t` steps is at most `ε` times the starting gap then `t ≥ κ log(1/ε) / 802`.
Nesterov's method with its usual constant parameters is below `ε` from step `√κ log(2/ε)` on. -/
theorem first_hitting {μ : ℝ} (h0 : 0 < μ) (hμ : μ ≤ 1 / 100000) :
    ∃ (m : ℕ) (f : PiLp 2 (fun _ : Fin (pieces m) => W3) → ℝ) (g : PiLp 2 (fun _ : Fin (pieces m) => W3) → PiLp 2 (fun _ : Fin (pieces m) => W3))
      (x₀ : PiLp 2 (fun _ : Fin (pieces m) => W3)),
      2 ^ m * μ ≤ 2 ∧ IsClass μ 1 f g ∧ f 0 = 0 ∧ g 0 = 0 ∧ (∀ x, 0 ≤ f x) ∧ 0 < f x₀ ∧
      ∀ ε : ℝ, exp (-(1 / μ)) ≤ ε → ε ≤ μ ^ 12 →
        (∀ (β γ : ℝ) (t : ℕ), f (hb g β γ x₀ x₀ (t + 1)) ≤ ε * f x₀ → log (1 / ε) / (802 * μ) ≤ t) ∧
        ∀ t : ℕ, log (2 / ε) / √μ ≤ t → f (nes g ((1 - √μ) / (1 + √μ)) x₀ t) ≤ ε * f x₀ := by
  obtain ⟨m, hm, hm2⟩ := exists_scale h0 (by linarith)
  obtain ⟨f, g, x₀, c, f0, g0, fp, fx, hH, hN⟩ := universal h0 hμ hm hm2
  refine ⟨m, f, g, x₀, hm2, c, f0, g0, fp, fx, ?_⟩
  intro ε he1 he2
  have e0 : 0 < ε := (exp_pos _).trans_le he1
  have L1 : log (1 / ε) = -log ε := by rw [one_div, log_inv]
  have L2 : -(1 / μ) ≤ log ε := (le_log_iff_exp_le e0).2 he1
  have L3 : log ε ≤ 12 * log μ := by
    have := log_le_log e0 he2
    rwa [log_pow] at this
  constructor
  · intro β γ t ht
    by_contra hh
    push_neg at hh
    rw [L1, lt_div_iff₀ (by positivity)] at hh
    -- inside the horizon
    have t1 : ((t + 1 : ℕ) : ℝ) * μ ^ 2 ≤ 1 := by
      have k1 : (t : ℝ) * (802 * μ) * μ ≤ 1 := by
        have := mul_le_mul_of_nonneg_right (hh.le.trans (by linarith : -log ε ≤ 1 / μ)) h0.le
        rwa [one_div_mul_cancel h0.ne'] at this
      have k2 : μ ^ 2 ≤ 1 / 2 := by nlinarith
      push_cast; nlinarith
    have h1 := (hH β γ t t1).trans ht
    have h2 : μ ^ 6 * (1 - 200 * μ) ^ (2 * t) ≤ ε := le_of_mul_le_mul_right h1 fx
    have r0 : 0 < 1 - 200 * μ := by linarith
    have h3 := log_le_log (by positivity) h2
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h3
    have h4 : -(200.5 * μ) ≤ log (1 - 200 * μ) := by
      have := one_sub_inv_le_log_of_pos r0
      refine le_trans ?_ this
      have k : 1 - (1 - 200 * μ)⁻¹ = -(200 * μ) / (1 - 200 * μ) := by field_simp
      rw [k, le_div_iff₀ r0]; nlinarith
    push_cast at h3
    have t0 : (0 : ℝ) ≤ 2 * t := by positivity
    have h5 := mul_le_mul_of_nonneg_left h4 t0
    linarith
  · intro t ht
    refine (hN t).trans ?_
    apply mul_le_mul_of_nonneg_right _ fx.le
    have s0 : 0 < √μ := sqrt_pos.2 h0
    have s1 : √μ < 1 := by rw [sqrt_lt' (by norm_num)]; linarith
    rw [div_le_iff₀ s0] at ht
    have h1 : (1 - √μ) ^ t ≤ exp (-(t * √μ)) := by
      calc (1 - √μ) ^ t ≤ (exp (-√μ)) ^ t := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-√μ)]) t
        _ = _ := by rw [← exp_nat_mul]; ring_nf
    have h2 : exp (-(t * √μ)) ≤ ε / 2 := by
      rw [← le_log_iff_exp_le (by positivity)]
      have : log (ε / 2) = -log (2 / ε) := by rw [← log_inv, inv_div]
      rw [this]; linarith
    linarith

end Tuning
