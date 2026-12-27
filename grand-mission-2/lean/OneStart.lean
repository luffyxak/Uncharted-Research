import OneFinal

/-! In dimension one the slow start has to depend on the setting: no start is slow for all settings at once. -/

namespace Tuning

/-- **Dimension one cannot have a common start.** For every function of one variable with minimiser `0` whose slopes lie between
`μ > 0` and `1`, and every pair of starting points, some setting (`β = 0` and a step `γ` between `1` and `1/μ`) reaches the minimiser exactly at the
first step and stays there. -/
theorem one_dimension_no_common_start {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1) {g : ℝ → ℝ}
    (hg : ∀ x y, x ≤ y → μ * (y - x) ≤ g y - g x ∧ g y - g x ≤ y - x) (hg0 : g 0 = 0) (x₀ x₁ : ℝ) :
    ∃ γ : ℝ, 1 ≤ γ ∧ γ ≤ 1 / μ ∧ ∀ t, hb g 0 γ x₀ x₁ (t + 2) = 0 := by
  have hrec : ∀ γ (t : ℕ), hb g 0 γ x₀ x₁ (t + 2) = hb g 0 γ x₀ x₁ (t + 1) - γ * g (hb g 0 γ x₀ x₁ (t + 1)) := by
    intro γ t
    have e1 : hb g 0 γ x₀ x₁ (t + 2) = hb g 0 γ x₀ x₁ (t + 1) + 0 * (hb g 0 γ x₀ x₁ (t + 1) - hb g 0 γ x₀ x₁ t)
      - γ * g (hb g 0 γ x₀ x₁ (t + 1)) := rfl
    rw [e1]; ring
  -- a step that lands on the minimiser
  have hstep : ∃ γ : ℝ, 1 ≤ γ ∧ γ ≤ 1 / μ ∧ x₁ - γ * g x₁ = 0 := by
    rcases lt_trichotomy x₁ 0 with h | h | h
    · obtain ⟨a1, a2⟩ := hg x₁ 0 h.le
      rw [hg0] at a1 a2
      have h2 : g x₁ < 0 := by have := mul_pos_of_neg_of_neg (neg_lt_zero.2 h0) h; linarith
      refine ⟨x₁ / g x₁, ?_, ?_, ?_⟩
      · rw [le_div_iff_of_neg h2]; linarith
      · rw [div_le_iff_of_neg h2, one_div, inv_mul_le_iff₀ h0]; linarith
      · rw [div_mul_cancel₀ _ h2.ne, sub_self]
    · exact ⟨1, le_refl 1, by rwa [le_div_iff₀ h0, one_mul], by rw [h, hg0]; ring⟩
    · obtain ⟨a1, a2⟩ := hg 0 x₁ h.le
      rw [hg0] at a1 a2
      have h2 : 0 < g x₁ := by have := mul_pos h0 h; linarith
      refine ⟨x₁ / g x₁, ?_, ?_, ?_⟩
      · rw [le_div_iff₀ h2]; linarith
      · rw [div_le_iff₀ h2, one_div, inv_mul_eq_div, le_div_iff₀ h0]; linarith
      · rw [div_mul_cancel₀ _ h2.ne', sub_self]
  obtain ⟨γ, k1, k2, k3⟩ := hstep
  refine ⟨γ, k1, k2, fun t => ?_⟩
  induction t with
  | zero => rw [hrec]; exact k3
  | succ n ih => rw [hrec, show n + 1 + 1 = n + 2 from rfl, ih, hg0]; ring

end Tuning

#print axioms Tuning.one_dimension_no_common_start
