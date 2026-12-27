import Tower.Neg
import Tower.Ladder

/-! Every real setting and every single step `t < κ²`: one quadratic is far from zero, or the setting is in the region of the blocks. -/

namespace Tuning

/-- the curvatures used by the quadratic part -/
noncomputable def curv (μ : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then μ else if i = 1 then 16 * μ else if i = 2 then 1 else if i = 3 then 1 / 8 else (1 + 3 / 2 ^ (i - 4)) / 8

lemma curv_mem {μ : ℝ} (h0 : 0 < μ) (hμ : μ ≤ 1 / 100000) (i : ℕ) : μ ≤ curv μ i ∧ curv μ i ≤ 1 := by
  unfold curv
  split_ifs
  · constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith
  · have h1 : (1 : ℝ) ≤ 2 ^ (i - 4) := one_le_pow₀ (by norm_num)
    have h2 : 3 / (2 : ℝ) ^ (i - 4) ≤ 3 := div_le_self (by norm_num) h1
    have h3 : 0 ≤ 3 / (2 : ℝ) ^ (i - 4) := by positivity
    constructor <;> linarith

lemma curv_rung {μ l : ℝ} {J : ℕ} (h : Rung J l) : ∃ i ≤ J + 4, curv μ i = l := by
  rcases h with h | ⟨j, hj, h⟩
  · exact ⟨3, by omega, by simp [curv, h]⟩
  · refine ⟨j + 4, by omega, ?_⟩
    simp [curv, h]

set_option maxHeartbeats 3200000 in
/-- The case distinction. -/
theorem tower_cases {μ : ℝ} (h0 : 0 < μ) (hμ : μ ≤ 1 / 100000) (β γ : ℝ) {t J : ℕ} (ht : ((t + 1 : ℕ) : ℝ) * μ ^ 2 ≤ 1)
    (hJ : 18 * ((t : ℝ) + 1 / 2) ^ 2 ≤ 2 ^ J) :
    (∃ i ≤ J + 4, 1 / 32 * (1 - 200 * μ) ^ (2 * t) ≤ q β (γ * curv μ i) (t + 1) ^ 2) ∨
      (0 ≤ β ∧ 399 * μ ≤ 1 - β ∧ 100 * (1 - β) ≤ γ ∧ γ ≤ 4) := by
  have c0 : curv μ 0 = μ := by simp [curv]
  have c1 : curv μ 1 = 16 * μ := by simp [curv]
  have c2 : curv μ 2 = 1 := by simp [curv]
  have r0 : 0 < 1 - 200 * μ := by linarith
  have P0 : 0 < (1 - 200 * μ) ^ (2 * t) := pow_pos r0 _
  have P1 : (1 - 200 * μ) ^ (2 * t) ≤ 1 := pow_le_one₀ r0.le (by linarith)
  have hsq : 499 / 500 ≤ 1 - 200 * μ := by linarith
  have big : ∀ x : ℝ, 1 / 4 ≤ |x| → 1 / 32 * (1 - 200 * μ) ^ (2 * t) ≤ x ^ 2 := by
    intro x hx
    rw [← sq_abs]; nlinarith
  have pw : ∀ x : ℝ, (1 / 2 : ℝ) * (1 - 200 * μ) ^ (t + 1) ≤ |x| → 1 / 32 * (1 - 200 * μ) ^ (2 * t) ≤ x ^ 2 := by
    intro x hx
    rw [← sq_abs]
    have h1 := pow_le_pow_left₀ (by positivity) hx 2
    have h2 : ((1 / 2 : ℝ) * (1 - 200 * μ) ^ (t + 1)) ^ 2 = 1 / 4 * (1 - 200 * μ) ^ 2 * (1 - 200 * μ) ^ (2 * t) := by ring
    rw [h2] at h1
    refine le_trans ?_ h1
    exact mul_le_mul_of_nonneg_right (by nlinarith) P0.le
  rcases lt_or_ge β 0 with hβ | hβ
  · left
    obtain ⟨B, rfl⟩ : ∃ B, β = -B := ⟨-β, by ring⟩
    have h4 : 1 / 2 * (1 - 200 * μ) ^ (t + 1) ≤ 1 / 2 * (1 - 4 * μ) ^ (t + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0.le (by linarith) _) (by norm_num)
    rcases neg_single h0 hμ (B := B) (γ := γ) (by linarith) (t + 1) ht with h | h | h
    · exact ⟨0, by omega, by rw [c0]; exact pw _ (h4.trans h)⟩
    · exact ⟨1, by omega, by rw [c1]; exact pw _ (h4.trans h)⟩
    · exact ⟨2, by omega, by rw [c2]; exact big _ (by linarith)⟩
  rcases le_or_lt γ 0 with hγ | hγ
  · left
    refine ⟨0, by omega, ?_⟩
    rw [c0]; apply big
    have := q_neg_step hβ (mul_nonpos_of_nonpos_of_nonneg hγ h0.le) (t + 1)
    rw [abs_of_nonneg (by linarith)]; linarith
  rcases lt_or_ge (2 * (1 + β)) γ with hb | hb
  · left
    refine ⟨2, by omega, ?_⟩
    rw [c2]; apply big
    have := q_big (β := β) (g := γ * 1) (by
      rw [abs_of_nonneg hβ, mul_one, abs_of_nonpos (by linarith)]; linarith) (t + 1)
    linarith
  have hg0 : 0 < γ * μ := mul_pos hγ h0
  rcases le_or_lt β ((1 - 200 * μ) ^ 2) with hs | hs
  · rcases le_or_lt ((1 - 200 * μ) ^ 2 - (1 + β - γ * μ) * (1 - 200 * μ) + β) 0 with hp | hp
    · left
      refine ⟨0, by omega, ?_⟩
      rw [c0]; apply pw
      have h1 := q_slow (β := β) (g := γ * μ) (ρ := 1 - 200 * μ) hβ r0 (by linarith) hp (t + 1)
      have h2 : 0 < (1 - 200 * μ) ^ (t + 1) := pow_pos r0 _
      exact (by linarith : 1 / 2 * (1 - 200 * μ) ^ (t + 1) ≤ q β (γ * μ) (t + 1)).trans (le_abs_self _)
    · right
      have e1 : 399 * μ ≤ 1 - β := by nlinarith
      refine ⟨hβ, e1, ?_, by nlinarith⟩
      -- `γ ρ ≥ 200 (ρ - β)`
      have e2 : 0 < μ * (γ * (1 - 200 * μ) - 200 * (1 - 200 * μ - β)) := by linarith
      have e3 : 0 < γ * (1 - 200 * μ) - 200 * (1 - 200 * μ - β) := (mul_pos_iff_of_pos_left h0).1 e2
      have e4 : 100 * (1 - β) * (1 - 200 * μ) ≤ γ * (1 - 200 * μ) := by nlinarith
      exact le_of_mul_le_mul_right e4 r0
  left
  by_cases hhyp : 1 < β ∧ 32 * (γ * μ) * (2 + (β - 1)) ≤ (β - 1) ^ 2
  · have := q_pair_big (b := β - 1) (g := γ * μ) (by linarith [hhyp.1]) hg0.le hhyp.2 (t + 1)
    rw [show 1 + (β - 1) = β by ring] at this
    rcases this with h | h
    · exact ⟨0, by omega, by rw [c0]; exact big _ h⟩
    · refine ⟨1, by omega, ?_⟩
      rw [c1, show γ * (16 * μ) = 16 * (γ * μ) by ring]; exact big _ h
  have hβ2 : β ≤ 2 ∧ (β ≤ 1 ∨ (1 < β ∧ (β - 1) ^ 2 ≤ 96 * (γ * μ))) := by
    rcases le_or_lt β 1 with h | h
    · exact ⟨by linarith, Or.inl h⟩
    · have h2 : (β - 1) ^ 2 < 32 * (γ * μ) * (2 + (β - 1)) := lt_of_not_ge fun hh => hhyp ⟨h, hh⟩
      have h3 : β - 1 ≤ 1 := by
        refine le_of_not_lt fun hh => ?_
        have h4 : γ * μ ≤ 2 * (1 + β) * μ := mul_le_mul_of_nonneg_right hb h0.le
        have h5 : 32 * (γ * μ) * (2 + (β - 1)) ≤ 32 * (2 * (1 + β) * μ) * (2 + (β - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h6 : (1 + β) ^ 2 ≤ (3 * (β - 1)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h7 : 64 * μ * (1 + β) ^ 2 ≤ 64 * μ * (3 * (β - 1)) ^ 2 := mul_le_mul_of_nonneg_left h6 (by linarith)
        have h8 : 64 * μ * (3 * (β - 1)) ^ 2 ≤ (β - 1) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hμ (sq_nonneg (β - 1))
          linarith [sq_nonneg (β - 1)]
        linarith
      refine ⟨by linarith, Or.inr ⟨h, ?_⟩⟩
      have := mul_le_mul_of_nonneg_left (by linarith : 2 + (β - 1) ≤ 3) (by linarith : 0 ≤ 32 * (γ * μ))
      linarith
  obtain ⟨l, hl, hq⟩ := ladder h0 hμ (by nlinarith : 9 / 10 ≤ β) hβ2.2 hβ2.1 hγ hb hJ
  obtain ⟨i, hi, hi2⟩ := curv_rung (μ := μ) hl
  refine ⟨i, hi, ?_⟩
  rw [hi2]
  refine le_trans ?_ hq
  have h1 : (1 - 200 * μ) ^ 2 ≤ min 1 β := le_min (by nlinarith) hs.le
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 (t + 1)
  have h3 : ((1 - 200 * μ) ^ 2) ^ (t + 1) = (1 - 200 * μ) ^ 2 * (1 - 200 * μ) ^ (2 * t) := by rw [← pow_mul]; ring
  rw [h3] at h2
  have h4 : 25 / 32 * (1 - 200 * μ) ^ (2 * t) ≤ (1 - 200 * μ) ^ 2 * (1 - 200 * μ) ^ (2 * t) := mul_le_mul_of_nonneg_right (by nlinarith) P0.le
  linarith

end Tuning
