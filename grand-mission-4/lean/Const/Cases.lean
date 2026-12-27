import Tower.QuadNeg
import Const.Growth

/-! Every setting of `(β, γ)`: either one of three quadratics keeps every early iterate away from zero,
or the setting lies in the resonant region and the spiral has had time to grow. -/

namespace Tuning.Const

/-- The region that needs the spirals. -/
def Reso (μ L : ℝ) (p : ℝ × ℝ) : Prop :=
  21000000 * L ^ 2 * μ ≤ p.2 ∧ p.2 ≤ 2 * (1 + p.1) ∧ 1 - p.2 / 64 ≤ p.1 ∧ (p.1 ≤ 1 ∨ (p.1 - 1) ^ 2 ≤ 96 * p.2 * μ)

lemma q_pos {B c g : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (h : 1 ≤ c + B) (hg : 1 + -B - g = c) (t : ℕ) : 1 ≤ q (-B) g t := by
  have : ∀ t, 1 ≤ q (-B) g t ∧ 1 ≤ q (-B) g (t + 1) := by
    intro t
    induction t with
    | zero => simp [q]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show 1 ≤ q (-B) g (n + 2)
      rw [q_two, hg]
      nlinarith [mul_le_mul_of_nonneg_left ih.1 hB, mul_le_mul_of_nonneg_left ih.2 hc]
  exact (this t).1

lemma pow_ge_exp {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 4.2) (t : ℕ) : Real.exp (t * (γ / 37)) ≤ (1 + γ / 32) ^ t := by
  have hx : 0 < 1 + γ / 32 := by linarith
  have hlog : γ / 37 ≤ Real.log (1 + γ / 32) := by
    have h2 := Real.one_sub_inv_le_log_of_pos hx
    have h3 : γ / 37 ≤ 1 - (1 + γ / 32)⁻¹ := by
      have : 1 - (1 + γ / 32)⁻¹ = (γ / 32) / (1 + γ / 32) := by field_simp
      rw [this, div_le_div_iff₀ (by norm_num) hx]; nlinarith
    linarith
  calc Real.exp (t * (γ / 37)) = Real.exp (γ / 37) ^ t := by rw [Real.exp_nat_mul]
    _ ≤ (1 + γ / 32) ^ t := pow_le_pow_left₀ (Real.exp_pos _).le (by
        rw [← Real.exp_log hx]; exact Real.exp_le_exp.2 hlog) t

set_option maxHeartbeats 1000000 in
/-- The case distinction. -/
lemma setting_cases {μ L : ℝ} (h0 : 0 < μ) (hμ : μ ≤ 1 / 50000) (hL1 : 1 ≤ L) (β γ : ℝ) {t : ℕ}
    (ht : t * (50000 * μ * L) ≤ 1) :
    1 / 4 ≤ |q β (γ * μ) t| ∨ 1 / 4 ≤ |q β (γ * (16 * μ)) t| ∨ 1 / 4 ≤ |q β (γ * 1) t| ∨
      (Reso μ L (β, γ) ∧ 450 * L ≤ t * γ) := by
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have htμ0 : 0 ≤ t * μ := by positivity
  have htμL : t * μ * L ≤ 1 / 50000 := by linarith
  have htμ : t * μ ≤ 1 / 50000 := by nlinarith
  have e16 : γ * (16 * μ) = 16 * (γ * μ) := by ring
  rcases lt_or_ge β 0 with hβ | hβ
  · -- negative momentum
    obtain ⟨B, rfl⟩ : ∃ B, β = -B := ⟨-β, by ring⟩
    have hB : 0 < B := by linarith
    rcases le_or_lt 2 γ with h2 | h2
    · right; right; left
      have := q_big (β := -B) (g := γ * 1) (by
        rw [abs_neg, abs_of_pos hB, mul_one, abs_of_nonpos (by linarith)]; linarith) t
      linarith
    · have pair : -(2 * μ * (1 + B)) ≤ γ * μ → γ * μ ≤ 2 * μ →
          1 / 4 ≤ |q (-B) (γ * μ) t| ∨ 1 / 4 ≤ |q (-B) (16 * (γ * μ)) t| := fun h3 h4 =>
        q_neg_pair hB (by linarith) (by linarith) h3 h4 (by linarith)
      have h4 : γ * μ ≤ 2 * μ := mul_le_mul_of_nonneg_right h2.le h0.le
      rcases le_or_lt 0 γ with h3 | h3
      · have h5 : 0 ≤ γ * μ := mul_nonneg h3 h0.le
        rcases pair (by nlinarith) h4 with h | h
        · exact Or.inl h
        · right; left; rw [e16]; exact h
      · rcases le_or_lt 0 (1 + -B - γ) with h6 | h6
        · right; right; left
          have := q_pos (B := B) (c := 1 + -B - γ) (g := γ * 1) hB.le h6 (by linarith) (by ring) t
          rw [abs_of_nonneg (by linarith)]; linarith
        · have h7 : -(1 + B) * μ ≤ γ * μ := mul_le_mul_of_nonneg_right (by linarith) h0.le
          have h8 : 0 ≤ (1 + B) * μ := by positivity
          rcases pair (by linarith) h4 with h | h
          · exact Or.inl h
          · right; left; rw [e16]; exact h
  rcases le_or_lt γ 0 with hγ | hγ
  · left
    have := q_neg_step hβ (mul_nonpos_of_nonpos_of_nonneg hγ h0.le) t
    rw [abs_of_nonneg (by linarith)]; linarith
  rcases lt_or_ge (2 * (1 + β)) γ with hb | hb
  · right; right; left
    have := q_big (β := β) (g := γ * 1) (by
      rw [abs_of_nonneg hβ, mul_one, abs_of_nonpos (by linarith)]; linarith) t
    linarith
  have hg0 : 0 < γ * μ := mul_pos hγ h0
  by_cases hhyp : 1 < β ∧ 32 * (γ * μ) * (2 + (β - 1)) ≤ (β - 1) ^ 2
  · have := q_pair_big (b := β - 1) (g := γ * μ) (by linarith [hhyp.1]) hg0.le hhyp.2 t
    rw [show 1 + (β - 1) = β by ring] at this
    rcases this with h | h
    · exact Or.inl h
    · right; left; rw [e16]; exact h
  have early : (∀ s ≤ t, β ^ s ≤ 3) → 3 * (γ * μ) * (t : ℝ) ^ 2 ≤ 3 / 4 → 1 / 4 ≤ |q β (γ * μ) t| := by
    intro h1 h2
    have := (q_early hβ hg0.le h1 (by linarith) t le_rfl).1
    rw [abs_of_nonneg (by linarith)]; linarith
  rcases le_or_lt β (1 - γ / 64) with hs | hs
  · left
    rcases le_or_lt (256 * μ) (1 - β) with ha | ha
    · have := q_slow (β := β) (g := γ * μ) (ρ := 1 - 128 * μ) hβ (by linarith) (by linarith) (by
        have h3 : γ * μ ≤ 64 * (1 - β) * μ := mul_le_mul_of_nonneg_right (by linarith) h0.le
        have h4 : γ * μ * (1 - 128 * μ) ≤ γ * μ := by nlinarith
        have h5 : 256 * μ * μ ≤ (1 - β) * μ := mul_le_mul_of_nonneg_right ha h0.le
        nlinarith) t
      have h2 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(128 * μ)) t
      rw [← sub_eq_add_neg] at h2
      rw [abs_of_nonneg (by linarith)]
      linarith
    · apply early
      · intro s _
        exact (pow_le_one₀ hβ (by linarith)).trans (by norm_num)
      · have h3 : γ * μ ≤ 16384 * μ * μ := mul_le_mul_of_nonneg_right (by linarith) h0.le
        have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (t : ℝ))
        have h5 : (t * μ) ^ 2 ≤ (1 / 50000) ^ 2 := pow_le_pow_left₀ htμ0 htμ 2
        nlinarith
  -- friction is small against the step
  have hsq : β ≤ 1 ∨ (β - 1) ^ 2 ≤ 96 * γ * μ := by
    rcases le_or_lt β 1 with h | h
    · exact Or.inl h
    · right
      have h2 : (β - 1) ^ 2 < 32 * (γ * μ) * (2 + (β - 1)) := by
        by_contra hh; exact hhyp ⟨h, not_lt.1 hh⟩
      have h3 : β - 1 < 1 := by
        by_contra hh
        push_neg at hh
        have h4 : γ * μ ≤ 2 * (1 + β) * μ := mul_le_mul_of_nonneg_right hb h0.le
        have h5 : 32 * (γ * μ) * (2 + (β - 1)) ≤ 32 * (2 * (1 + β) * μ) * (2 + (β - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h6 : (1 + β) ^ 2 ≤ (3 * (β - 1)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h7 : 64 * μ * (1 + β) ^ 2 ≤ 64 * μ * (3 * (β - 1)) ^ 2 := mul_le_mul_of_nonneg_left h6 (by linarith)
        have h8 : 64 * μ * (3 * (β - 1)) ^ 2 ≤ (β - 1) ^ 2 := by nlinarith [sq_nonneg (β - 1)]
        nlinarith
      nlinarith
  rcases le_or_lt (96 * (γ * μ) * (t : ℝ) ^ 2) 1 with hT | hT
  · left
    apply early
    · intro s hst
      rcases le_or_lt β 1 with h | h
      · exact (pow_le_one₀ hβ h).trans (by norm_num)
      · have hb2 : (β - 1) ^ 2 ≤ 96 * γ * μ := by
          rcases hsq with h2 | h2
          · linarith
          · exact h2
        have hbj : (β - 1) * t ≤ 1 := by
          have h3 : ((β - 1) * t) ^ 2 ≤ 1 ^ 2 := by
            have := mul_le_mul_of_nonneg_right hb2 (sq_nonneg (t : ℝ))
            nlinarith
          exact le_of_sq_le_sq h3 (by norm_num)
        calc β ^ s ≤ β ^ t := pow_le_pow_right₀ h.le hst
          _ ≤ (Real.exp (β - 1)) ^ t := pow_le_pow_left₀ hβ (by linarith [Real.add_one_le_exp (β - 1)]) t
          _ = Real.exp ((β - 1) * t) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp 1 := Real.exp_le_exp.2 hbj
          _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    · linarith
  · right; right; right
    have h1 : (t * μ * L) ^ 2 ≤ (1 / 50000) ^ 2 := pow_le_pow_left₀ (by positivity) htμL 2
    have hγmin : 21000000 * L ^ 2 * μ ≤ γ := by
      by_contra hh
      push_neg at hh
      have h2 : 96 * (γ * μ) * (t : ℝ) ^ 2 ≤ 96 * (21000000 * L ^ 2 * μ * μ) * (t : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have := mul_le_mul_of_nonneg_right hh.le h0.le
        linarith
      have h3 : 96 * (21000000 * L ^ 2 * μ * μ) * (t : ℝ) ^ 2 = 2016000000 * (t * μ * L) ^ 2 := by ring
      rw [h3] at h2
      linarith
    refine ⟨⟨hγmin, hb, hs.le, hsq⟩, ?_⟩
    have h3 : (450 * L) ^ 2 ≤ (t * γ) ^ 2 := by
      have h4 : 1 * γ ≤ 96 * (γ * μ) * (t : ℝ) ^ 2 * γ := mul_le_mul_of_nonneg_right hT.le hγ.le
      have h5 : 21000000 * L ^ 2 * μ ≤ 96 * (t * γ) ^ 2 * μ := by linarith
      have h6 : 21000000 * L ^ 2 ≤ 96 * (t * γ) ^ 2 := le_of_mul_le_mul_right h5 h0
      linarith [sq_nonneg L]
    exact le_of_sq_le_sq h3 (by positivity)

end Tuning.Const
