import Tower.Piece

/-! The sizes `K = 4, 6, 8, 12, 16, 24, …`: their windows of step sizes overlap. -/

namespace Tuning
open Real

/-- `4, 6, 8, 12, 16, 24, …` -/
def Ks (i : ℕ) : ℕ := if i % 2 = 0 then 4 * 2 ^ (i / 2) else 6 * 2 ^ (i / 2)

lemma Ks_ge (i : ℕ) : 4 ≤ Ks i := by
  have := Nat.one_le_two_pow (n := i / 2)
  unfold Ks; split_ifs <;> omega

lemma Ks_even (j : ℕ) : Ks (2 * j) = 4 * 2 ^ j := by
  have h1 : 2 * j % 2 = 0 := by omega
  have h2 : 2 * j / 2 = j := by omega
  simp [Ks, h1, h2]

lemma Ks_odd (j : ℕ) : Ks (2 * j + 1) = 6 * 2 ^ j := by
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp [Ks, h1, h2]

/-- consecutive sizes: the radius constant grows by a factor at most `9/4` -/
lemma RR_step (i : ℕ) : RR (Ks (i + 1)) ≤ 9 / 4 * RR (Ks i) := by
  have hp := pi_pos
  have hp4 := pi_le_four
  -- `sin` of the smaller angle is at least `2/3` of the larger
  have key : 2 / 3 * sin (π / Ks i) ≤ sin (π / Ks (i + 1)) := by
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [Ks_odd, Ks_even]
      set x := π / (12 * 2 ^ j) with hx
      have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have x0 : 0 < x := by positivity
      have x1 : x ≤ π / 12 := div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith)
      have e1 : π / ((4 * 2 ^ j : ℕ) : ℝ) = 3 * x := by rw [hx]; push_cast; field_simp; ring
      have e2 : π / ((6 * 2 ^ j : ℕ) : ℝ) = 2 * x := by rw [hx]; push_cast; field_simp; ring
      rw [e1, e2, sin_three_mul, sin_two_mul]
      have s0 : 0 < sin x := sin_pos_of_pos_of_lt_pi x0 (by linarith)
      have c0 : 0 ≤ cos x := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
      have c1 := cos_le_one x
      have hsc := sin_sq_add_cos_sq x
      have : 2 / 3 * (3 - 4 * sin x ^ 2) ≤ 2 * cos x := by nlinarith
      have := mul_le_mul_of_nonneg_left this s0.le
      linarith
    · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, Ks_odd, Ks_even]
      set x := π / (24 * 2 ^ j) with hx
      have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have x0 : 0 < x := by positivity
      have x1 : x ≤ π / 24 := div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith)
      have e1 : π / ((6 * 2 ^ j : ℕ) : ℝ) = 4 * x := by rw [hx]; push_cast; field_simp; ring
      have e2 : π / ((4 * 2 ^ (j + 1) : ℕ) : ℝ) = 3 * x := by rw [hx]; push_cast; field_simp; ring
      rw [e1, e2, sin_three_mul, show 4 * x = 2 * (2 * x) by ring, sin_two_mul, sin_two_mul, cos_two_mul]
      have s0 : 0 < sin x := sin_pos_of_pos_of_lt_pi x0 (by linarith)
      have hsc := sin_sq_add_cos_sq x
      have sx : sin x ≤ x := (sin_lt x0).le
      have c0 : 0 ≤ cos x := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
      have c1 := cos_le_one x
      have x2 : x ≤ 1 / 6 := by linarith
      have s2 : sin x ^ 2 ≤ 1 / 36 := by nlinarith
      have : 2 / 3 * (4 * cos x * (2 * cos x ^ 2 - 1)) ≤ 3 - 4 * sin x ^ 2 := by
        have h5 : 2 * cos x ^ 2 - 1 ≤ 1 := by nlinarith
        have h6 : 0 ≤ 2 * cos x ^ 2 - 1 := by nlinarith
        have h7 : cos x * (2 * cos x ^ 2 - 1) ≤ 1 * 1 := mul_le_mul c1 h5 h6 (by norm_num)
        linarith
      have := mul_le_mul_of_nonneg_left this s0.le
      linarith
  have s1 := (RR_facts (Ks_ge i)).1
  have s2 := (RR_facts (Ks_ge (i + 1))).1
  rw [RR, RR, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := pow_le_pow_left₀ (by positivity) key 2
  linarith

/-- the radius constants are unbounded: `2^j ≤ 4 R` at size `4·2^j` -/
lemma RR_large (j : ℕ) : (2 : ℝ) ^ j ≤ RR (Ks (2 * j)) * 4 := by
  rw [Ks_even]
  have hp := pi_pos
  have hp4 := pi_le_four
  have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h4 : 4 ≤ 4 * 2 ^ j := by have := Nat.one_le_two_pow (n := j); omega
  obtain ⟨s0, s2, -, hR⟩ := RR_facts h4
  have sx : sin (π / ((4 * 2 ^ j : ℕ) : ℝ)) ≤ 1 / 2 ^ j := by
    refine (sin_le (by positivity)).trans ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have sq : sin (π / ((4 * 2 ^ j : ℕ) : ℝ)) ^ 2 ≤ 1 / 2 ^ j := by
    have h5 : 1 / (2 : ℝ) ^ j ≤ 1 := by rw [div_le_one (by positivity)]; exact h2
    nlinarith
  have hR0 : 0 < RR (4 * 2 ^ j) := by rw [RR]; positivity
  have h6 : 1 ≤ RR (4 * 2 ^ j) * 4 * (1 / 2 ^ j) := by
    have := mul_le_mul_of_nonneg_left sq (show 0 ≤ RR (4 * 2 ^ j) * 4 by positivity)
    linarith
  rw [mul_one_div, le_div_iff₀ (by positivity)] at h6
  linarith

/-- every step size in the range is served by one of the sizes -/
lemma window {μ γ : ℝ} (h0 : 0 < μ) (hμ : μ ≤ 1 / 100000) (h1 : 39900 * μ ≤ γ) (h2 : γ ≤ 4) {m : ℕ} (hm : 1 ≤ 2 ^ m * μ) :
    ∃ i ≤ 2 * m, 7 / 5 ≤ γ * (1 - μ) * RR (Ks i) ∧ γ * (1 - μ) * RR (Ks i) ≤ 63 / 20 := by
  classical
  have hs : 0 < γ * (1 - μ) := mul_pos (by linarith) (by linarith)
  have hex : ∃ i, 7 / 5 ≤ γ * (1 - μ) * RR (Ks i) := by
    refine ⟨2 * m, ?_⟩
    have h3 := RR_large m
    have h4 : 0 < (2 : ℝ) ^ m := by positivity
    have h5 : 39900 * μ * (1 - μ) ≤ γ * (1 - μ) := mul_le_mul_of_nonneg_right h1 (by linarith)
    have h6 : 39900 * μ * (1 - μ) * (2 ^ m / 4) ≤ γ * (1 - μ) * RR (Ks (2 * m)) := mul_le_mul h5 (by linarith) (by positivity) hs.le
    have h7 : 39900 * μ * (1 - μ) * (2 ^ m / 4) = 9975 * (1 - μ) * (2 ^ m * μ) := by ring
    rw [h7] at h6
    have := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 9975 * (1 - μ))
    linarith
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · apply Nat.find_min'
    have h3 := RR_large m
    have h5 : 39900 * μ * (1 - μ) ≤ γ * (1 - μ) := mul_le_mul_of_nonneg_right h1 (by linarith)
    have h6 : 39900 * μ * (1 - μ) * (2 ^ m / 4) ≤ γ * (1 - μ) * RR (Ks (2 * m)) := mul_le_mul h5 (by linarith) (by positivity) hs.le
    have h7 : 39900 * μ * (1 - μ) * (2 ^ m / 4) = 9975 * (1 - μ) * (2 ^ m * μ) := by ring
    rw [h7] at h6
    have := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 9975 * (1 - μ))
    linarith
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]
      have : RR (Ks 0) = 1 / 2 := by
        have : Ks 0 = 4 := rfl
        rw [this, RR]; push_cast
        rw [sin_pi_div_four, div_pow, sq_sqrt (by norm_num)]; norm_num
      rw [this]; nlinarith
    · obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨Nat.find hex - 1, by omega⟩
      have h3 := Nat.find_min hex (show i < Nat.find hex by omega)
      push_neg at h3
      rw [hi]
      have := mul_le_mul_of_nonneg_left (RR_step i) hs.le
      linarith

end Tuning
