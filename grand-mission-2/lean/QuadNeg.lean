import Quad

/-! Negative momentum: heavy ball from rest on two quadratics, one of which always stays far from zero. -/

namespace Tuning

lemma q_formula {β g r S : ℝ} (h1 : r - S = 1 + β - g) (h2 : r * S = -β) (t : ℕ) :
    (r + S) * q β g t = (1 + S) * r ^ t - (-S) ^ t * (1 - r) := by
  have : ∀ t, (r + S) * q β g t = (1 + S) * r ^ t - (-S) ^ t * (1 - r) ∧
      (r + S) * q β g (t + 1) = (1 + S) * r ^ (t + 1) - (-S) ^ (t + 1) * (1 - r) := by
    intro t
    induction t with
    | zero => constructor <;> simp [q] <;> ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show (r + S) * q β g (n + 2) = _
      rw [q_two, ← h1]
      have hb : β = -(r * S) := by linarith
      calc (r + S) * ((r - S) * q β g (n + 1) - β * q β g n)
          = (r - S) * ((r + S) * q β g (n + 1)) - β * ((r + S) * q β g n) := by ring
        _ = _ := by rw [ih.1, ih.2, hb]; ring
  exact (this t).1

lemma neg_roots {B g ε : ℝ} (hB : 0 < B) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100) (hg : -(ε * (1 + B)) ≤ g) (hg' : g ≤ ε) :
    ∃ r S : ℝ, 0 < r ∧ 0 < S ∧ r * S = B ∧ r - S = 1 + -B - g ∧ g = (1 - r) * (1 + S) ∧ |1 - r| ≤ 2 * ε := by
  obtain ⟨r, s, h1, h2, h3, h4⟩ := real_roots (a := 1 + -B - g) (b := -B) (z := 0) (by nlinarith)
  have hr : 0 < r := by
    rcases h4.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h2; linarith
  have hs : s < 0 := by
    rcases h3.lt_or_eq with h | h
    · exact h
    · rw [h, mul_zero] at h2; linarith
  have e : g = (1 - r) * (1 + -s) := by linear_combination h1 - h2
  refine ⟨r, -s, hr, by linarith, by linarith, by linarith, e, ?_⟩
  rcases le_or_lt 0 g with h | h
  · have h5 : 0 ≤ 1 - r := by
      by_contra hh
      push_neg at hh
      have := mul_neg_of_neg_of_pos hh (by linarith : 0 < 1 + -s)
      linarith
    rw [abs_of_nonneg h5]
    nlinarith
  · have h5 : 1 - r < 0 := by
      by_contra hh
      push_neg at hh
      have := mul_nonneg hh (by linarith : 0 ≤ 1 + -s)
      linarith
    rw [abs_of_neg h5]
    have h6 : (r - 1) * (r + B) = -g * r := by rw [e]; linear_combination (r - 1) * h2
    have h7 : -g * r ≤ ε * (1 + B) * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
    have h8 : (r - 1) * (1 + B) ≤ (r - 1) * (r + B) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h9 : (r - 1) * (1 + B) ≤ ε * r * (1 + B) := by linarith
    have h10 : r - 1 ≤ ε * r := le_of_mul_le_mul_right h9 (by linarith)
    nlinarith

/-- With `|1-r| ≤ η` and `t η ≤ 1/16`, the power `r^t` is between `7/8` and `8/7`. -/
lemma near_one_pow {r η : ℝ} (hr : 0 < r) (hη : η ≤ 1 / 100) (h : |1 - r| ≤ η) {t : ℕ} (ht : t * η ≤ 1 / 16) :
    7 / 8 ≤ r ^ t ∧ r ^ t ≤ 8 / 7 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hη0 : 0 ≤ η := (abs_nonneg _).trans h
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have low : ∀ x : ℝ, -η ≤ x → 7 / 8 ≤ (1 + x) ^ t := by
    intro x hx
    have := one_add_mul_le_pow (by linarith : -2 ≤ x) t
    nlinarith [mul_le_mul_of_nonneg_left hx ht0]
  constructor
  · have := low (r - 1) (by linarith)
    rwa [show 1 + (r - 1) = r by ring] at this
  · have h3 : -η ≤ r⁻¹ - 1 := by
      have h4 : (1 - η) * r ≤ 1 := by nlinarith
      have h5 : 1 - η ≤ r⁻¹ := by rw [← one_div, le_div_iff₀ hr]; exact h4
      linarith
    have h6 := low (r⁻¹ - 1) h3
    rw [show 1 + (r⁻¹ - 1) = r⁻¹ by ring, inv_pow] at h6
    have h7 : 0 < r ^ t := pow_pos hr t
    have h8 : (r ^ t)⁻¹ * r ^ t = 1 := inv_mul_cancel₀ h7.ne'
    nlinarith

set_option maxHeartbeats 1000000 in
lemma q_neg_pair {B g ε : ℝ} (hB : 0 < B) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 3200) (hg : -(ε * (1 + B)) ≤ g) (hg' : g ≤ ε)
    {t : ℕ} (ht : t * (32 * ε) ≤ 1 / 16) : 1 / 4 ≤ |q (-B) g t| ∨ 1 / 4 ≤ |q (-B) (16 * g) t| := by
  obtain ⟨r, S, r0, S0, rS, rs, e, hr⟩ := neg_roots hB hε0 (by linarith) hg hg'
  obtain ⟨r', S', r0', S0', rS', rs', e', hr'⟩ := neg_roots (g := 16 * g) (ε := 16 * ε) hB (by linarith) (by linarith)
    (by linarith) (by linarith)
  set η := 32 * ε with hη
  clear_value η
  have hη1 : η ≤ 1 / 100 := by linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hrη : |1 - r| ≤ η := by linarith
  have hrη' : |1 - r'| ≤ η := by linarith
  obtain ⟨p1, p2⟩ := near_one_pow r0 hη1 hrη ht
  obtain ⟨p1', p2'⟩ := near_one_pow r0' hη1 hrη' ht
  obtain ⟨a1, a2⟩ := abs_le.1 hrη
  obtain ⟨a1', a2'⟩ := abs_le.1 hrη'
  -- the oscillating amplitudes
  set D := |g| * S ^ t / (1 + S) ^ 2 with hD
  set D' := |16 * g| * S' ^ t / (1 + S') ^ 2 with hD'
  clear_value D D'
  have hSS : S' * r' = S * r := by linarith
  have hD8 : 8 * D ≤ D' := by
    have c1 : 7 / 8 * S ^ t ≤ S' ^ t * (8 / 7) := by
      have h1 : S' ^ t * r' ^ t = S ^ t * r ^ t := by rw [← mul_pow, ← mul_pow, hSS]
      have h2 : S ^ t * (7 / 8) ≤ S ^ t * r ^ t := mul_le_mul_of_nonneg_left p1 (by positivity)
      have h3 : S' ^ t * r' ^ t ≤ S' ^ t * (8 / 7) := mul_le_mul_of_nonneg_left p2' (by positivity)
      linarith
    have c2 : 1 + S' ≤ 1.03 * (1 + S) := by
      have h1 : S' * (99 / 100) ≤ S' * r' := mul_le_mul_of_nonneg_left (by linarith) S0'.le
      have h2 : S * r ≤ S * (101 / 100) := mul_le_mul_of_nonneg_left (by linarith) S0.le
      linarith
    have c3 : (1 + S') ^ 2 ≤ 1.0609 * (1 + S) ^ 2 := by
      have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + S') c2 2
      nlinarith
    rw [hD, hD', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hg0 := abs_nonneg g
    have hSt : 0 ≤ S ^ t := by positivity
    have hS2 : 0 ≤ (1 + S) ^ 2 := by positivity
    calc 8 * (|g| * S ^ t) * (1 + S') ^ 2 ≤ 8 * (|g| * S ^ t) * (1.0609 * (1 + S) ^ 2) :=
          mul_le_mul_of_nonneg_left c3 (by positivity)
      _ = (8 * 1.0609 * |g| * (1 + S) ^ 2) * S ^ t := by ring
      _ ≤ (8 * 1.0609 * |g| * (1 + S) ^ 2) * (S' ^ t * (64 / 49)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 8 * 1.0609 * (64 / 49) * (|g| * (1 + S) ^ 2 * S' ^ t) := by ring
      _ ≤ 16 * (|g| * (1 + S) ^ 2 * S' ^ t) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 16 * |g| * S' ^ t * (1 + S) ^ 2 := by ring
  -- the value of `q` up to the sign of the oscillation
  have val : ∀ {g r S : ℝ}, 0 < r → 0 < S → r * S = B → r - S = 1 + -B - g → g = (1 - r) * (1 + S) → |1 - r| ≤ η →
      ∃ x, |x| = |g| * S ^ t / (1 + S) ^ 2 ∧ |r ^ t + x| ≤ 1.01 * |q (-B) g t| := by
    intro g r S r0 S0 rS rs e hr
    refine ⟨-((-S) ^ t * (1 - r) / (1 + S)), ?_, ?_⟩
    · rw [abs_neg, abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos S0, abs_of_pos (by linarith : 0 < 1 + S), e, abs_mul,
        abs_of_pos (by linarith : 0 < 1 + S)]
      field_simp; ring
    · have h1 := q_formula (β := -B) (g := g) rs (by linarith) t
      have h2 : r ^ t + -((-S) ^ t * (1 - r) / (1 + S)) = (r + S) / (1 + S) * q (-B) g t := by
        field_simp; linarith
      rw [h2, abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [abs_of_pos (by positivity), div_le_iff₀ (by linarith)]
      have := (abs_le.1 hr).1
      nlinarith
  obtain ⟨x, hx1, hx2⟩ := val r0 S0 rS rs e hrη
  obtain ⟨x', hx1', hx2'⟩ := val r0' S0' rS' rs' e' hrη'
  rw [← hD] at hx1
  rw [← hD'] at hx1'
  rcases le_or_lt D (1 / 2) with h | h
  · left
    have h1 := abs_sub_abs_le_abs_sub (r ^ t) (-x)
    rw [abs_neg, sub_neg_eq_add, abs_of_nonneg (by positivity : 0 ≤ r ^ t)] at h1
    linarith
  · right
    have h1 := abs_sub_abs_le_abs_sub x' (-r' ^ t)
    rw [abs_neg, sub_neg_eq_add, abs_of_nonneg (by positivity : 0 ≤ r' ^ t), add_comm] at h1
    linarith

end Tuning
