import NegA

namespace Tuning

set_option maxHeartbeats 1000000 in
/-- momentum below `-1`, negative small step -/
lemma q_neg_neg {B h : ℝ} (hB : 1 < B) (hh : 0 < h) (hh1 : h ≤ B / 500) {n : ℕ} (hn0 : 1 ≤ n) :
    1 / 20 ≤ |q (-B) (-h) n| ∨ 1 / 15 ≤ |q (-B) (7 / 4 * -h) n| ∨ 1 / 4 ≤ |q (-B) (16 * -h) n| := by
  have hB0 : 0 < B := by linarith
  -- one curvature: `|q| ≥ |1 - R|` or no cancellation at all
  have one : ∀ l : ℝ, 0 < l → ∃ r S R : ℝ, 1 < r ∧ 0 < S ∧ r * S = B ∧ r - S = 1 - B + l * h ∧ (r - 1) * (1 + S) = l * h ∧
      R = l * h * B ^ n / (r ^ n) ^ 2 / (1 + S) ^ 2 ∧ (Even n → 1 ≤ |q (-B) (l * -h) n|) ∧ |1 - R| ≤ max |q (-B) (l * -h) n| (if Even n then |1 - R| else 0) := by
    intro l hl
    obtain ⟨r, S, r0, S0, rS, rs, e⟩ := roots_neg (g := l * -h) hB0
    have hlh : 0 < l * h := mul_pos hl hh
    have r1 : 1 < r := by
      by_contra hc; push_neg at hc
      have := mul_nonneg (by linarith : 0 ≤ 1 - r) (by linarith : 0 ≤ 1 + S); linarith
    have F := q_formula' rs rS n
    have rn : 0 < r ^ n := by positivity
    have e2 : (r - 1) * (1 + S) = l * h := by linarith
    refine ⟨r, S, l * h * B ^ n / (r ^ n) ^ 2 / (1 + S) ^ 2, r1, S0, rS, by linarith, e2, rfl, ?_, ?_⟩
    · intro hev
      rw [hev.neg_pow] at F
      have h1 : (r + S) * 1 ≤ (r + S) * q (-B) (l * -h) n := by
        rw [F]
        have h2 : r ≤ r ^ n := le_self_pow₀ r1.le (by omega)
        have h3 : 0 ≤ S ^ n * (r - 1) := mul_nonneg (by positivity) (by linarith)
        nlinarith
      exact (le_of_mul_le_mul_left h1 (by linarith)).trans (le_abs_self _)
    · by_cases hev : Even n
      · rw [if_pos hev]; exact le_max_right _ _
      · refine le_trans ?_ (le_max_left _ _)
        rw [Nat.not_even_iff_odd] at hev
        rw [hev.neg_pow] at F
        have h4 : S ^ n * (r - 1) = (1 + S) * r ^ n * (l * h * B ^ n / (r ^ n) ^ 2 / (1 + S) ^ 2) := by
          have : B ^ n = r ^ n * S ^ n := by rw [← rS, mul_pow]
          rw [this, ← e2]; field_simp; ring
        have h5 : (r + S) * q (-B) (l * -h) n = (1 + S) * r ^ n * (1 - l * h * B ^ n / (r ^ n) ^ 2 / (1 + S) ^ 2) := by
          linear_combination F - h4
        have h6 : r + S ≤ (1 + S) * r ^ n := by
          have h2 : r ≤ r ^ n := le_self_pow₀ r1.le (by omega)
          nlinarith
        have h7 : (r + S) * |1 - l * h * B ^ n / (r ^ n) ^ 2 / (1 + S) ^ 2| ≤ (r + S) * |q (-B) (l * -h) n| := by
          have h8 := congrArg abs h5
          rw [abs_mul, abs_mul, abs_of_pos (show 0 < r + S by linarith), abs_of_pos (show 0 < (1 + S) * r ^ n by positivity)] at h8
          rw [h8]; exact mul_le_mul_of_nonneg_right h6 (abs_nonneg _)
        exact le_of_mul_le_mul_left h7 (by linarith)
  by_contra hcon
  push_neg at hcon
  obtain ⟨c1, c2, c3⟩ := hcon
  obtain ⟨r, S, R, r1, S0, rS, rs, e, eR, a1, a2⟩ := one 1 one_pos
  obtain ⟨r', S', R', r1', S0', rS', rs', e', eR', _, a2'⟩ := one (7 / 4) (by norm_num)
  obtain ⟨p, T, Q, p1, T0, pT, pt, ep, eQ, _, a3⟩ := one 16 (by norm_num)
  have one_h : (1 : ℝ) * -h = -h := one_mul _
  rw [one_h] at a1 a2
  have hod : ¬ Even n := fun hev => by have := a1 hev; linarith
  rw [if_neg hod, max_eq_left (abs_nonneg _)] at a2 a2' a3
  have hR := abs_lt.1 (a2.trans_lt c1)
  have hR' := abs_lt.1 (a2'.trans_lt c2)
  have hQ := abs_lt.1 (a3.trans_lt c3)
  -- the faster modes
  have gap : ∀ {l r₁ S₁ : ℝ}, 1 < l → 0 < r₁ → 0 < S₁ → r₁ * S₁ = B → r₁ - S₁ = 1 - B + l * h → r < r₁ ∧ (r₁ - r) * (r * r₁ + B) = (l - 1) * h * (r * r₁) := by
    intro l r₁ S₁ hl hr hS h1 h2
    have h3 : (r₁ - r) * (r * r₁ + B) = (l - 1) * h * (r * r₁) := by
      have h4 : S = B / r := by rw [← rS]; field_simp
      have h5 : S₁ = B / r₁ := by rw [← h1]; field_simp
      have h6 : (r₁ - r) + (S - S₁) = (l - 1) * h := by linarith
      rw [h4, h5] at h6
      have h7 : B / r - B / r₁ = B * (r₁ - r) / (r * r₁) := by field_simp; ring
      rw [h7] at h6
      have h8 : 0 < r * r₁ := by positivity
      field_simp at h6
      linarith
    refine ⟨?_, h3⟩
    have : 0 < (r₁ - r) * (r * r₁ + B) := by rw [h3]; have : 0 < l - 1 := by linarith
                                             positivity
    have := (mul_pos_iff_of_pos_right (by positivity : 0 < r * r₁ + B)).1 this
    linarith
  obtain ⟨g1, g2⟩ := gap (by norm_num : (1 : ℝ) < 7 / 4) (by linarith) S0' rS' rs'
  obtain ⟨g3, g4⟩ := gap (by norm_num : (1 : ℝ) < 16) (by linarith) T0 pT pt
  have small : ∀ {l r₁ S₁ : ℝ}, 0 < l → 1 < r₁ → 0 < S₁ → r₁ * S₁ = B → (r₁ - 1) * (1 + S₁) = l * h → r₁ - 1 ≤ l / 500 * r₁ := by
    intro l r₁ S₁ hl hr hS h1 h2
    have h3 : (r₁ - 1) * (r₁ + B) = l * h * r₁ := by rw [← h2, ← h1]; ring
    have h4 : (r₁ - 1) * B ≤ l * (B / 500) * r₁ := by
      calc (r₁ - 1) * B ≤ (r₁ - 1) * (r₁ + B) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = l * h * r₁ := h3
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh1 hl.le) (by linarith)
    have h5 : (r₁ - 1) * B ≤ (l / 500 * r₁) * B := by linarith
    exact le_of_mul_le_mul_right h5 hB0
  have b1 := small (by norm_num) r1' S0' rS' e'
  have b2 := small (by norm_num) p1 T0 pT ep
  have r0 : 0 < r := by linarith
  -- ratios
  obtain ⟨v, hv⟩ : ∃ v, r' = r * (1 + v) := ⟨r' / r - 1, by field_simp⟩
  obtain ⟨w, hw⟩ : ∃ w, p = r * (1 + w) := ⟨p / r - 1, by field_simp⟩
  have v0 : 0 < v := by
    have h1 : 0 < r * v := by rw [hv] at g1; linarith
    exact (mul_pos_iff_of_pos_left r0).1 h1
  have w20 : 20 * v ≤ w := by
    have h1 : 20 * (r' - r) ≤ p - r := by
      have h2 : r' ≤ p := by
        rcases le_or_lt r' p with h5 | h5
        · exact h5
        · exfalso
          have hTS : S' < T := by
            rcases lt_or_le S' T with h3 | h3
            · exact h3
            · exfalso
              have := mul_lt_mul_of_pos_right h5 T0
              have := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ r')
              linarith
          linarith
      -- `x ↦ r x / (r x + B)` is increasing
      have h3 : r * r' * (r * p + B) ≤ r * p * (r * r' + B) := by
        have := mul_le_mul_of_nonneg_left h2 (mul_pos r0 hB0).le
        linarith
      have h4 : (r' - r) * 20 * ((r * r' + B) * (r * p + B)) ≤ (p - r) * ((r * r' + B) * (r * p + B)) := by
        calc (r' - r) * 20 * ((r * r' + B) * (r * p + B)) = 20 * ((r' - r) * (r * r' + B)) * (r * p + B) := by ring
          _ = 15 * h * (r * r' * (r * p + B)) := by rw [g2]; ring
          _ ≤ 15 * h * (r * p * (r * r' + B)) := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = ((p - r) * (r * p + B)) * (r * r' + B) := by rw [g4]; ring
          _ = _ := by ring
      have h5 := le_of_mul_le_mul_right h4 (by positivity)
      linarith
    rw [hv, hw] at h1
    have h2 : r * (20 * v) ≤ r * w := by linarith
    exact le_of_mul_le_mul_left h2 r0
  have v1 : v ≤ 1 / 200 := by
    have h1 : r' ≤ 1.004 := by linarith
    rw [hv] at h1
    have h2 := mul_le_mul_of_nonneg_right r1.le v0.le
    linarith
  have w1 : w ≤ 1 / 28 := by
    have h1 : p ≤ 1.0331 := by linarith
    rw [hw] at h1
    have h2 := mul_le_mul_of_nonneg_right r1.le (by linarith : 0 ≤ w)
    linarith
  -- the ratio for curvature 7/4
  have hBn : 0 < B ^ n := by positivity
  have q1 : 7 / 4 * R ≤ R' * ((1 + v) ^ n) ^ 2 := by
    have hS : S' ≤ S := by
      rcases le_or_lt S' S with h3 | h3
      · exact h3
      · exfalso
        have := mul_lt_mul'' g1 h3 r0.le S0.le
        rw [rS, rS'] at this; exact lt_irrefl _ this
    have h1 : R' * ((1 + v) ^ n) ^ 2 = 7 / 4 * h * B ^ n / (r ^ n) ^ 2 / (1 + S') ^ 2 := by
      rw [eR', hv, mul_pow]; field_simp; ring
    have h2 : 7 / 4 * R = 7 / 4 * h * B ^ n / (r ^ n) ^ 2 / (1 + S) ^ 2 := by rw [eR]; ring
    rw [h1, h2]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have q2 : Q * ((1 + w) ^ n) ^ 2 ≤ 16 * R * (1 + w) ^ 2 := by
    have h0 : (1 + S) ≤ (1 + T) * (1 + w) := by
      have h3 : S = T * (1 + w) := by
        have h4 : r * S = r * (T * (1 + w)) := by rw [rS, ← pT, hw]; ring
        exact mul_left_cancel₀ r0.ne' h4
      rw [h3]; linarith
    have h1 : Q * ((1 + w) ^ n) ^ 2 = 16 * h * B ^ n / (r ^ n) ^ 2 / (1 + T) ^ 2 := by
      rw [eQ, hw, mul_pow]
      have : 0 < 1 + w := by linarith
      field_simp; ring
    have h2 : 16 * R * (1 + w) ^ 2 = 16 * h * B ^ n / (r ^ n) ^ 2 * ((1 + w) ^ 2 / (1 + S) ^ 2) := by rw [eR]; ring
    rw [h1, h2, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by rw [mul_comm]; exact h0) 2
  set X := ((1 + v) ^ n) ^ 2 with hX
  have X0 : 0 < X := by positivity
  have X1 : 31 / 20 < X := by
    rcases lt_or_le (31 / 20) X with hc | hc
    · exact hc
    · exfalso
      have h1 := mul_le_mul_of_nonneg_left hc (by linarith only [hR'.2] : 0 ≤ R')
      linarith only [h1, q1, hR.2, hR'.1]
  have X8 : X ^ 8 ≤ ((1 + w) ^ n) ^ 2 := by
    have h1 : (1 + v) ^ 8 ≤ 1 + w := by
      refine le_trans ?_ (by linarith only [w20] : 1 + 20 * v ≤ 1 + w)
      have h2 : (1 + v) ^ 2 ≤ 1 + 2.1 * v := by nlinarith only [v0, v1]
      have h3 : (1 + v) ^ 4 ≤ 1 + 4.4 * v := by
        calc (1 + v) ^ 4 = ((1 + v) ^ 2) ^ 2 := by ring
          _ ≤ (1 + 2.1 * v) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
          _ ≤ _ := by nlinarith only [v0, v1]
      calc (1 + v) ^ 8 = ((1 + v) ^ 4) ^ 2 := by ring
        _ ≤ (1 + 4.4 * v) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        _ ≤ _ := by nlinarith only [v0, v1]
    calc X ^ 8 = (((1 + v) ^ 8) ^ n) ^ 2 := by rw [hX]; simp only [← pow_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 n) 2
  have X9 : (33 : ℝ) ≤ X ^ 8 := by
    calc (33 : ℝ) ≤ (31 / 20) ^ 8 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) X1.le 8
  have q3 : Q * 33 ≤ Q * ((1 + w) ^ n) ^ 2 := mul_le_mul_of_nonneg_left (X9.trans X8) (by linarith only [hQ.2])
  have w2 : (1 + w) ^ 2 ≤ 1.08 := by nlinarith only [w20, v0, w1]
  have q4 : 16 * R * (1 + w) ^ 2 ≤ 16 * 1.05 * 1.08 := mul_le_mul (by linarith only [hR.1]) w2 (by positivity) (by norm_num)
  linarith only [q2, q3, q4, hQ.2]

end Tuning
