import Quad

/-! The gate coordinate: after the two pushes the height never comes back near its start. -/

namespace Tuning

set_option maxHeartbeats 1000000 in
lemma gate {β g S e : ℝ} {w : ℕ → ℝ} (g0 : 0 < g) (hg : g ≤ 1 / 10000) (S1 : 7 / 5 ≤ S) (S2 : S ≤ 63 / 20) (β0 : 0 ≤ β)
    (hβ : β ^ 2 ≤ 1 - g) (ha : 1 - β ≤ S / 48) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 10)
    (h0 : w 0 = 1 - g - 2 * g * e) (h1 : w 1 = w 0 + β * (w 0 - 1) - g * w 0 - g * e)
    (rec : ∀ n, w (n + 2) = w (n + 1) + β * (w (n + 1) - w n) - g * w (n + 1)) :
    ∀ n, 1 ≤ n → S * (1 - w n) ≥ 4.06 * g := by
  have β1 : β ≤ 1 := by
    by_contra hh; push_neg at hh; nlinarith
  have ge : 0 ≤ g * e := by positivity
  have ge1 : g * e ≤ g * (1 / 10) := mul_le_mul_of_nonneg_left e1 g0.le
  have w0a : w 0 ≤ 1 := by rw [h0]; linarith
  have w0b : 1 - 1.2 * g ≤ w 0 := by rw [h0]; linarith
  have β2 : 0 ≤ β * (1 - w 0) := mul_nonneg β0 (by linarith)
  have β3 : β * (1 - w 0) ≤ 1 * (1.2 * g) := mul_le_mul β1 (by linarith) (by linarith) (by norm_num)
  have gw0 : 0 ≤ g * w 0 := mul_nonneg g0.le (by linarith)
  have gw1 : g * w 0 ≤ g * 1 := mul_le_mul_of_nonneg_left w0a g0.le
  -- the first stretch
  have A : ∀ n : ℕ, n ≤ 13 → (1 - ((n : ℝ) + 2) ^ 2 * g ≤ w n ∧ -(((n : ℝ) + 2.5) * g) ≤ w (n + 1) - w n ∧ w (n + 1) - w n ≤ 0 ∧ w n ≤ 1) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨by norm_num; linarith, ?_, ?_, w0a⟩ <;> · rw [zero_add, h1]; norm_num; linarith
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
      have hn' : (n : ℝ) ≤ 12 := by exact_mod_cast (by omega : n ≤ 12)
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have j1 : 1 - (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * g ≤ w (n + 1) := by
        have := mul_nonneg n0 g0.le
        push_cast; linarith
      have j2 : 0 ≤ w (n + 1) := by
        have : (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * g ≤ 225 * (1 / 10000) := by
          push_cast
          exact mul_le_mul (by nlinarith) hg g0.le (by norm_num)
        linarith
      have j3 : w (n + 1) ≤ 1 := by linarith
      refine ⟨j1, ?_, ?_, j3⟩
      · rw [show n + 1 + 1 = n + 2 from rfl, rec]
        have a1 : β * -(w (n + 1) - w n) ≤ 1 * (((n : ℝ) + 2.5) * g) := mul_le_mul β1 (by linarith) (by linarith) (by norm_num)
        have a2 : g * w (n + 1) ≤ g * 1 := mul_le_mul_of_nonneg_left j3 g0.le
        push_cast; linarith
      · rw [show n + 1 + 1 = n + 2 from rfl, rec]
        have a1 := mul_nonneg β0 (by linarith : 0 ≤ -(w (n + 1) - w n))
        have a2 := mul_nonneg g0.le j2
        linarith
  have B : ∀ n : ℕ, n ≤ 13 → w (n + 1) ≤ w 1 := by
    intro n
    induction n with
    | zero => intro _; exact le_rfl
    | succ n ih =>
      intro hn
      have := (A (n + 1) (by omega)).2.2.1
      have := ih (by omega)
      linarith
  have C : S * (1 - w 1) ≥ 4.06 * g := by
    have e1' : 1 - w 1 ≥ g * (2 + β - 6 / 5 * g) := by
      rw [h1, h0]
      have k1 : 0 ≤ β * (g * e) := mul_nonneg β0 ge
      have k2 : 0 ≤ g * (g * e) := mul_nonneg g0.le ge
      have k3 : g * (g * e) ≤ g * (g * (1 / 10)) := mul_le_mul_of_nonneg_left ge1 g0.le
      linarith
    have e2 : 4.06 ≤ S * (2 + β - 6 / 5 * g) := by
      have : S * (2.999 - S / 48) ≤ S * (2 + β - 6 / 5 * g) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    have e3 := mul_le_mul_of_nonneg_left e1' (by linarith : 0 ≤ S)
    have e4 := mul_le_mul_of_nonneg_left e2 g0.le
    have e5 : S * (g * (2 + β - 6 / 5 * g)) = g * (S * (2 + β - 6 / 5 * g)) := by ring
    linarith
  -- energy
  have En : ∀ n, (1 - g) * (w (n + 2) - w (n + 1)) ^ 2 + g * w (n + 2) ^ 2 ≤ (1 - g) * (w (n + 1) - w n) ^ 2 + g * w (n + 1) ^ 2 - g ^ 2 * w (n + 1) ^ 2 := by
    intro n
    rw [rec]
    have : 0 ≤ (1 - g - β ^ 2) * (w (n + 1) - w n) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have F : ∀ n : ℕ, n ≤ 12 → (1 - g) * (w (n + 1) - w n) ^ 2 + g * w (n + 1) ^ 2 ≤ g * (1 + 5.29 * g - n * (24 / 25 * g)) := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨-, a2, a3, a4⟩ := A 0 (by omega)
      obtain ⟨b1, -, -, b4⟩ := A 1 (by omega)
      norm_num at a3 b1 ⊢
      have a5 : -(23 / 10 * g) ≤ w 1 - w 0 := by rw [h1]; linarith
      have c1 : (w 1 - w 0) ^ 2 ≤ (23 / 10 * g) ^ 2 := sq_le_sq' a5 (by linarith)
      have c2 : w 1 ^ 2 ≤ 1 := by nlinarith
      have c3 := mul_le_mul_of_nonneg_left c2 g0.le
      have c4 := mul_nonneg g0.le (sq_nonneg (w 1 - w 0))
      linarith
    | succ n ih =>
      intro hn
      have h2 := ih (by omega)
      have h3 := En n
      obtain ⟨a1, -, -, -⟩ := A (n + 1) (by omega)
      have hn' : (n : ℝ) ≤ 12 := by exact_mod_cast (by omega : n ≤ 12)
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have a2 : 49 / 50 ≤ w (n + 1) := by
        have : (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * g ≤ 200 * g := by
          have hn2 : (n : ℝ) ≤ 11 := by exact_mod_cast (by omega : n ≤ 11)
          push_cast
          exact mul_le_mul_of_nonneg_right (by nlinarith) g0.le
        linarith
      have a3 : 24 / 25 ≤ w (n + 1) ^ 2 := by nlinarith
      have a4 := mul_le_mul_of_nonneg_left a3 (sq_nonneg g)
      push_cast
      rw [show n + 1 + 1 = n + 2 from rfl]
      linarith
  have G : ∀ n : ℕ, g * w (n + 13) ^ 2 ≤ g * (1 - 6.2 * g) := by
    have : ∀ n : ℕ, (1 - g) * (w (n + 13) - w (n + 12)) ^ 2 + g * w (n + 13) ^ 2 ≤ g * (1 - 6.2 * g) := by
      intro n
      induction n with
      | zero =>
        have := F 12 le_rfl
        norm_num at this ⊢
        linarith [sq_nonneg g]
      | succ n ih =>
        have := En (n + 12)
        rw [show n + 1 + 13 = n + 12 + 2 by omega, show n + 1 + 12 = n + 12 + 1 by omega]
        rw [show n + 13 = n + 12 + 1 by omega] at ih
        have h3 : 0 ≤ g ^ 2 * w (n + 12 + 1) ^ 2 := by positivity
        linarith
    intro n
    have h2 := this n
    have h3 : 0 ≤ (1 - g) * (w (n + 13) - w (n + 12)) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  intro n hn
  rcases le_or_lt n 14 with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := B m (by omega)
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ S)
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    have h2 := le_of_mul_le_mul_left (G m) g0
    have h3 : w (m + 13) ≤ 1 - 3.1 * g := by
      refine le_of_not_lt fun hh => ?_
      have k1 : (1 - 3.1 * g) ^ 2 < w (m + 13) ^ 2 := pow_lt_pow_left₀ hh (by linarith) two_ne_zero
      have k2 : (1 - 3.1 * g) ^ 2 = 1 - 6.2 * g + 9.61 * g ^ 2 := by ring
      linarith [sq_nonneg g]
    have k3 : S * (3.1 * g) ≤ S * (1 - w (m + 13)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have k4 : 7 / 5 * (3.1 * g) ≤ S * (3.1 * g) := mul_le_mul_of_nonneg_right S1 (by linarith)
    linarith

end Tuning
