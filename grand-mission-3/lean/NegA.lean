import Quad

/-! Settings that need no computation: negative momentum, momentum far above one, negative or huge steps, and slow real modes. -/

namespace Tuning

lemma q_formula' {B g r S : ℝ} (h1 : r - S = 1 + -B - g) (h2 : r * S = B) (t : ℕ) :
    (r + S) * q (-B) g t = (1 + S) * r ^ t - (-S) ^ t * (1 - r) := by
  have : ∀ t, (r + S) * q (-B) g t = (1 + S) * r ^ t - (-S) ^ t * (1 - r) ∧
      (r + S) * q (-B) g (t + 1) = (1 + S) * r ^ (t + 1) - (-S) ^ (t + 1) * (1 - r) := by
    intro t
    induction t with
    | zero => constructor <;> simp [q] <;> ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show (r + S) * q (-B) g (n + 2) = _
      rw [q_two, ← h1]
      calc (r + S) * ((r - S) * q (-B) g (n + 1) - -B * q (-B) g n)
          = (r - S) * ((r + S) * q (-B) g (n + 1)) + B * ((r + S) * q (-B) g n) := by ring
        _ = _ := by rw [ih.1, ih.2, ← h2]; ring
  exact (this t).1

/-- the two real modes for momentum `-B` -/
lemma roots_neg {B g : ℝ} (hB : 0 < B) :
    ∃ r S : ℝ, 0 < r ∧ 0 < S ∧ r * S = B ∧ r - S = 1 + -B - g ∧ g = (1 - r) * (1 + S) := by
  set a := 1 + -B - g with ha
  have h1 : |a| < √(a ^ 2 + 4 * B) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have h2 := Real.sq_sqrt (show 0 ≤ a ^ 2 + 4 * B by positivity)
  obtain ⟨h3, h4⟩ := abs_lt.1 h1
  have e1 : (a + √(a ^ 2 + 4 * B)) / 2 * ((√(a ^ 2 + 4 * B) - a) / 2) = B := by nlinarith
  have e2 : (a + √(a ^ 2 + 4 * B)) / 2 - (√(a ^ 2 + 4 * B) - a) / 2 = 1 + -B - g := by rw [← ha]; ring
  refine ⟨(a + √(a ^ 2 + 4 * B)) / 2, (√(a ^ 2 + 4 * B) - a) / 2, by linarith, by linarith, e1, e2, ?_⟩
  have e3 : ∀ x y : ℝ, (1 - x) * (1 + y) = 1 - (x - y) - x * y := by intro x y; ring
  rw [e3, e1, e2]; ring

lemma bern {u : ℝ} (hu : u ≤ 2) (n : ℕ) : 1 - n * u ≤ (1 - u) ^ n := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith) n
  calc 1 - n * u = 1 + n * -u := by ring
    _ ≤ (1 + -u) ^ n := this
    _ = _ := by ring

/-- momentum in `(-1, 0]`, small step: a slow mode -/
lemma q_neg_small {B g : ℝ} (hB : 0 < B) (hB1 : B ≤ 1) (hg : -(1 / 500) ≤ g) (hg1 : g ≤ 1 / 500) {n : ℕ} (hn0 : 1 ≤ n) (hn : n ≤ 301) :
    1 / 3 ≤ q (-B) g n := by
  obtain ⟨r, S, r0, S0, rS, rs, e⟩ := roots_neg (g := g) hB
  have F := q_formula' rs rS n
  have hnR : (n : ℝ) ≤ 301 := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hpos : 0 < r + S := by linarith
  suffices h : (r + S) * (1 / 3) ≤ (r + S) * q (-B) g n from le_of_mul_le_mul_left h hpos
  rw [F]
  have hsgn : |(-S) ^ n * (1 - r)| = S ^ n * |1 - r| := by rw [abs_mul, abs_pow, abs_neg, abs_of_pos S0]
  have hle := le_abs_self ((-S) ^ n * (1 - r))
  rw [hsgn] at hle
  rcases le_or_lt 0 g with h | h
  · have u0 : 0 ≤ 1 - r := by
      by_contra hh; push_neg at hh
      have := mul_neg_of_neg_of_pos hh (by linarith : 0 < 1 + S); linarith
    have u1 : 1 - r ≤ 1 / 500 := by nlinarith
    rw [abs_of_nonneg u0] at hle
    have p1 : 1 - n * (1 - r) ≤ r ^ n := by have := bern (u := 1 - r) (by linarith) n; simpa using this
    have p2 : (n : ℝ) * (1 - r) ≤ 301 / 500 := by nlinarith
    have p3 : (n : ℝ) * (1 - r) * (1 + S) ≤ 301 / 500 := by
      have : (n : ℝ) * (1 - r) * (1 + S) = n * g := by rw [e]; ring
      rw [this]; nlinarith
    have p4 : S ^ n * r ^ n ≤ 1 := by rw [← mul_pow, mul_comm S r, rS]; exact pow_le_one₀ hB.le hB1
    have p5 : S ^ n ≤ 3 := by
      have hS : 0 ≤ S ^ n := by positivity
      nlinarith
    have p6 : S ^ n * (1 - r) ≤ 3 * (1 / 500) := mul_le_mul p5 u1 u0 (by norm_num)
    have p7 := mul_le_mul_of_nonneg_left p1 (by linarith : 0 ≤ 1 + S)
    nlinarith
  · have u0 : 0 < r - 1 := by
      by_contra hh; push_neg at hh
      have := mul_nonneg (by linarith : 0 ≤ 1 - r) (by linarith : 0 ≤ 1 + S); linarith
    have u1 : r - 1 ≤ 1 / 500 := by nlinarith
    rw [abs_of_neg (by linarith)] at hle
    have S1 : S ≤ 1 := by nlinarith
    have p1 : (1 : ℝ) ≤ r ^ n := one_le_pow₀ (by linarith)
    have p2 : S ^ n ≤ 1 := pow_le_one₀ S0.le S1
    have p3 : S ^ n * -(1 - r) ≤ 1 * (1 / 500) := mul_le_mul p2 (by linarith) (by linarith) (by norm_num)
    have p4 := mul_le_mul_of_nonneg_left p1 (by linarith : 0 ≤ 1 + S)
    linarith

end Tuning
