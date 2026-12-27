import Taylor

/-! Bounds for the impulse response. -/

namespace Tuning
open Finset

lemma imp_inv (P Q : ℝ) (n : ℕ) : imp P Q (n + 1) ^ 2 - P * imp P Q n * imp P Q (n + 1) + Q * imp P Q n ^ 2 = Q ^ n := by
  induction n with
  | zero => simp [imp]
  | succ n ih => rw [pow_succ Q n, ← ih]; simp only [imp]; ring

/-- complex roots (or a double one) -/
lemma imp_osc {P ρ : ℝ} (hρ : 0 ≤ ρ) (hP : |P| ≤ 2 * ρ) (n : ℕ) : |imp P (ρ ^ 2) n| ≤ n * ρ ^ (n - 1) := by
  induction n with
  | zero => simp [imp]
  | succ n ih =>
    have h1 := imp_inv P (ρ ^ 2) n
    have hP2 := abs_le.1 hP
    have h2 : (imp P (ρ ^ 2) (n + 1) - P / 2 * imp P (ρ ^ 2) n) ^ 2 ≤ (ρ ^ n) ^ 2 := by
      have h3 : 0 ≤ (ρ ^ 2 - P ^ 2 / 4) * imp P (ρ ^ 2) n ^ 2 := by
        apply mul_nonneg _ (sq_nonneg _)
        have : P ^ 2 ≤ (2 * ρ) ^ 2 := sq_le_sq' hP2.1 hP2.2
        nlinarith
      have h4 : (ρ ^ n) ^ 2 = (ρ ^ 2) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [h4, ← h1]; nlinarith
    have h5 := abs_le_of_sq_le_sq h2 (by positivity)
    have h6 : |P / 2 * imp P (ρ ^ 2) n| ≤ ρ * |imp P (ρ ^ 2) n| := by
      rw [abs_mul]; apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [abs_div, abs_two]; linarith
    have h7 : |imp P (ρ ^ 2) (n + 1)| ≤ ρ ^ n + ρ * |imp P (ρ ^ 2) n| := by
      calc _ = |(imp P (ρ ^ 2) (n + 1) - P / 2 * imp P (ρ ^ 2) n) + P / 2 * imp P (ρ ^ 2) n| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add h5 h6)
    refine h7.trans ?_
    rw [Nat.add_sub_cancel]
    push_cast
    cases n with
    | zero => simp [imp]
    | succ k =>
      have h8 := mul_le_mul_of_nonneg_left ih hρ
      rw [Nat.add_sub_cancel] at h8
      have h9 : ρ * (((k + 1 : ℕ) : ℝ) * ρ ^ k) = ((k + 1 : ℕ) : ℝ) * ρ ^ (k + 1) := by ring
      rw [h9] at h8
      linarith

/-- real roots `0 ≤ s ≤ r` -/
lemma imp_real {r s : ℝ} (n : ℕ) : imp (r + s) (r * s) (n + 1) = r * imp (r + s) (r * s) n + s ^ n := by
  induction n with
  | zero => simp [imp]
  | succ n ih =>
    have : imp (r + s) (r * s) (n + 2) = (r + s) * imp (r + s) (r * s) (n + 1) - (r * s) * imp (r + s) (r * s) n := rfl
    rw [this, pow_succ]
    have e : r * imp (r + s) (r * s) n = imp (r + s) (r * s) (n + 1) - s ^ n := by rw [ih]; ring
    have e2 : (r * s) * imp (r + s) (r * s) n = s * (r * imp (r + s) (r * s) n) := by ring
    rw [e2, e]; ring

lemma imp_real_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (n : ℕ) : 0 ≤ imp (r + s) (r * s) n := by
  induction n with
  | zero => simp [imp]
  | succ n ih => rw [imp_real]; positivity

/-- split the two cases -/
lemma roots_cases {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    (∃ ρ, 0 ≤ ρ ∧ Q = ρ ^ 2 ∧ |P| ≤ 2 * ρ) ∨ (∃ r s, 0 ≤ s ∧ s ≤ r ∧ P = r + s ∧ Q = r * s) := by
  by_cases h : P ^ 2 ≤ 4 * Q
  · left
    refine ⟨√Q, Real.sqrt_nonneg _, (Real.sq_sqrt hQ).symm, ?_⟩
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hQ]; linarith
  · right
    push_neg at h
    have h1 := Real.sq_sqrt (show 0 ≤ P ^ 2 - 4 * Q by linarith)
    have h2 := Real.sqrt_nonneg (P ^ 2 - 4 * Q)
    have h3 : √(P ^ 2 - 4 * Q) ≤ P := by
      apply Real.sqrt_le_iff.2 ⟨hP, by linarith⟩
    refine ⟨(P + √(P ^ 2 - 4 * Q)) / 2, (P - √(P ^ 2 - 4 * Q)) / 2, by linarith, by linarith, by ring, ?_⟩
    nlinarith

lemma geom_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) : ∑ i ∈ range n, ρ ^ i ≤ 1 / (1 - ρ) := by
  have h2 := geom_sum_mul ρ n
  rw [le_div_iff₀ (by linarith)]
  have : 0 ≤ ρ ^ n := by positivity
  nlinarith

/-- **damped case** (`P = 1 + β - g`, `Q = β`): the response never exceeds `2/(1-β)`. -/
theorem imp_damped {β g : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (hg : 0 ≤ g) (hg1 : g ≤ 1) (n : ℕ) : |imp (1 + β - g) β n| ≤ 2 / (1 - β) := by
  have key : ∀ ρ, 0 ≤ ρ → ρ ^ 2 ≤ β → 1 / (1 - ρ) ≤ 2 / (1 - β) := by
    intro ρ h2 h3
    have h4 : ρ < 1 := by nlinarith
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  rcases roots_cases (P := 1 + β - g) (Q := β) (by linarith) h0 with ⟨ρ, h2, h3, h4⟩ | ⟨r, s, h2, h3, h4, h5⟩
  · have h5 : ρ < 1 := by nlinarith
    refine le_trans ?_ (key ρ h2 h3.symm.le)
    have h6 := imp_osc h2 h4 n
    rw [← h3] at h6
    refine h6.trans (le_trans ?_ (geom_le h2 h5 n))
    calc (n : ℝ) * ρ ^ (n - 1) = ∑ _i ∈ range n, ρ ^ (n - 1) := by simp
      _ ≤ _ := sum_le_sum fun i hi => pow_le_pow_of_le_one h2 h5.le (by have := mem_range.1 hi; omega)
  · have hr : r ≤ 1 := by
      by_contra hr
      push_neg at hr
      have : (1 - r) * (1 - s) = g := by nlinarith
      by_cases hs : s ≤ 1
      · nlinarith
      · push_neg at hs; nlinarith
    have hs1 : s < 1 := by
      by_contra hs
      push_neg at hs
      nlinarith
    refine le_trans ?_ (key s h2 (by nlinarith))
    rw [h4, h5, abs_of_nonneg (imp_real_nonneg (h2.trans h3) h2 n)]
    refine le_trans ?_ (geom_le h2 hs1 n)
    clear key
    induction n with
    | zero => simp [imp]
    | succ n ih =>
      rw [imp_real, sum_range_succ]
      have := imp_real_nonneg (h2.trans h3) h2 n
      nlinarith

/-- **general case**: if both roots lie in the disc of radius `r`, then `|imp n| ≤ n r^(n-1)`. -/
theorem imp_growth {P Q R : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (h1 : Q ≤ R ^ 2) (h2 : P ≤ 2 * R) (h3 : 0 ≤ R ^ 2 - P * R + Q) (n : ℕ) :
    |imp P Q n| ≤ n * R ^ (n - 1) := by
  rcases roots_cases hP hQ with ⟨ρ, h4, h5, h6⟩ | ⟨r, s, h4, h5, h6, h7⟩
  · have h7 : ρ ≤ R := by rw [h5] at h1; exact abs_le_of_sq_le_sq' h1 hR |>.2
    rw [h5]
    refine (imp_osc h4 h6 n).trans ?_
    gcongr
  · have h8 : r ≤ R := by
      by_contra h
      push_neg at h
      have h9 : R ^ 2 - P * R + Q = (R - r) * (R - s) := by rw [h6, h7]; ring
      rw [h9] at h3
      have : R ≤ s := by nlinarith
      linarith
    rw [h6, h7, abs_of_nonneg (imp_real_nonneg (h4.trans h5) h4 n)]
    induction n with
    | zero => simp [imp]
    | succ n ih =>
      rw [imp_real, Nat.add_sub_cancel]
      have h9 := imp_real_nonneg (h4.trans h5) h4 n
      have h10 : s ^ n ≤ R ^ n := pow_le_pow_left₀ h4 (h5.trans h8) n
      cases n with
      | zero => simp [imp]
      | succ k =>
        rw [Nat.add_sub_cancel] at ih
        have h11 : r * imp (r + s) (r * s) (k + 1) ≤ R * (((k + 1 : ℕ) : ℝ) * R ^ k) := mul_le_mul h8 ih h9 hR
        have h12 : R * (((k + 1 : ℕ) : ℝ) * R ^ k) = ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) := by ring
        rw [h12] at h11
        push_cast at h11 ⊢
        linarith

end Tuning
