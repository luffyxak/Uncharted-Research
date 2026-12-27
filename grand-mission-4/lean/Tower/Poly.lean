import Tower.Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The regular polygon: vertices, and the normal cone at a vertex. -/

namespace Tuning
open InnerProductSpace Complex

/-- First vertex of the regular `K`-gon after `1`. -/
noncomputable def om (K : ℕ) : ℂ := Complex.exp ((2 * Real.pi / K : ℝ) * Complex.I)

lemma om_pow (K k : ℕ) : om K ^ k = Complex.exp ((2 * Real.pi * k / K : ℝ) * Complex.I) := by
  rw [om, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma om_pow_self {K : ℕ} (hK : K ≠ 0) : om K ^ K = 1 := by
  rw [om_pow]
  have : ((2 * Real.pi * K / K : ℝ) : ℂ) = 2 * Real.pi := by
    have hk : (K : ℝ) ≠ 0 := by exact_mod_cast hK
    rw [mul_div_assoc, div_self hk, mul_one]; push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

lemma norm_om (K : ℕ) : ‖om K‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma norm_om_pow (K t : ℕ) : ‖om K ^ t‖ = 1 := by rw [norm_pow, norm_om, one_pow]

lemma om_ne_one {K : ℕ} (hK : 2 ≤ K) : om K ≠ 1 := by
  intro h
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hpi := Real.pi_pos
  have h1 : Real.cos (2 * Real.pi / K) = 1 := by
    have h2 := congrArg Complex.re h
    rwa [om, Complex.exp_ofReal_mul_I_re, Complex.one_re] at h2
  have h3 : 0 < 2 * Real.pi / K := by positivity
  have h4 : 2 * Real.pi / K < 2 * Real.pi := div_lt_self (by positivity) (by linarith)
  exact h3.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h4).1 h1)

lemma om_mod {K : ℕ} (hK : K ≠ 0) (t : ℕ) : om K ^ t = om K ^ (t % K) := by
  conv_lhs => rw [← Nat.div_add_mod t K, pow_add, pow_mul, om_pow_self hK, one_pow, one_mul]

/-- Trigonometric core: a normal vector `n` inside the cone at the vertex `1`. -/
lemma cone_ineq {K k : ℕ} (hK : 2 ≤ K) (hk : k < K) {n : ℂ}
    (hn : |n.im| * Real.cos (Real.pi / K) ≤ n.re * Real.sin (Real.pi / K)) :
    ⟪n, om K ^ k - 1⟫_ℝ ≤ 0 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hpi := Real.pi_pos
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  set h : ℝ := Real.pi * k / K with hh
  set α : ℝ := Real.pi / K with hα
  have hα0 : 0 < α := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hkK : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
  have h1 : α ≤ h := by
    rw [hh, hα]; gcongr; nlinarith
  have h2 : h ≤ Real.pi - α := by
    have : h = α * k := by rw [hh, hα]; ring
    have h3 : α * K = Real.pi := by rw [hα]; field_simp
    nlinarith
  have hexp : om K ^ k = (Real.cos (2 * h) : ℂ) + (Real.sin (2 * h) : ℂ) * Complex.I := by
    rw [om_pow, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have : 2 * Real.pi * k / K = 2 * h := by rw [hh]; ring
    rw [this]
  have hre : (om K ^ k - 1).re = -2 * Real.sin h ^ 2 := by
    rw [hexp]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq h
    nlinarith
  have him : (om K ^ k - 1).im = 2 * Real.sin h * Real.cos h := by
    rw [hexp]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_im, Real.sin_two_mul]
    ring
  rw [inner_eq, hre, him]
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hsh : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have g1 : 0 ≤ Real.sin (h - α) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have g2 : 0 ≤ Real.sin (h + α) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at g1
  rw [Real.sin_add] at g2
  have g3 : |Real.cos h| * Real.sin α ≤ Real.cos α * Real.sin h := by
    rcases abs_cases (Real.cos h) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith
  have g4 : n.im * Real.cos h ≤ n.re * Real.sin h := by
    have q1 : n.im * Real.cos h ≤ |n.im| * |Real.cos h| := by
      rw [← abs_mul]; exact le_abs_self _
    have q2 : (|n.im| * |Real.cos h|) * Real.sin α ≤ (n.re * Real.sin h) * Real.sin α := by
      calc (|n.im| * |Real.cos h|) * Real.sin α = |n.im| * (|Real.cos h| * Real.sin α) := by ring
        _ ≤ |n.im| * (Real.cos α * Real.sin h) := mul_le_mul_of_nonneg_left g3 (abs_nonneg _)
        _ = (|n.im| * Real.cos α) * Real.sin h := by ring
        _ ≤ (n.re * Real.sin α) * Real.sin h := mul_le_mul_of_nonneg_right hn hsh.le
        _ = (n.re * Real.sin h) * Real.sin α := by ring
    exact q1.trans (le_of_mul_le_mul_right q2 hsα)
  nlinarith

/-- The same at every vertex. -/
lemma cone_rot {K : ℕ} (hK : 2 ≤ K) (t j : ℕ) {n : ℂ}
    (hn : |n.im| * Real.cos (Real.pi / K) ≤ n.re * Real.sin (Real.pi / K)) :
    ⟪n * om K ^ t, om K ^ j⟫_ℝ ≤ ⟪n * om K ^ t, om K ^ t⟫_ℝ := by
  have hK0 : K ≠ 0 := by omega
  have e : om K ^ j = om K ^ ((j + (K - 1) * t) % K) * om K ^ t := by
    rw [← om_mod hK0, ← pow_add]
    have : j + (K - 1) * t + t = j + K * t := by
      obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
      simp; ring
    rw [this, pow_add, pow_mul, om_pow_self hK0, one_pow, mul_one]
  have h1 := cone_ineq hK (Nat.mod_lt (j + (K - 1) * t) (by omega)) hn
  have h2 : ⟪n * om K ^ t, om K ^ t⟫_ℝ = ⟪n, (1 : ℂ)⟫_ℝ := by
    nth_rewrite 2 [← one_mul (om K ^ t)]; exact inner_rot (norm_om_pow K t)
  rw [h2, e, inner_rot (norm_om_pow K t)]
  rw [inner_sub_right] at h1
  linarith

/-- the vertex in half-angle form -/
lemma om_half (K : ℕ) : om K = ⟨1 - 2 * Real.sin (Real.pi / K) ^ 2, 2 * Real.sin (Real.pi / K) * Real.cos (Real.pi / K)⟩ := by
  have : (2 * Real.pi / K : ℝ) = 2 * (Real.pi / K) := by ring
  apply Complex.ext
  · rw [om, Complex.exp_ofReal_mul_I_re, this, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (Real.pi / K); simp only; linarith
  · rw [om, Complex.exp_ofReal_mul_I_im, this, Real.sin_two_mul]

end Tuning
