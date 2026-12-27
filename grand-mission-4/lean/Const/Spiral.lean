import Const.Polygon
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! Growing polygon spirals: the exact orbit `z ρ^t ω^t`, and the inequalities that make its gradients those of a convex function. -/

namespace Tuning.Const
open InnerProductSpace Complex

/-- `1 - cos(2π/K)` can be placed in any window `[0.2048 a, 0.32 a)`, `0 < a ≤ 4.8`. -/
lemma exists_K' {a : ℝ} (h0 : 0 < a) (h4 : a ≤ 4.8) :
    ∃ K : ℕ, 4 ≤ K ∧ 1 - Real.cos (2 * Real.pi / K) < 0.32 * a ∧
      0.2048 * a ≤ 1 - Real.cos (2 * Real.pi / K) := by
  classical
  have hpi := Real.pi_pos
  have hex : ∃ K : ℕ, 4 ≤ K ∧ 1 - Real.cos (2 * Real.pi / K) < 0.32 * a := by
    obtain ⟨n, hn⟩ := exists_nat_gt (4 + 8 * Real.pi ^ 2 / a)
    have hq : 0 < 8 * Real.pi ^ 2 / a := by positivity
    have hn4 : (4 : ℝ) < n := by linarith
    have hn0 : (0 : ℝ) < n := by linarith
    refine ⟨n, by exact_mod_cast hn4.le, ?_⟩
    have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / n)
    have h2 : (2 * Real.pi / n) ^ 2 / 2 < a / 4 := by
      have h3 : 8 * Real.pi ^ 2 / a < n := by linarith
      rw [div_lt_iff₀ h0] at h3
      have h5 : (2 * Real.pi / n) ^ 2 / 2 = 2 * Real.pi ^ 2 / n ^ 2 := by ring
      rw [h5, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  obtain ⟨hK4, hKlt⟩ := Nat.find_spec hex
  set K := Nat.find hex with hKdef
  refine ⟨K, hK4, hKlt, ?_⟩
  rcases Nat.lt_or_ge K 5 with h | hK5
  · have h4' : K = 4 := by omega
    have h5 : (2 * Real.pi / (K : ℕ) : ℝ) = Real.pi / 2 := by rw [h4']; push_cast; ring
    rw [h5, Real.cos_pi_div_two]
    linarith
  have hmin := Nat.find_min hex (m := K - 1) (by omega)
  have hprev : 0.32 * a ≤ 1 - Real.cos (2 * Real.pi / ((K - 1 : ℕ) : ℝ)) := by
    by_contra hh
    exact hmin ⟨by omega, not_le.1 hh⟩
  have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hK5' : (5 : ℝ) ≤ K := by exact_mod_cast hK5
  set y : ℝ := Real.pi / ((K : ℝ) - 1) with hy
  have hy0 : 0 ≤ y := by rw [hy]; apply div_nonneg hpi.le; linarith
  have hypi : y ≤ Real.pi := by
    rw [hy]; exact div_le_self hpi.le (by linarith)
  set r : ℝ := ((K : ℝ) - 1) / K with hr
  have hr1 : r ≤ 1 := by rw [hr, div_le_one (by linarith)]; linarith
  have hr0 : 4 / 5 ≤ r := by rw [hr, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hry : r * y = Real.pi / K := by
    rw [hr, hy]; field_simp [show (K : ℝ) - 1 ≠ 0 by linarith, show (K : ℝ) ≠ 0 by linarith]; ring
  have hconc : r * Real.sin y + (1 - r) * Real.sin 0 ≤ Real.sin (r * y + (1 - r) * 0) := by
    simpa only [smul_eq_mul] using strictConcaveOn_sin_Icc.concaveOn.2
      (⟨hy0, hypi⟩ : y ∈ Set.Icc 0 Real.pi) (⟨le_refl _, hpi.le⟩ : (0 : ℝ) ∈ Set.Icc 0 Real.pi)
      (by linarith : 0 ≤ r) (by linarith : 0 ≤ 1 - r) (by ring)
  simp only [Real.sin_zero, mul_zero, add_zero] at hconc
  rw [hry] at hconc
  have hsy : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy0 hypi
  have c1 : 1 - Real.cos (2 * Real.pi / K) = 2 * Real.sin (Real.pi / K) ^ 2 := by
    have : 2 * Real.pi / K = 2 * (Real.pi / K) := by ring
    rw [this, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi / K)]
  have c2 : 1 - Real.cos (2 * Real.pi / ((K - 1 : ℕ) : ℝ)) = 2 * Real.sin y ^ 2 := by
    have : 2 * Real.pi / ((K - 1 : ℕ) : ℝ) = 2 * y := by rw [hcast, hy]; ring
    rw [this, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq y]
  rw [c1]; rw [c2] at hprev
  have h6 : 4 / 5 * Real.sin y ≤ Real.sin (Real.pi / K) := by
    have := mul_le_mul_of_nonneg_right hr0 hsy
    linarith
  have h7 : (4 / 5 * Real.sin y) ^ 2 ≤ Real.sin (Real.pi / K) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h6 2
  have h8 : (4 / 5 * Real.sin y) ^ 2 = 16 / 25 * Real.sin y ^ 2 := by ring
  rw [h8] at h7
  linarith

/-- The arithmetic behind the spiral. -/
lemma spiral_scalar {γ G s R τ : ℝ} (hγ0 : 0 < γ) (hG1 : 0.999 * γ ≤ G) (hG2 : G ≤ γ)
    (hR1 : 0.388 * γ ≤ R) (hR2 : R ≤ 0.6825 * γ) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 0.0782 * γ) (hs0 : 0 ≤ s) :
    G * τ * (2 - s) ≤ 3 / 4 * (G * R - (R ^ 2 + τ ^ 2 * (s * (2 - s)))) ∧
      2 / 5 * (R ^ 2 + τ ^ 2 * (s * (2 - s))) ≤ G * R - (R ^ 2 + τ ^ 2 * (s * (2 - s))) := by
  have hG0 : 0 < G := by linarith
  have hR0 : 0 < R := by linarith
  have a1 : G * τ ≤ γ * (0.0782 * γ) := mul_le_mul hG2 hτ hτ0 hγ0.le
  have a2 : 0 ≤ G * τ * s := by positivity
  have a3 : τ ^ 2 ≤ (0.0782 * γ) ^ 2 := pow_le_pow_left₀ hτ0 hτ 2
  have a4 : τ ^ 2 * (s * (2 - s)) ≤ τ ^ 2 * 1 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (s - 1)]) (sq_nonneg τ)
  have a5 : 0 ≤ (R - 0.388 * γ) * (0.6825 * γ - R) := mul_nonneg (by linarith) (by linarith)
  have a6 : 0.999 * γ * R ≤ G * R := mul_le_mul_of_nonneg_right hG1 hR0.le
  have a7 : 0 < γ * γ := mul_pos hγ0 hγ0
  have a8 : R ^ 2 ≤ 0.6825 * γ * R := by nlinarith
  constructor
  · nlinarith
  · nlinarith

set_option maxHeartbeats 1000000 in
/-- **The spiral.** For every setting with `|β-1| ≤ γ/64` there are a polygon and an amplitude `z` such that
`z ρ^t ω^t`, `ρ = 1 + γ/32`, is a heavy-ball orbit for the gradients `ρ^t ω^t`, with `z - 1` well inside the normal cone at `1`. -/
lemma exists_spiral {μ β γ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) (hγ0 : 0 < γ) (hγ : γ ≤ 4.2)
    (hβ1 : 1 - γ / 64 ≤ β) (hβ2 : β ≤ 1 + γ / 64) :
    ∃ K : ℕ, 4 ≤ K ∧ 0.2045 * γ ≤ 1 - Real.cos (2 * Real.pi / K) ∧ ∃ z : ℂ,
      z * ((1 + γ / 32 : ℝ) * om K) ^ 2 = ((1 + β - γ * μ : ℝ) : ℂ) * (z * ((1 + γ / 32 : ℝ) * om K)) - (β : ℂ) * z
        - ((γ * (1 - μ) : ℝ) : ℂ) * ((1 + γ / 32 : ℝ) * om K) ∧
      ‖z‖ ≤ 3 ∧ 2 / 5 ≤ (z - 1).re ∧ (z - 1).re ≤ 8 / 5 ∧
      |(z - 1).im| * Real.cos (Real.pi / K) ≤ 3 / 4 * (z - 1).re * Real.sin (Real.pi / K) := by
  set G : ℝ := γ * (1 - μ) with hG
  have hG1 : 0.999 * γ ≤ G := by rw [hG]; nlinarith
  have hG2 : G ≤ γ := by rw [hG]; nlinarith
  clear_value G
  have hG0 : 0 < G := by linarith
  obtain ⟨K, hK4, hs1, hs2⟩ := exists_K' hG0 (by linarith)
  refine ⟨K, hK4, by linarith, ?_⟩
  set c : ℝ := Real.cos (2 * Real.pi / K) with hc
  set s : ℝ := 1 - c with hs
  clear_value c
  have hs0 : 0 < s := by linarith
  set ρ : ℝ := 1 + γ / 32 with hρ
  clear_value s ρ
  have hρ1 : 1 < ρ := by rw [hρ]; linarith
  have hρ0 : 0 < ρ := by linarith
  -- `m = β/ρ`
  obtain ⟨m, hm⟩ : ∃ m, m = β / ρ := ⟨_, rfl⟩
  have hmρ : m * ρ = β := by rw [hm]; field_simp
  have hm1 : 0 ≤ 1 - m := by
    refine le_of_not_lt fun hh => ?_
    have := mul_neg_of_neg_of_pos hh hρ0
    linarith
  have hm2 : 1 - m ≤ 3 / 64 * γ := by
    have h3 : (1 - m) * ρ ≤ 3 / 64 * γ := by linarith
    have h4 : (1 - m) * 1 ≤ (1 - m) * ρ := mul_le_mul_of_nonneg_left hρ1.le hm1
    linarith
  set τ : ℝ := ρ - m with hτ
  clear_value τ
  have hτ0 : 0 ≤ τ := by linarith
  have hτ1 : τ ≤ 0.0782 * γ := by linarith
  set R : ℝ := 1 + β - γ * μ - (ρ + m) * c with hR
  clear_value R
  have hRe : R = (ρ + m) * s - γ / 32 * (1 - m) - γ * μ := by
    rw [hR, hs, ← hmρ, hρ]; ring
  have hγμ : γ * μ ≤ 0.001 * γ := by
    have := mul_le_mul_of_nonneg_left h1 hγ0.le
    linarith
  have hγμ0 : 0 < γ * μ := mul_pos hγ0 h0
  have hmix : γ / 32 * (1 - m) ≤ 0.0062 * γ := by
    have h3 : 1 - m ≤ 0.197 := by linarith
    have := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ γ / 32)
    linarith
  have hmix0 : 0 ≤ γ / 32 * (1 - m) := by positivity
  have hP1 : 1.934 ≤ ρ + m := by linarith
  have hP2 : ρ + m ≤ 2.1313 := by linarith
  have hR1 : 0.388 * γ ≤ R := by
    have := mul_le_mul hP1 hs2 (by positivity) (by linarith)
    linarith
  have hR2 : R ≤ 0.6825 * γ := by
    have := mul_le_mul hP2 hs1.le hs0.le (by norm_num)
    linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨hs3, hs4⟩ := spiral_scalar hγ0 hG1 hG2 hR1 hR2 hτ0 hτ1 hs0.le
  -- half angle
  set sn : ℝ := Real.sin (Real.pi / K) with hsn
  set cs : ℝ := Real.cos (Real.pi / K) with hcs
  have hK0 : (4 : ℝ) ≤ K := by exact_mod_cast hK4
  have hpi := Real.pi_pos
  have hα0 : 0 < Real.pi / K := by positivity
  have hα1 : Real.pi / K < Real.pi := div_lt_self hpi (by linarith)
  have hα2 : Real.pi / K ≤ Real.pi / 2 := div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
  have hsn0 : 0 < sn := Real.sin_pos_of_pos_of_lt_pi hα0 hα1
  have hcs0 : 0 ≤ cs := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hα2
  have hsc : sn ^ 2 + cs ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hdouble : (2 * Real.pi / K : ℝ) = 2 * (Real.pi / K) := by ring
  have hc2 : c = 2 * cs ^ 2 - 1 := by rw [hc, hdouble, Real.cos_two_mul]
  have hs2' : Real.sin (2 * Real.pi / K) = 2 * sn * cs := by rw [hdouble, Real.sin_two_mul]
  have hom : om K = (c : ℂ) + ((2 * sn * cs : ℝ) : ℂ) * Complex.I := by
    rw [om, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hs2', ← hc]
  have hunit : om K * (starRingEnd ℂ) (om K) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_om]; simp
  clear_value sn cs
  set D : ℂ := ((1 + β - γ * μ : ℝ) : ℂ) - (ρ : ℂ) * om K - (m : ℂ) * (starRingEnd ℂ) (om K) with hDdef
  have hre : D.re = R := by
    rw [hDdef, hom]; simp [hR]; ring
  have him : D.im = -(τ * (2 * sn * cs)) := by
    rw [hDdef, hom]; simp [hτ]; ring
  have hD : D ≠ 0 := by
    intro h; rw [h] at hre; simp at hre; linarith
  set N : ℝ := R ^ 2 + (τ * (2 * sn * cs)) ^ 2 with hN
  clear_value N
  have hN0 : 0 < N := by rw [hN]; positivity
  have hns : Complex.normSq D = N := by
    rw [Complex.normSq_apply, hre, him, hN]; ring
  have hNs : N = R ^ 2 + τ ^ 2 * (s * (2 - s)) := by
    have : (2 * sn * cs) ^ 2 = s * (2 - s) := by
      rw [hs, hc2]
      have : sn ^ 2 = 1 - cs ^ 2 := by linarith
      calc (2 * sn * cs) ^ 2 = 4 * sn ^ 2 * cs ^ 2 := by ring
        _ = _ := by rw [this]; ring
    rw [hN, mul_pow, this]
  rw [← hNs] at hs3 hs4
  have hzre : (((G : ℝ) : ℂ) / D).re = G * R / N := by
    rw [Complex.div_re, hns, hre]; simp
  have hzim : (((G : ℝ) : ℂ) / D).im = G * (τ * (2 * sn * cs)) / N := by
    rw [Complex.div_im, hns, him]; simp; ring
  have hu : (((G : ℝ) : ℂ) / D - 1).re = (G * R - N) / N := by
    rw [Complex.sub_re, hzre, Complex.one_re]; field_simp
  have hy : (((G : ℝ) : ℂ) / D - 1).im = G * (τ * (2 * sn * cs)) / N := by
    rw [Complex.sub_im, hzim, Complex.one_im, sub_zero]
  refine ⟨(G : ℂ) / D, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : ((G : ℝ) : ℂ) / D * D = (G : ℂ) := div_mul_cancel₀ _ hD
    have e2 : (m : ℂ) * (ρ : ℂ) = (β : ℂ) := by rw [← hmρ]; push_cast; ring
    have e3 : ((G : ℝ) : ℂ) * ((ρ : ℂ) * om K) = ((G : ℝ) : ℂ) / D * D * ((ρ : ℂ) * om K) := by rw [e1]
    rw [e3]
    nth_rewrite 4 [hDdef]
    linear_combination (-(((G : ℝ) : ℂ) / D) * (β : ℂ)) * hunit + (-(((G : ℝ) : ℂ) / D) * om K * (starRingEnd ℂ) (om K)) * e2
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hG0.le, div_le_iff₀ (norm_pos_iff.2 hD)]
    have := Complex.abs_re_le_norm D
    rw [hre, abs_of_pos hR0] at this
    linarith
  · rw [hu, le_div_iff₀ hN0]; exact hs4
  · rw [hu, div_le_iff₀ hN0]
    have h3 : G * R ≤ γ * R := mul_le_mul_of_nonneg_right hG2 hR0.le
    have h4 : 0.388 * γ * R ≤ R * R := mul_le_mul_of_nonneg_right hR1 hR0.le
    have h5 : R ^ 2 ≤ N := by rw [hN]; linarith [sq_nonneg (τ * (2 * sn * cs))]
    have h6 : R * R = R ^ 2 := by ring
    linarith
  · rw [hu, hy, abs_of_nonneg (by positivity)]
    have e : 3 / 4 * ((G * R - N) / N) * sn - G * (τ * (2 * sn * cs)) / N * cs
        = sn * (3 / 4 * (G * R - N) - G * τ * (2 - s)) / N := by
      have : 2 - s = 2 * cs ^ 2 := by rw [hs, hc2]; ring
      rw [this]; field_simp; ring
    have h2 : 0 ≤ sn * (3 / 4 * (G * R - N) - G * τ * (2 - s)) / N :=
      div_nonneg (mul_nonneg hsn0.le (by linarith)) hN0.le
    linarith

/-- Other vertices are at least one step away. -/
lemma vertex_gap {K j : ℕ} (hK : 2 ≤ K) (hj0 : j ≠ 0) (hj : j < K) :
    1 - Real.cos (2 * Real.pi / K) ≤ 1 - (om K ^ j).re := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hpi := Real.pi_pos
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj0
  have hj2 : (j : ℝ) + 1 ≤ K := by exact_mod_cast hj
  have e1 : (om K ^ j).re = Real.cos (2 * Real.pi * j / K) := by
    rw [om_pow, Complex.exp_ofReal_mul_I_re]
  rw [e1]
  have h1 : Real.cos (2 * Real.pi * j / K) ≤ Real.cos (2 * Real.pi / K) := by
    have e2 := Real.cos_sub_cos (2 * Real.pi * j / K) (2 * Real.pi / K)
    have a1 : (2 * Real.pi * j / K + 2 * Real.pi / K) / 2 = Real.pi * (j + 1) / K := by field_simp; ring
    have a2 : (2 * Real.pi * j / K - 2 * Real.pi / K) / 2 = Real.pi * (j - 1) / K := by field_simp; ring
    rw [a1, a2] at e2
    have b1 : 0 ≤ Real.sin (Real.pi * (j + 1) / K) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      rw [div_le_iff₀ hK0]; nlinarith
    have b2 : 0 ≤ Real.sin (Real.pi * (j - 1) / K) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · apply div_nonneg (mul_nonneg hpi.le (by linarith)) hK0.le
      · rw [div_le_iff₀ hK0]; nlinarith
    nlinarith [mul_nonneg b1 b2]
  linarith

lemma pair_real {γ a b d m u : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 4.2) (ha : 0 < a) (hb : 0 < b) (hu1 : 2 / 5 ≤ u)
    (e3 : (b - a) ^ 2 = d ^ 2) (hm3 : 0.409 * γ ≤ m ^ 2) :
    γ / 200 * a * (d + b * m) + 1 / 500 * (γ / 200 * a) ^ 2 ≤ u / 2 * d ^ 2 + a * b * (u / 8 * m ^ 2) := by
  have k1 : 1 / 5 * d ^ 2 ≤ u / 2 * d ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg d)
  have k2 : a * b * (1 / 20 * m ^ 2) ≤ a * b * (u / 8 * m ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg m)) (by positivity)
  have k3 : γ / 200 * a * d ≤ 1 / 10 * d ^ 2 + 5 / 2 * (γ / 200 * a) ^ 2 := by
    nlinarith [sq_nonneg (d - 5 * (γ / 200 * a))]
  have k4 : γ / 200 * m ≤ 1 / 40 * m ^ 2 + 10 * (γ / 200) ^ 2 := by nlinarith [sq_nonneg (m - 20 * (γ / 200))]
  have k5 := mul_le_mul_of_nonneg_left k4 (by positivity : 0 ≤ a * b)
  have k6 : a ^ 2 ≤ 2 * (a * b) + d ^ 2 := by rw [← e3]; linarith [sq_nonneg b, (by ring : (b - a) ^ 2 = b ^ 2 - 2 * (a * b) + a ^ 2)]
  have k7 : a * b * (0.409 * γ) ≤ a * b * m ^ 2 := mul_le_mul_of_nonneg_left hm3 (by positivity)
  have k8 : γ ^ 2 ≤ 4.2 * γ := by have := mul_le_mul_of_nonneg_right hγ hγ0.le; linarith [sq γ]
  have k9 : γ ^ 2 * a ^ 2 ≤ γ ^ 2 * (2 * (a * b) + d ^ 2) := mul_le_mul_of_nonneg_left k6 (sq_nonneg γ)
  have k10 : γ ^ 2 * (a * b) ≤ 4.2 * γ * (a * b) := mul_le_mul_of_nonneg_right k8 (by positivity)
  have k11 : γ ^ 2 * d ^ 2 ≤ 17.64 * d ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg d)
  have k12 : 0 ≤ γ * (a * b) := by positivity
  have k13 := sq_nonneg d
  linarith

/-- The convexity inequality between two points of the spiral, with room `r a` around the first. -/
lemma pair_core {K j : ℕ} (hK : 4 ≤ K) (hj : j < K) {n : ℂ} {γ a b μ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 4.2) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 1000)
    (ha : 0 < a) (hb : 0 < b) (hs : 0.2045 * γ ≤ 1 - Real.cos (2 * Real.pi / K))
    (hu1 : 2 / 5 ≤ n.re) (hu2 : n.re ≤ 8 / 5)
    (hn : |n.im| * Real.cos (Real.pi / K) ≤ 3 / 4 * n.re * Real.sin (Real.pi / K))
    (hsep : j = 0 → γ / 13 * a ≤ |b - a|) :
    n.re / 2 * a ^ 2 + a * ⟪n, (b : ℂ) * om K ^ j - (a : ℂ)⟫_ℝ + γ / 200 * a * ‖(b : ℂ) * om K ^ j - (a : ℂ)‖
      + 2 * μ * (γ / 200 * a) ^ 2 ≤ n.re / 2 * b ^ 2 := by
  set u := n.re with hu
  have hμr : 2 * μ * (γ / 200 * a) ^ 2 ≤ 1 / 500 * (γ / 200 * a) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  by_cases hj0 : j = 0
  · have hd := hsep hj0
    rw [hj0, pow_zero, mul_one]
    have e1 : ⟪n, (b : ℂ) - (a : ℂ)⟫_ℝ = u * (b - a) := by
      rw [inner_eq]; simp [hu]
    have e2 : ‖(b : ℂ) - (a : ℂ)‖ = |b - a| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [e1, e2]
    set d := |b - a| with hdd
    have hd0 : 0 ≤ d := abs_nonneg _
    have e3 : (b - a) ^ 2 = d ^ 2 := (sq_abs _).symm
    clear_value d u
    have k1 : 1 / 5 * d ^ 2 ≤ u / 2 * d ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg d)
    have k2 : γ / 13 * a * d ≤ d * d := mul_le_mul_of_nonneg_right hd hd0
    have k3 : γ * a * (γ / 13 * a) ≤ γ * a * d := mul_le_mul_of_nonneg_left hd (by positivity)
    have k4 : 0 ≤ (γ * a) ^ 2 := sq_nonneg _
    nlinarith
  · have hv := vertex_gap (by omega : 2 ≤ K) hj0 hj
    set w := om K ^ j with hw
    have hw1 : ‖w‖ = 1 := norm_om_pow K j
    have hcone := cone_ineq (n := (⟨3 / 4 * u, n.im⟩ : ℂ)) (by omega : 2 ≤ K) hj (by simpa using hn)
    rw [← hw, inner_eq] at hcone
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at hcone
    set m := ‖w - 1‖ with hm
    have hm0 : 0 ≤ m := norm_nonneg _
    have hm2 : m ^ 2 = 2 * (1 - w.re) := by
      have h3 : w.re ^ 2 + w.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq w
        rw [hw1, Complex.normSq_apply] at this; linarith
      rw [hm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
      linarith
    clear_value m
    have e1 : ⟪n, (b : ℂ) * w - (a : ℂ)⟫_ℝ ≤ u * (b - a) - b * (u / 8 * m ^ 2) := by
      rw [inner_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      have := mul_le_mul_of_nonneg_left hcone hb.le
      rw [hm2]; linarith
    have e2 : ‖(b : ℂ) * w - (a : ℂ)‖ ≤ |b - a| + b * m := by
      have : (b : ℂ) * w - (a : ℂ) = ((b - a : ℝ) : ℂ) + (b : ℂ) * (w - 1) := by push_cast; ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hb.le, ← hm]
    set d := |b - a| with hdd
    have hd0 : 0 ≤ d := abs_nonneg _
    have e3 : (b - a) ^ 2 = d ^ 2 := (sq_abs _).symm
    clear_value d u
    have hm3 : 0.409 * γ ≤ m ^ 2 := by rw [hm2]; linarith
    have f1 := mul_le_mul_of_nonneg_left e1 ha.le
    have f2 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ γ / 200 * a)
    -- reduce to a real inequality
    have goal := pair_real hγ0 hγ ha hb hu1 e3 hm3
    have e4 : u * (b - a) ^ 2 = u * d ^ 2 := by rw [e3]
    linarith

end Tuning.Const
