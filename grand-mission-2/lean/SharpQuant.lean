import SharpLocal

/-! Quantitative form of the sharp region: explicit room in every inequality. -/

namespace Tuning
open InnerProductSpace Complex

/-- The arithmetic inside the sharp region, with room to spare. -/
lemma orbit8_real' {μ G s τ R : ℝ} (h0 : 0 < μ) (hG0 : 0 < G) (hs0 : 0 < s) (hs1 : s ≤ 1) (hτ0 : 0 ≤ τ) (hT : 8 * τ + 60 * μ ≤ G)
    (hdev : (G / 2 - R) ^ 2 < s * (6 + s) / 64 * G ^ 2 + 8 * μ * G) :
    G * τ * (2 - s) + 3 / 8 * (μ * G) ≤ G * R - (R ^ 2 + τ ^ 2 * (s * (2 - s))) := by
  have k1 : s * (6 + s) ≤ 7 := by
    have := mul_le_mul_of_nonneg_right hs1 hs0.le
    linarith
  have k2 : 0 ≤ G * (G - 8 * τ) := mul_nonneg hG0.le (by linarith)
  have k4 : G * (60 * μ) ≤ G * (G - 8 * τ) := mul_le_mul_of_nonneg_left (by linarith) hG0.le
  have k3 := mul_le_mul_of_nonneg_right k1 k2
  have k5 : τ * s * ((2 - s) * τ) ≤ τ * s * ((2 - s) * (G / 8)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by positivity)
  have k6 : 0 < μ * G := mul_pos h0 hG0
  linarith

lemma orbit8_low {μ G s R : ℝ} (h0 : 0 < μ) (hG0 : 0 < G) (hG4 : G ≤ 4) (hs0 : 0 < s) (hs1 : s ≤ 1) (hT : 60 * μ ≤ G) (hR : R ≤ 2 * s)
    (hdev : (G / 2 - R) ^ 2 < s * (6 + s) / 64 * G ^ 2 + 8 * μ * G) : G / 32 ≤ s ∧ G / 145 ≤ R := by
  have k0 : 0 < G ^ 2 := by positivity
  have k1 : 8 * μ * G ≤ 8 / 60 * G ^ 2 := by
    have := mul_le_mul_of_nonneg_right hT hG0.le
    linarith
  have k2 : s * (6 + s) ≤ 7 * s := by
    have := mul_le_mul_of_nonneg_right hs1 hs0.le
    linarith
  have k3 := mul_le_mul_of_nonneg_right k2 k0.le
  constructor
  · refine le_of_not_lt fun hh => ?_
    have e1 : s * G ^ 2 ≤ 4 / 32 * G ^ 2 := mul_le_mul_of_nonneg_right (by linarith) k0.le
    have e2 : (7 / 16 * G) ^ 2 ≤ (G / 2 - R) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith
  · refine le_of_not_lt fun hh => ?_
    have e1 : s * G ^ 2 ≤ 1 * G ^ 2 := mul_le_mul_of_nonneg_right hs1 k0.le
    have e2 : (143 / 290 * G) ^ 2 ≤ (G / 2 - R) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith

set_option maxHeartbeats 1000000 in
/-- **The sharp region.** For every setting that is not slow on a quadratic some polygon has a spiral of ratio `1 - 8μ`,
strictly inside the normal cones. -/
lemma exists_orbit8_quant {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) {p : ℝ × ℝ} (hp : p ∈ region8 μ) :
    ∃ K : ℕ, 4 ≤ K ∧ denr K μ (1 - 8 * μ) p ≠ 0 ∧ 4 * μ ^ 3 ≤ marg K (ampr K μ (1 - 8 * μ) p) ∧
      9 / 5 * μ ≤ 1 - Real.cos (2 * Real.pi / K) ∧ ‖ampr K μ (1 - 8 * μ) p‖ ≤ 150 := by
  obtain ⟨β, γ⟩ := p
  obtain ⟨hγ0, hγ4, hβ1, hβ2, hγμ⟩ := region8_facts h0 h1 hp
  obtain ⟨e1, e2, e3⟩ := hp
  simp only at e1 e2 e3
  set ρ : ℝ := 1 - 8 * μ with hρ
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : 0.992 ≤ ρ := by linarith
  clear_value ρ
  obtain ⟨G, hG⟩ : ∃ G, G = γ * (1 - μ) := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; exact mul_pos hγ0 (by linarith)
  have hGγ : G ≤ γ := by rw [hG]; nlinarith
  obtain ⟨K, hK4, hs0, hs1, hgood⟩ := exists_goodK h0 h1 hγ0 hG (by linarith)
  refine ⟨K, hK4, ?_⟩
  set c : ℝ := Real.cos (2 * Real.pi / K) with hc
  clear_value c
  set s : ℝ := 1 - c with hs
  clear_value s
  obtain ⟨m, hm⟩ : ∃ m, m = β / ρ := ⟨_, rfl⟩
  have hmρ : m * ρ = β := by rw [hm]; field_simp
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ρ - m := ⟨_, rfl⟩
  have hτρ : τ * ρ = ρ ^ 2 - β := by rw [hτ, ← hmρ]; ring
  have hτ0 : 0 ≤ τ := by
    by_contra hh; push_neg at hh
    have := mul_neg_of_neg_of_pos hh hρ0
    linarith
  have hτ1 : 8 * τ + 64 * μ ≤ γ := by
    have : (8 * τ + 64 * μ) * ρ ≤ γ * ρ := by nlinarith
    exact le_of_mul_le_mul_right this hρ0
  set R : ℝ := 1 + β - γ * μ - (ρ + m) * c with hR
  clear_value R
  have hRe : R = (2 * ρ - τ) * s - μ * (γ - 8 * τ - 64 * μ) := by
    rw [hR, hs, ← hmρ, hτ, hρ]; ring
  have hR1 : (2 - 16 * μ - γ / 8) * s - μ * γ ≤ R := by
    rw [hRe, hρ]
    have a1 : τ * s ≤ γ / 8 * s := mul_le_mul_of_nonneg_right (by linarith) hs0.le
    have a2 : 0 ≤ μ * (8 * τ + 64 * μ) := by positivity
    linarith
  have hR2 : R ≤ 2 * s := by
    rw [hRe]
    have a1 : 0 ≤ μ * (γ - 8 * τ - 64 * μ) := mul_nonneg h0.le (by linarith)
    have a2 : (2 * ρ - τ) * s ≤ 2 * s := mul_le_mul_of_nonneg_right (by linarith) hs0.le
    linarith
  have hdev := hgood R hR1 hR2
  -- the main inequality
  have hT : 8 * τ + 60 * μ ≤ G := by
    have := mul_le_mul_of_nonneg_right hγ4.le h0.le
    rw [hG]; linarith
  have hF := orbit8_real' h0 hG0 hs0 (by linarith) hτ0 hT hdev
  obtain ⟨hsG, hRG⟩ := orbit8_low h0 hG0 (by linarith) hs0 (by linarith) (by linarith) hR2 hdev
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hRG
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
  clear_value sn cs
  have hre : (denr K μ ρ (β, γ)).re = R := by
    rw [denr, ← hm, hom]; simp [hR]; ring
  have him : (denr K μ ρ (β, γ)).im = -(τ * (2 * sn * cs)) := by
    rw [denr, ← hm, hom]; simp [hτ]; ring
  have hD : denr K μ ρ (β, γ) ≠ 0 := by
    intro h; rw [h] at hre; simp at hre; linarith
  refine ⟨hD, ?_⟩
  set N : ℝ := R ^ 2 + (τ * (2 * sn * cs)) ^ 2 with hN
  clear_value N
  have hN0 : 0 < N := by rw [hN]; positivity
  have hns : Complex.normSq (denr K μ ρ (β, γ)) = N := by
    rw [Complex.normSq_apply, hre, him, hN]; ring
  have hNs : N = R ^ 2 + τ ^ 2 * (s * (2 - s)) := by
    have : (2 * sn * cs) ^ 2 = s * (2 - s) := by
      rw [hs, hc2]
      have : sn ^ 2 = 1 - cs ^ 2 := by linarith
      calc (2 * sn * cs) ^ 2 = 4 * sn ^ 2 * cs ^ 2 := by ring
        _ = _ := by rw [this]; ring
    rw [hN, mul_pow, this]
  have hzre : (ampr K μ ρ (β, γ)).re = G * R / N := by
    rw [ampr, Complex.div_re, hns, hre]; simp [hG]
  have hzim : (ampr K μ ρ (β, γ)).im = G * (τ * (2 * sn * cs)) / N := by
    rw [ampr, Complex.div_im, hns, him]; simp [hG]; ring
  have hB : 0 ≤ G * (τ * (2 * sn * cs)) / N := by positivity
  unfold marg
  rw [hzre, hzim, abs_of_nonneg hB, ← hsn, ← hcs]
  have : (G * R / N - 1) * sn - G * (τ * (2 * sn * cs)) / N * cs
      = sn * (G * R - N - G * τ * (2 - s)) / N := by
    have h2 : 2 - s = 2 * cs ^ 2 := by rw [hs, hc2]; ring
    rw [h2]; field_simp; ring
  rw [this]
  have hsn1 : sn ≤ 1 := by rw [hsn]; exact Real.sin_le_one _
  have hsn2 : G / 64 ≤ sn := by
    have h2 : s = 2 * sn ^ 2 := by rw [hs, hc2]; linarith
    have h3 : sn ^ 2 ≤ sn * 1 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hsn1 hsn0.le
    linarith
  have hNle : N ≤ 5 := by
    have h2 : R ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hR0.le (by linarith) 2
    have h3 : τ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hτ0 (by linarith) 2
    have h4 : s * (2 - s) ≤ 1 := by linarith [sq_nonneg (s - 1)]
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg τ)
    rw [hNs]; linarith
  refine ⟨?_, by linarith, ?_⟩
  · rw [le_div_iff₀ hN0]
    have h2 : 3 / 8 * (μ * G) ≤ G * R - N - G * τ * (2 - s) := by rw [hNs]; linarith
    have h3 : G / 64 * (3 / 8 * (μ * G)) ≤ sn * (G * R - N - G * τ * (2 - s)) :=
      mul_le_mul hsn2 h2 (by positivity) hsn0.le
    have h4 : 60 * μ * (60 * μ) ≤ G * G := mul_le_mul (by linarith) (by linarith) (by positivity) hG0.le
    have h5 := mul_le_mul_of_nonneg_left h4 h0.le
    have h6 : 4 * μ ^ 3 * N ≤ 4 * μ ^ 3 * 5 := mul_le_mul_of_nonneg_left hNle (by positivity)
    have h7 : 0 < μ ^ 3 := by positivity
    linarith
  · have h2 : ‖ampr K μ ρ (β, γ)‖ = G / ‖denr K μ ρ (β, γ)‖ := by
      rw [ampr, norm_div, Complex.norm_real]
      simp only
      rw [← hG, Real.norm_of_nonneg hG0.le]
    rw [h2, div_le_iff₀ (norm_pos_iff.2 hD)]
    have h3 := Complex.abs_re_le_norm (denr K μ ρ (β, γ))
    rw [hre, abs_of_pos hR0] at h3
    linarith


/-- Settings for the all-time bound: error roots inside the disc of radius `1 - 9μ`. -/
def region9 (μ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ (1 - 9 * μ) ^ 2 ∧ 0 ≤ (1 - 9 * μ) ^ 2 - (1 + p.1 - p.2 * μ) * (1 - 9 * μ) + p.1 ∧ p.2 ≤ 2 * (1 + p.1)}

lemma region9_sub {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) {p : ℝ × ℝ} (hp : p ∈ region9 μ) : p ∈ region8 μ := by
  obtain ⟨β, γ⟩ := p
  obtain ⟨e0, e1, e2, e3⟩ := hp
  simp only at e0 e1 e2 e3
  obtain ⟨a, ha⟩ : ∃ a, a = 1 - 9 * μ := ⟨_, rfl⟩
  have ha0 : 0.99 ≤ a := by linarith
  rw [← ha] at e1 e2
  have hab : (1 - 8 * μ) = a + μ := by rw [ha]; ring
  have hμa : μ = (1 - a) / 9 := by rw [ha]; ring
  refine ⟨?_, ?_, e3⟩
  · show β ≤ (1 - 8 * μ) ^ 2
    rw [hab]
    exact e1.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  · show 8 * ((1 - 8 * μ) ^ 2 - β) + 64 * μ * (1 - 8 * μ) ≤ γ * (1 - 8 * μ)
    -- the characteristic polynomial at `1 - 8μ`, times `a`
    have k1 : 0 ≤ (a + μ) * (a ^ 2 - (1 + β - γ * μ) * a + β) := mul_nonneg (by linarith) e2
    have k2 : 0 ≤ μ * (a * (a + μ) - β) := mul_nonneg h0.le (by nlinarith [mul_nonneg (by linarith : 0 ≤ a) h0.le])
    have k3 : a * ((a + μ) ^ 2 - (1 + β - γ * μ) * (a + μ) + β) = (a + μ) * (a ^ 2 - (1 + β - γ * μ) * a + β) + μ * (a * (a + μ) - β) := by ring
    have k4 : 0 ≤ (a + μ) ^ 2 - (1 + β - γ * μ) * (a + μ) + β := by
      have : 0 ≤ a * ((a + μ) ^ 2 - (1 + β - γ * μ) * (a + μ) + β) := by rw [k3]; exact add_nonneg k1 k2
      exact nonneg_of_mul_nonneg_right this (by linarith)
    rw [← hab] at k4
    have k5 : (1 - 8 * μ) ^ 2 - (1 + β - γ * μ) * (1 - 8 * μ) + β
        = μ * (γ * (1 - 8 * μ) - (8 * ((1 - 8 * μ) ^ 2 - β) + 64 * μ * (1 - 8 * μ))) := by ring
    rw [k5] at k4
    have := nonneg_of_mul_nonneg_right k4 h0
    linarith

/-- Roots for the curvatures used in the pieces. -/
lemma region9_roots {μ β γ k : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) (hp : (β, γ) ∈ region9 μ) (hk1 : μ ≤ k) (hk2 : k ≤ 2 * μ) :
    0 ≤ 1 + β - γ * k ∧ 0 ≤ β ∧ β ≤ (1 - 9 * μ) ^ 2 ∧ 0 ≤ (1 - 9 * μ) ^ 2 - (1 + β - γ * k) * (1 - 9 * μ) + β := by
  obtain ⟨hγ0, hγ4, hβ1, hβ2, hγμ⟩ := region8_facts h0 h1 (region9_sub h0 h1 hp)
  obtain ⟨e0, e1, e2, e3⟩ := hp
  simp only at e0 e1 e2 e3
  have a1 : γ * k ≤ 4 * (2 * μ) := mul_le_mul hγ4.le hk2 (by linarith) (by norm_num)
  refine ⟨by linarith, e0, e1, ?_⟩
  have a2 : γ * μ * (1 - 9 * μ) ≤ γ * k * (1 - 9 * μ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk1 hγ0.le) (by linarith)
  linarith

end Tuning
