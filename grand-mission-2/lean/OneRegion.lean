import OneData

/-! For every setting that is not slow on the curvature `μ`, some cosine cycle fits between the slopes `μ` and `1`. -/

namespace Tuning

/-- Settings whose characteristic roots for the curvature `μ` lie in the disc of radius `1 - 17μ`. -/
def regC (μ : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ (1 - 17 * μ) ^ 2 ∧ 0 ≤ (1 - 17 * μ) ^ 2 - (1 + p.1 - p.2 * μ) * (1 - 17 * μ) + p.1 ∧
    0 ≤ (1 - 17 * μ) ^ 2 + (1 + p.1 - p.2 * μ) * (1 - 17 * μ) + p.1}

lemma regC_facts {μ β γ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) (hp : (β, γ) ∈ regC μ) :
    0 < γ ∧ -1 < β ∧ β < 1 ∧ 8.5 * (1 - β) ≤ γ ∧ γ * μ < 2 * (1 + β) := by
  obtain ⟨e1, e2, e3⟩ := hp
  simp only at e1 e2 e3
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1 - 17 * μ := ⟨_, rfl⟩
  rw [← hρ] at e1 e2 e3
  have hρ0 : 0.98 ≤ ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have hρ2 : ρ ^ 2 ≤ ρ * 1 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hρ1.le (by linarith)
  obtain ⟨b1, b2⟩ := abs_le.1 e1
  have hμρ : 17 * μ = 1 - ρ := by rw [hρ]; ring
  have hgap : 0 < ρ - β := by
    have : 0 < ρ * (1 - ρ) := mul_pos (by linarith) (by linarith)
    linarith
  have k1 : 17 * (ρ - β) ≤ γ * ρ := by
    have h2 : μ * (17 * (ρ - β)) ≤ μ * (γ * ρ) := by
      have : μ * (17 * (ρ - β)) = (1 - ρ) * (ρ - β) := by rw [← hμρ]; ring
      rw [this]; linarith
    exact le_of_mul_le_mul_left h2 h0
  have hγ : 0 < γ := by
    have : 0 < γ * ρ := by linarith
    exact (mul_pos_iff_of_pos_right (by linarith)).1 this
  refine ⟨hγ, by linarith, by linarith, ?_, ?_⟩
  · have k2 : (1 - β) * ρ ≤ (1 + ρ) * (ρ - β) := by linarith
    have k3 : 17 * ((1 - β) * ρ) ≤ (1 + ρ) * (γ * ρ) := by
      have := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ 1 + ρ)
      linarith
    have k4 : (1 + ρ) * (γ * ρ) ≤ 2 * (γ * ρ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have k5 : 8.5 * (1 - β) * ρ ≤ γ * ρ := by linarith
    exact le_of_mul_le_mul_right k5 (by linarith)
  · have k2 : 0 < (1 - ρ) * (ρ - β) := mul_pos (by linarith) hgap
    have k3 : γ * μ * ρ < 2 * (1 + β) * ρ := by linarith
    exact lt_of_mul_lt_mul_right k3 (by linarith)

/-- The slope conditions in terms of `y = 1 - cos(π/K)`. -/
lemma slope_conditions {K : ℕ} (hK : 2 ≤ K) {β γ μ y : ℝ} (hγ : 0 < γ)
    (hy : y = 2 * Real.sin (Real.pi / (2 * K)) ^ 2)
    (hl : γ * μ < 2 * (2 - y) * (2 * y - (1 - β))) (hu : 2 * (2 - y) * (2 * y + (1 - β) * (1 - 2 * y)) < γ) :
    let A := (1 + β) * (1 - Real.cos (2 * Real.pi / K)) / γ
    let B := (1 - β) * Real.sin (2 * Real.pi / K) / γ
    B * Real.cos (Real.pi / (2 * K)) < (A - μ) * Real.sin (Real.pi / (2 * K)) ∧
      B * Real.cos (Real.pi / (2 * K)) < (1 - A) * Real.sin (Real.pi / (2 * K)) := by
  intro A B
  have hK1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hpi := Real.pi_pos
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = Real.pi / (2 * K) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x < Real.pi := by rw [hx]; exact div_lt_self hpi (by linarith)
  have hθ : 2 * Real.pi / K = 2 * (2 * x) := by rw [hx]; field_simp; ring
  rw [← hx] at hy ⊢
  have hs0 : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hx1
  have hsc := Real.sin_sq_add_cos_sq x
  have e1 : Real.cos (2 * x) = 1 - y := by rw [Real.cos_two_mul, hy]; linarith
  have e2 : 1 - Real.cos (2 * (2 * x)) = 2 * (y * (2 - y)) := by rw [Real.cos_two_mul, e1]; ring
  have e3 : Real.sin (2 * (2 * x)) * Real.cos x * Real.sin x = y * (2 - y) * (1 - y) := by
    have h2 : Real.sin (2 * x) ^ 2 = y * (2 - y) := by
      have := Real.sin_sq_add_cos_sq (2 * x)
      rw [e1] at this; linarith
    calc Real.sin (2 * (2 * x)) * Real.cos x * Real.sin x = (2 * Real.sin x * Real.cos x) * Real.sin (2 * x) * Real.cos (2 * x) := by
          rw [Real.sin_two_mul (2 * x)]; ring
      _ = Real.sin (2 * x) ^ 2 * Real.cos (2 * x) := by rw [← Real.sin_two_mul]; ring
      _ = _ := by rw [h2, e1]
  have hy0 : 0 < y := by rw [hy]; positivity
  have hA : γ * A = (1 + β) * (2 * (y * (2 - y))) := by
    show γ * ((1 + β) * (1 - Real.cos (2 * Real.pi / K)) / γ) = _
    rw [hθ, e2]; field_simp
  have hB : γ * (B * Real.cos x) * Real.sin x = (1 - β) * (y * (2 - y) * (1 - y)) := by
    show γ * ((1 - β) * Real.sin (2 * Real.pi / K) / γ * Real.cos x) * Real.sin x = _
    rw [hθ, ← e3]; field_simp; ring
  have hsy : Real.sin x * Real.sin x = y / 2 := by rw [hy]; ring
  have hγs : 0 < γ * Real.sin x := mul_pos hγ hs0
  constructor
  · refine lt_of_mul_lt_mul_left (a := γ * Real.sin x) ?_ hγs.le
    have k1 : γ * Real.sin x * (B * Real.cos x) = (1 - β) * (y * (2 - y) * (1 - y)) := by rw [← hB]; ring
    have k2 : γ * Real.sin x * ((A - μ) * Real.sin x) = (γ * A - γ * μ) * (y / 2) := by rw [← hsy]; ring
    rw [k1, k2, hA]
    have := mul_lt_mul_of_pos_right hl (by linarith : 0 < y / 2)
    linarith
  · refine lt_of_mul_lt_mul_left (a := γ * Real.sin x) ?_ hγs.le
    have k1 : γ * Real.sin x * (B * Real.cos x) = (1 - β) * (y * (2 - y) * (1 - y)) := by rw [← hB]; ring
    have k2 : γ * Real.sin x * ((1 - A) * Real.sin x) = (γ - γ * A) * (y / 2) := by rw [← hsy]; ring
    rw [k1, k2, hA]
    have := mul_lt_mul_of_pos_right hu (by linarith : 0 < y / 2)
    linarith

/-- The arithmetic behind the choice of `K`. -/
lemma choice_real {y v a' : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1 / 3) (hy1 : 4.5 * v ^ 2 ≤ y) (hy2 : y ≤ (1 + v) ^ 2 * (a' / 2))
    (hy3 : y ≤ 1 / 2) (ha' : 0 < a') :
    2 * (2 - y) * (2 * y + a' * (1 - 2 * y)) ≤ 8.4 * a' := by
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  have k1 : 2 * y + a' * (1 - 2 * y) ≤ a' * ((1 + v) ^ 2 + 1 - 2 * y) := by linarith
  have k2 := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ 2 * (2 - y))
  have k3 : (2 - y) * ((1 + v) ^ 2 + 1 - 2 * y) ≤ 4.2 := by
    have j1 : (1 + v) ^ 2 + 1 - 2 * y ≤ 2 + 2 * v - 8 * v ^ 2 := by linarith
    have j2 : 2 - y ≤ 2 - 4.5 * v ^ 2 := by linarith
    have j3 : 0 ≤ (1 + v) ^ 2 + 1 - 2 * y := by linarith
    have j4 : v ^ 2 ≤ 1 / 9 := by
      have := pow_le_pow_left₀ hv0.le hv1 2
      linarith
    refine (mul_le_mul j2 j1 j3 (by linarith)).trans ?_
    have j5 : v * v ^ 2 ≤ 1 / 3 * v ^ 2 := mul_le_mul_of_nonneg_right hv1 hv2
    have j6 : 0 ≤ v ^ 3 := by positivity
    have j7 : v ^ 2 * v ^ 2 ≤ 1 / 9 * v ^ 2 := mul_le_mul_of_nonneg_right j4 hv2
    linarith [sq_nonneg (v - 0.0952)]
  have k4 := mul_le_mul_of_nonneg_left k3 ha'.le
  linarith

set_option maxHeartbeats 1000000 in
/-- **Some cycle fits.** -/
lemma regC_K {μ β γ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) (hp : (β, γ) ∈ regC μ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∃ y, y = 2 * Real.sin (Real.pi / (2 * K)) ^ 2 ∧
      γ * μ < 2 * (2 - y) * (2 * y - (1 - β)) ∧ 2 * (2 - y) * (2 * y + (1 - β) * (1 - 2 * y)) < γ := by
  classical
  obtain ⟨hγ, hb1, hb2, hc, hs⟩ := regC_facts h0 h1 hp
  have hpi := Real.pi_pos
  rcases lt_or_ge (2 * (1 + β)) γ with hbig | hsmall
  · refine ⟨2, le_refl 2, 1, ?_, by linarith, by linarith⟩
    have e : Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 := by push_cast; ring
    rw [e, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨a', ha'⟩ : ∃ a', a' = 1 - β + γ * μ / 3 := ⟨_, rfl⟩
  have hγμ : γ * μ ≤ 0.001 * γ := by
    have := mul_le_mul_of_nonneg_left h1 hγ.le
    linarith
  have hγμ0 : 0 < γ * μ := mul_pos hγ h0
  have ha0 : 0 < a' := by linarith
  have ha1 : a' < 1 := by linarith
  have haγ : 8.4 * a' < γ := by linarith
  -- the first polygon that is too fine
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℝ, ∀ K, Y K = 2 * Real.sin (Real.pi / (2 * K)) ^ 2 := ⟨_, fun _ => rfl⟩
  have hex : ∃ K : ℕ, 3 ≤ K ∧ 2 * Y K ≤ a' := by
    obtain ⟨n, hn⟩ := exists_nat_gt (3 + Real.pi ^ 2 / a')
    have hq : 0 < Real.pi ^ 2 / a' := by positivity
    have hn3 : (3 : ℝ) < n := by linarith
    refine ⟨n, by exact_mod_cast hn3.le, ?_⟩
    have hn0 : (0 : ℝ) < n := by linarith
    have h3 : Real.sin (Real.pi / (2 * n)) ≤ Real.pi / (2 * n) := Real.sin_le (by positivity)
    have h4 : 0 ≤ Real.sin (Real.pi / (2 * n)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (div_le_self hpi.le (by linarith))
    have h5 := pow_le_pow_left₀ h4 h3 2
    have h6 : 4 * (Real.pi / (2 * n)) ^ 2 = Real.pi ^ 2 / n ^ 2 := by ring
    have h7 : Real.pi ^ 2 / n ^ 2 ≤ a' := by
      have h8 : Real.pi ^ 2 / a' < n := by linarith
      rw [div_lt_iff₀ ha0] at h8
      rw [div_le_iff₀ (by positivity)]
      have h9 : a' * n * 1 ≤ a' * n * n := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    rw [hY]; linarith
  obtain ⟨hK3, hKle⟩ := Nat.find_spec hex
  obtain ⟨N, hN⟩ : ∃ N, N = Nat.find hex := ⟨_, rfl⟩
  rw [← hN] at hK3 hKle
  have hY3 : Y 3 = 1 / 2 := by
    have e : Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 := by push_cast; ring
    rw [hY, e, Real.sin_pi_div_six]; norm_num
  have hN4 : 4 ≤ N := by
    rcases Nat.lt_or_ge N 4 with h | h
    · have h2 : N = 3 := by omega
      rw [h2, hY3] at hKle; linarith
    · exact h
  obtain ⟨K, hK⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  have hK3 : 3 ≤ K := by omega
  have hmin : a' < 2 * Y K := by
    refine lt_of_not_le fun h => ?_
    exact Nat.find_min hex (m := K) (by omega) ⟨hK3, h⟩
  have hKr : (3 : ℝ) ≤ K := by exact_mod_cast hK3
  have hconc : ∀ {r x : ℝ}, 0 ≤ r → r ≤ 1 → 0 ≤ x → x ≤ Real.pi → r * Real.sin x ≤ Real.sin (r * x) := by
    intro r x hr0 hr1 hx0 hxpi
    have := strictConcaveOn_sin_Icc.concaveOn.2
      (⟨hx0, hxpi⟩ : x ∈ Set.Icc 0 Real.pi) (⟨le_refl _, hpi.le⟩ : (0 : ℝ) ∈ Set.Icc 0 Real.pi)
      hr0 (by linarith : 0 ≤ 1 - r) (by ring)
    simpa only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero] using this
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 1 / K := ⟨_, rfl⟩
  have hvK : v * K = 1 := by rw [hv]; field_simp
  have hv0 : 0 < v := by rw [hv]; positivity
  have hv1 : v ≤ 1 / 3 := by rw [hv]; exact one_div_le_one_div_of_le (by norm_num) hKr
  -- lower bound for `Y K`
  have hlowY : 4.5 * v ^ 2 ≤ Y K := by
    have b1 := hconc (r := 3 * v) (x := Real.pi / 6) (by linarith) (by linarith) (by positivity) (by linarith)
    have b2 : 3 * v * (Real.pi / 6) = Real.pi / (2 * K) := by rw [hv]; field_simp; ring
    rw [b2, Real.sin_pi_div_six] at b1
    have b3 := pow_le_pow_left₀ (by positivity) b1 2
    rw [hY]; linarith
  -- comparison with the next polygon
  have hnext : Y K ≤ (1 + v) ^ 2 * (a' / 2) := by
    have hK1 : (0 : ℝ) < K + 1 := by linarith
    have b1 := hconc (r := K / (K + 1)) (x := Real.pi / (2 * K)) (by positivity) (by rw [div_le_one hK1]; linarith)
      (by positivity) (div_le_self hpi.le (by linarith))
    have b2 : (K : ℝ) / (K + 1) * (Real.pi / (2 * K)) = Real.pi / (2 * ((K + 1 : ℕ) : ℝ)) := by push_cast; field_simp; ring
    rw [b2] at b1
    have b0 : 0 ≤ Real.sin (Real.pi / (2 * K)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (div_le_self hpi.le (by linarith))
    have b3 := pow_le_pow_left₀ (mul_nonneg (by positivity) b0) b1 2
    rw [hK, hY] at hKle
    have b4 : (1 + v) * (K / (K + 1)) = 1 := by rw [hv]; field_simp
    have b5 : Real.sin (Real.pi / (2 * K)) ^ 2 = (1 + v) ^ 2 * (K / (K + 1) * Real.sin (Real.pi / (2 * K))) ^ 2 := by
      calc _ = ((1 + v) * (K / (K + 1))) ^ 2 * Real.sin (Real.pi / (2 * K)) ^ 2 := by rw [b4]; ring
        _ = _ := by ring
    have b6 := mul_le_mul_of_nonneg_left b3 (sq_nonneg (1 + v))
    have b7 := mul_le_mul_of_nonneg_left hKle (sq_nonneg (1 + v))
    rw [hY, b5]; linarith
  have hYhalf : Y K ≤ 1 / 2 := by
    have hsm : Real.sin (Real.pi / (2 * K)) ≤ Real.sin (Real.pi / 6) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · have : 0 < Real.pi / (2 * K) := by positivity
        linarith
      · linarith
      · exact div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
    have b0 : 0 ≤ Real.sin (Real.pi / (2 * K)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (div_le_self hpi.le (by linarith))
    rw [Real.sin_pi_div_six] at hsm
    have := pow_le_pow_left₀ b0 hsm 2
    rw [hY]; linarith
  refine ⟨K, by omega, Y K, hY K, ?_, ?_⟩
  · have b1 : γ * μ / 3 < 2 * Y K - (1 - β) := by linarith
    have b2 : 3 * (2 * Y K - (1 - β)) ≤ 2 * (2 - Y K) * (2 * Y K - (1 - β)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have b1 := choice_real hv0 hv1 hlowY hnext hYhalf ha0
    have b2 : (1 - β) * (1 - 2 * Y K) ≤ a' * (1 - 2 * Y K) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have b3 := mul_le_mul_of_nonneg_left (add_le_add_left b2 (2 * Y K)) (by linarith : 0 ≤ 2 * (2 - Y K))
    linarith

/-- Interpolation data for every setting in the region. -/
lemma regC_cyc {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) {p : ℝ × ℝ} (hp : p ∈ regC μ) :
    ∃ (X V : ℕ → ℝ) (r M : ℝ), Cyc μ p X V r M := by
  obtain ⟨β, γ⟩ := p
  obtain ⟨hγ, hb1, hb2, hc, hs⟩ := regC_facts h0 h1 hp
  obtain ⟨K, hK, y, hy, hl, hu⟩ := regC_K h0 h1 hp
  obtain ⟨c1, c2⟩ := slope_conditions hK hγ hy hl hu
  have hpi := Real.pi_pos
  have hK1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hθ0 : 0 < 2 * Real.pi / K := by positivity
  have hθ1 : 2 * Real.pi / K ≤ Real.pi := by rw [div_le_iff₀ (by linarith)]; linarith [mul_le_mul_of_nonneg_left hK1 hpi.le]
  have hcos : Real.cos (2 * Real.pi / K) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hθ1 hθ0
    rwa [Real.cos_zero] at this
  have hsin : 0 ≤ Real.sin (2 * Real.pi / K) := Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le hθ1
  refine exists_cyc (K := K) (by omega) h0 (by linarith) (div_pos (mul_pos (by linarith) (by linarith)) hγ)
    (div_nonneg (mul_nonneg (by linarith) hsin) hγ.le) ?_ ?_ c1 c2
  · field_simp
  · field_simp

end Tuning
