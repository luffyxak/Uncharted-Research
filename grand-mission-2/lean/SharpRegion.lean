import Spiral

/-! The sharp constant 8: which settings are slow on a quadratic, and why every other setting has a decaying polygon spiral
with ratio `1 - 8μ`. -/

namespace Tuning
open InnerProductSpace Complex Filter Topology

/-- Settings that are not slow on one of the two quadratics (`ρ = 1 - 8μ`). -/
def region8 (μ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ≤ (1 - 8 * μ) ^ 2 ∧ 8 * ((1 - 8 * μ) ^ 2 - p.1) + 64 * μ * (1 - 8 * μ) ≤ p.2 * (1 - 8 * μ) ∧ p.2 ≤ 2 * (1 + p.1)}

lemma region8_facts {μ β γ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) (hp : (β, γ) ∈ region8 μ) :
    0 < γ ∧ γ < 4 ∧ 1 / 2 ≤ β ∧ β ≤ (1 - 8 * μ) ^ 2 ∧ 64 * μ ≤ γ := by
  obtain ⟨e1, e2, e3⟩ := hp
  simp only at e1 e2 e3
  have a1 : (1 - 8 * μ) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have a2 : (1 - 8 * μ) ^ 2 < 1 := by nlinarith
  have hρ : 0.992 ≤ 1 - 8 * μ := by linarith
  have a3 : 64 * μ * (1 - 8 * μ) ≤ γ * (1 - 8 * μ) := by linarith
  have a4 : 64 * μ ≤ γ := le_of_mul_le_mul_right a3 (by linarith)
  have hγ : 0 < γ := by linarith
  have a5 : γ * (1 - 8 * μ) ≤ γ := by nlinarith
  have a6 : 0.984 ≤ (1 - 8 * μ) ^ 2 := by nlinarith
  refine ⟨hγ, by linarith, by nlinarith, e1, a4⟩

lemma region8_compact {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) : IsCompact (region8 μ) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := ((1 : ℝ), (4 : ℝ))))
  · have c1 : IsClosed {p : ℝ × ℝ | p.1 ≤ (1 - 8 * μ) ^ 2} := isClosed_le (by fun_prop) (by fun_prop)
    have c2 : IsClosed {p : ℝ × ℝ | 8 * ((1 - 8 * μ) ^ 2 - p.1) + 64 * μ * (1 - 8 * μ) ≤ p.2 * (1 - 8 * μ)} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c3 : IsClosed {p : ℝ × ℝ | p.2 ≤ 2 * (1 + p.1)} := isClosed_le (by fun_prop) (by fun_prop)
    exact c1.inter (c2.inter c3)
  · rintro ⟨β, γ⟩ hp
    obtain ⟨a1, a2, a3, a4, a5⟩ := region8_facts h0 h1 hp
    have a6 : (1 - 8 * μ) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    exact ⟨⟨by simp only; linarith, a1.le⟩, ⟨by simp only; linarith, a2.le⟩⟩

/-- Outside the region one of the quadratics `λ = μ`, `λ = 1` is slow. -/
lemma outside_region8 {μ β γ q : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) (hq0 : 0 < q)
    (hq : q < 1 - 8 * μ) (hout : (β, γ) ∉ region8 μ)
    {k : ℝ} (hk : q < k) {x₀ x₁ y₀ y₁ : ℂ} (hx : k * ‖x₀‖ ≤ ‖x₁‖) (hx1 : x₁ ≠ 0) (hy : k * ‖y₀‖ ≤ ‖y₁‖) (hy1 : y₁ ≠ 0)
    (C : ℝ) :
    (∃ t, C * q ^ t < ‖hb (fun z : ℂ => (μ : ℝ) • z) β γ x₀ x₁ t‖) ∨
    (∃ t, C * q ^ t < ‖hb (fun z : ℂ => (1 : ℝ) • z) β γ y₀ y₁ t‖) := by
  have hq1 : q < 1 := by linarith
  have recμ : ∀ (l : ℝ) (z₀ z₁ : ℂ) (t : ℕ), hb (fun z : ℂ => l • z) β γ z₀ z₁ (t + 2)
      = ((1 + β - γ * l : ℝ) : ℂ) * hb (fun z : ℂ => l • z) β γ z₀ z₁ (t + 1)
        - (β : ℂ) * hb (fun z : ℂ => l • z) β γ z₀ z₁ t := by
    intro l z₀ z₁ t
    simp only [hb, Complex.real_smul]; push_cast; ring
  have rec1 : ∀ t : ℕ, hb (fun z : ℂ => (1 : ℝ) • z) β γ y₀ y₁ (t + 2)
      = ((1 + β - γ : ℝ) : ℂ) * hb (fun z : ℂ => (1 : ℝ) • z) β γ y₀ y₁ (t + 1)
        - (β : ℂ) * hb (fun z : ℂ => (1 : ℝ) • z) β γ y₀ y₁ t := by
    intro t
    have := recμ 1 y₀ y₁ t
    rwa [mul_one] at this
  by_cases hg : γ ≤ 2 * (1 + β)
  · by_cases hb1 : β ≤ (1 - 8 * μ) ^ 2
    · left
      have hg16 : γ * (1 - 8 * μ) < 8 * ((1 - 8 * μ) ^ 2 - β) + 64 * μ * (1 - 8 * μ) := by
        by_contra hh; exact hout ⟨hb1, not_lt.1 hh, hg⟩
      have key : (1 - 8 * μ) ^ 2 - (1 + β - γ * μ) * (1 - 8 * μ) + β ≤ 0 := by
        have e1 : (1 - 8 * μ) ^ 2 - (1 + β - γ * μ) * (1 - 8 * μ) + β
            = μ * (γ * (1 - 8 * μ) - (8 * ((1 - 8 * μ) ^ 2 - β) + 64 * μ * (1 - 8 * μ))) := by ring
        rw [e1]
        exact mul_nonpos_of_nonneg_of_nonpos h0.le (by linarith)
      obtain ⟨r, s, hrs, hrs', -, hr⟩ := real_roots key
      refine real_root_slow (r := r) (s := s) (fun t => ?_) hk (by simpa [hb] using hx)
        (by simpa [hb] using hx1) hq0 (lt_of_lt_of_le (by linarith) (le_abs_self r)) C
      rw [hrs, hrs']; exact recμ μ x₀ x₁ t
    · right
      refine big_product_slow (a := 1 + β - γ) (b := β) (fun t => rec1 t) hk (by simpa [hb] using hy)
        (by simpa [hb] using hy1) hq0 (lt_of_lt_of_le ?_ (le_abs_self β)) C
      have h5 : q ^ 2 ≤ (1 - 8 * μ) ^ 2 := pow_le_pow_left₀ hq0.le hq.le 2
      linarith
  · right
    have key : (-1 : ℝ) ^ 2 - (1 + β - γ) * (-1) + β ≤ 0 := by linarith
    obtain ⟨r, s, hrs, hrs', hs, -⟩ := real_roots key
    refine real_root_slow (r := s) (s := r) (fun t => ?_) hk (by simpa [hb] using hy)
        (by simpa [hb] using hy1) hq0 ?_ C
    · rw [add_comm s r, mul_comm s r, hrs, hrs']; exact rec1 t
    · rw [abs_of_nonpos (by linarith)]; linarith

/-- What the choice of the polygon must achieve, with `s = 1 - cos(2π/K)`: every admissible real part `y` of the denominator is close to `G/2`. -/
def GoodK (μ γ G s : ℝ) : Prop :=
  0 < s ∧ s ≤ 1 ∧ ∀ y : ℝ, (2 - 16 * μ - γ / 8) * s - μ * γ ≤ y → y ≤ 2 * s → (G / 2 - y) ^ 2 < s * (6 + s) / 64 * G ^ 2 + 8 * μ * G

lemma goodK_of_bounds {μ γ G s lo hi c : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) (hγ : 0 < γ) (hG : G = γ * (1 - μ))
    (hlo : 0 < lo) (hs1 : lo ≤ s) (hs2 : s ≤ hi) (hhi : hi ≤ 1) (hc0 : 0 ≤ c) (hc : c ^ 2 ≤ lo * (6 + lo) / 64)
    (hup : 2 * hi ≤ (1 / 2 + c) * G) (hdn : (1 / 2 - c + 0.12525 * hi + 0.001002) * G + 0.016 * hi ≤ 2 * lo) : GoodK μ γ G s := by
  have hG0 : 0 < G := by rw [hG]; exact mul_pos hγ (by linarith)
  have hγG : γ ≤ 1.002 * G := by rw [hG]; nlinarith
  refine ⟨by linarith, by linarith, fun y hy1 hy2 => ?_⟩
  have a1 : γ / 8 * s ≤ 0.12525 * G * hi := by
    have := mul_le_mul (by linarith : γ / 8 ≤ 0.12525 * G) hs2 (by linarith) (by positivity)
    linarith
  have a2 : μ * γ ≤ 0.001002 * G := by
    have := mul_le_mul_of_nonneg_right h1 hγ.le
    linarith
  have a3 : 16 * μ * s ≤ 0.016 * hi := by
    have := mul_le_mul (by linarith : 16 * μ ≤ 0.016) hs2 (by linarith) (by norm_num)
    linarith
  have b1 : G / 2 - y ≤ c * G := by linarith
  have b2 : -(c * G) ≤ G / 2 - y := by linarith
  have b3 : (G / 2 - y) ^ 2 ≤ (c * G) ^ 2 := sq_le_sq' b2 b1
  have b4 : c ^ 2 * G ^ 2 ≤ s * (6 + s) / 64 * G ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg G)
    nlinarith
  have b5 : 0 < 8 * μ * G := by positivity
  nlinarith

lemma sin_sq_twelve : Real.sin (Real.pi / 12) ^ 2 = (2 - Real.sqrt 3) / 4 := by
  have h1 := Real.cos_sq (Real.pi / 12)
  have h2 : 2 * (Real.pi / 12) = Real.pi / 6 := by ring
  rw [h2, Real.cos_pi_div_six] at h1
  have h3 := Real.sin_sq_add_cos_sq (Real.pi / 12)
  linarith

lemma sqrt_three_bounds : 1.73205 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.7320509 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

/-- The arithmetic for small steps. -/
lemma goodK_small_real {μ γ G s i y : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) (hγ : 0 < γ) (hG1 : G ≤ 0.45) (hG0 : 0 < G)
    (hγG : γ ≤ 1.002 * G) (hKlt : s < G / 4) (hi0 : 0 < i) (hi1 : i ≤ 1 / 13) (hs0 : 0 < s)
    (hs1 : (1 - i) ^ 2 * (G / 4) ≤ s) (hs2 : 19.29 * i ^ 2 ≤ s) (hy1 : (2 - 16 * μ - γ / 8) * s - μ * γ ≤ y) (hy2 : y ≤ 2 * s) :
    (G / 2 - y) ^ 2 < s * (6 + s) / 64 * G ^ 2 + 8 * μ * G := by
  have hD0 : 0 ≤ G / 2 - y := by linarith
  have c1 : γ / 8 * s ≤ 0.12525 * G * (G / 4) :=
    mul_le_mul (by linarith : γ / 8 ≤ 0.12525 * G) hKlt.le hs0.le (by positivity)
  have c2 : 16 * μ * s ≤ 16 * μ * (G / 4) := mul_le_mul_of_nonneg_left hKlt.le (by linarith)
  have c3 : μ * γ ≤ μ * (1.002 * G) := mul_le_mul_of_nonneg_left hγG h0.le
  have hD1 : G / 2 - y ≤ G * (i + 0.0313125 * G + 5.002 * μ) := by
    have := mul_pos hG0 (pow_pos hi0 2)
    linarith
  have hD2 := pow_le_pow_left₀ hD0 hD1 2
  have hGs : G ≤ 4.7 * s := by
    have : (12 / 13) ^ 2 * (G / 4) ≤ (1 - i) ^ 2 * (G / 4) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) 2) (by linarith)
    linarith
  have hGG : G * G ≤ 0.45 * G := mul_le_mul_of_nonneg_right hG1 hG0.le
  have hj2 : (0.0313125 * G) ^ 2 ≤ 0.0025 * s := by linarith
  have hij : (i + 0.0313125 * G) ^ 2 ≤ 0.09 * s := by
    linarith [sq_nonneg (i - 5 * (0.0313125 * G))]
  have d1 : (i + 0.0313125 * G + 5.002 * μ) ^ 2 ≤ 0.09 * s + 1.1 * μ := by
    have e1 : i + 0.0313125 * G ≤ 0.1 := by linarith
    have e2 := mul_le_mul_of_nonneg_right e1 h0.le
    have e3 := mul_le_mul_of_nonneg_right h1 h0.le
    linarith
  have d2 := mul_le_mul_of_nonneg_left d1 (sq_nonneg G)
  have d3 := mul_le_mul_of_nonneg_right hGG h0.le
  have d4 : 0 < μ * G := mul_pos h0 hG0
  have hfin : 0.09 * s * G ^ 2 < s * (6 + s) / 64 * G ^ 2 := by
    apply mul_lt_mul_of_pos_right _ (by positivity)
    linarith [mul_pos hs0 hs0]
  rw [mul_pow] at hD2
  linarith

/-- Small steps: the first polygon with `1 - cos(2π/K) < G/4` works. -/
lemma goodK_small {μ γ G : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) (hγ : 0 < γ) (hG : G = γ * (1 - μ)) (hG1 : G ≤ 0.45) :
    ∃ K : ℕ, 4 ≤ K ∧ GoodK μ γ G (1 - Real.cos (2 * Real.pi / K)) := by
  classical
  have hG0 : 0 < G := by rw [hG]; exact mul_pos hγ (by linarith)
  have hγG : γ ≤ 1.002 * G := by rw [hG]; nlinarith
  have hpi := Real.pi_pos
  have hex : ∃ K : ℕ, 4 ≤ K ∧ 1 - Real.cos (2 * Real.pi / K) < G / 4 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (4 + 8 * Real.pi ^ 2 / G)
    have hq : 0 < 8 * Real.pi ^ 2 / G := by positivity
    have hn4 : (4 : ℝ) < n := by linarith
    have hn0 : (0 : ℝ) < n := by linarith
    refine ⟨n, by exact_mod_cast hn4.le, ?_⟩
    have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / n)
    have h2 : (2 * Real.pi / n) ^ 2 / 2 < G / 4 := by
      have h3 : 8 * Real.pi ^ 2 / G < n := by linarith
      rw [div_lt_iff₀ hG0] at h3
      have h5 : (2 * Real.pi / n) ^ 2 / 2 = 2 * Real.pi ^ 2 / n ^ 2 := by ring
      rw [h5, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  obtain ⟨hK4, hKlt⟩ := Nat.find_spec hex
  set K := Nat.find hex with hKdef
  refine ⟨K, hK4, ?_⟩
  have half : ∀ n : ℝ, 1 - Real.cos (2 * Real.pi / n) = 2 * Real.sin (Real.pi / n) ^ 2 := by
    intro n
    have : 2 * Real.pi / n = 2 * (Real.pi / n) := by ring
    rw [this, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi / n)]
  obtain ⟨t1, t2⟩ := sqrt_three_bounds
  have hconc : ∀ {r y : ℝ}, 0 ≤ r → r ≤ 1 → 0 ≤ y → y ≤ Real.pi → r * Real.sin y ≤ Real.sin (r * y) := by
    intro r y hr0 hr1 hy0 hypi
    have := strictConcaveOn_sin_Icc.concaveOn.2
      (⟨hy0, hypi⟩ : y ∈ Set.Icc 0 Real.pi) (⟨le_refl _, hpi.le⟩ : (0 : ℝ) ∈ Set.Icc 0 Real.pi)
      hr0 (by linarith : 0 ≤ 1 - r) (by ring)
    simpa only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero] using this
  -- K is at least 13
  have hK13 : 13 ≤ K := by
    by_contra hh
    push_neg at hh
    have hK0 : (4 : ℝ) ≤ K := by exact_mod_cast hK4
    have hK12 : (K : ℝ) ≤ 12 := by exact_mod_cast (by omega : K ≤ 12)
    have a1 : Real.sin (Real.pi / 12) ≤ Real.sin (Real.pi / K) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · have : 0 < Real.pi / 12 := by positivity
        linarith
      · exact div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
      · exact div_le_div_of_nonneg_left hpi.le (by linarith) hK12
    have a2 : 0 ≤ Real.sin (Real.pi / 12) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    have a3 := pow_le_pow_left₀ a2 a1 2
    rw [sin_sq_twelve] at a3
    rw [half] at hKlt
    linarith
  have hKr : (13 : ℝ) ≤ K := by exact_mod_cast hK13
  have hmin := Nat.find_min hex (m := K - 1) (by omega)
  have hprev : G / 4 ≤ 1 - Real.cos (2 * Real.pi / ((K - 1 : ℕ) : ℝ)) := by
    by_contra hh
    exact hmin ⟨by omega, not_le.1 hh⟩
  have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [half, hcast] at hprev
  set s := 1 - Real.cos (2 * Real.pi / K) with hs
  have hsS : s = 2 * Real.sin (Real.pi / K) ^ 2 := half K
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i = 1 / K := ⟨_, rfl⟩
  have hi0 : 0 < i := by rw [hi]; positivity
  have hi1 : i ≤ 1 / 13 := by rw [hi]; exact one_div_le_one_div_of_le (by norm_num) hKr
  clear_value s
  -- lower bound of `s` by the previous polygon
  have hs1 : (1 - i) ^ 2 * (G / 4) ≤ s := by
    have b1 := hconc (r := 1 - i) (y := Real.pi / ((K : ℝ) - 1)) (by linarith) (by linarith)
      (div_nonneg hpi.le (by linarith)) (div_le_self hpi.le (by linarith))
    have b2 : (1 - i) * (Real.pi / ((K : ℝ) - 1)) = Real.pi / K := by
      rw [hi]; field_simp [show (K : ℝ) - 1 ≠ 0 by linarith, show (K : ℝ) ≠ 0 by linarith]; ring
    rw [b2] at b1
    have b3 : 0 ≤ Real.sin (Real.pi / ((K : ℝ) - 1)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg hpi.le (by linarith)) (div_le_self hpi.le (by linarith))
    have b4 := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1 - i) b3) b1 2
    rw [hsS]
    have b5 := mul_le_mul_of_nonneg_left hprev (sq_nonneg (1 - i))
    linarith
  -- `1/K² ≤ s/19.29`
  have hs2 : 19.29 * i ^ 2 ≤ s := by
    have b1 := hconc (r := 12 * i) (y := Real.pi / 12) (by linarith) (by linarith) (by positivity) (by linarith)
    have b2 : 12 * i * (Real.pi / 12) = Real.pi / K := by rw [hi]; field_simp; ring
    rw [b2] at b1
    have b3 : 0 ≤ Real.sin (Real.pi / 12) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    have b4 := pow_le_pow_left₀ (by positivity) b1 2
    rw [mul_pow, sin_sq_twelve] at b4
    rw [hsS]
    have b5 := mul_le_mul_of_nonneg_left t2 (sq_nonneg i)
    linarith [sq_nonneg i]
  have hs0 : 0 < s := by linarith [pow_pos hi0 2]
  exact ⟨hs0, by linarith, fun y hy1 hy2 => goodK_small_real h0 h1 hγ hG1 hG0 hγG hKlt hi0 hi1 hs0 hs1 hs2 hy1 hy2⟩

/-- Some polygon always works. -/
lemma exists_goodK {μ γ G : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) (hγ : 0 < γ) (hG : G = γ * (1 - μ)) (hG4 : G ≤ 4) :
    ∃ K : ℕ, 4 ≤ K ∧ GoodK μ γ G (1 - Real.cos (2 * Real.pi / K)) := by
  rcases le_or_lt G 0.45 with h | h
  · exact goodK_small h0 h1 hγ hG h
  rcases le_or_lt G 0.61 with h2 | h2
  · refine ⟨12, by norm_num, ?_⟩
    have e : (2 * Real.pi / ((12 : ℕ) : ℝ)) = Real.pi / 6 := by push_cast; ring
    rw [e, Real.cos_pi_div_six]
    obtain ⟨t1, t2⟩ := sqrt_three_bounds
    exact goodK_of_bounds (lo := 0.13397) (hi := 0.13398) (c := 0.1131) h0 h1 hγ hG (by norm_num) (by linarith) (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  rcases le_or_lt G 0.88 with h3 | h3
  · refine ⟨10, by norm_num, ?_⟩
    have e : (2 * Real.pi / ((10 : ℕ) : ℝ)) = Real.pi / 5 := by push_cast; ring
    rw [e, Real.cos_pi_div_five]
    have t1 : 2.236 ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
    have t2 : Real.sqrt 5 ≤ 2.2361 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    exact goodK_of_bounds (lo := 0.19097) (hi := 0.191) (c := 0.1358) h0 h1 hγ hG (by norm_num) (by linarith) (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  rcases le_or_lt G 1.4 with h4 | h4
  · refine ⟨8, by norm_num, ?_⟩
    have e : (2 * Real.pi / ((8 : ℕ) : ℝ)) = Real.pi / 4 := by push_cast; ring
    rw [e, Real.cos_pi_div_four]
    have t1 : 1.4142 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have t2 : Real.sqrt 2 ≤ 1.41422 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    exact goodK_of_bounds (lo := 0.29289) (hi := 0.2929) (c := 0.1696) h0 h1 hγ hG (by norm_num) (by linarith) (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  rcases le_or_lt G 2.5 with h5 | h5
  · refine ⟨6, by norm_num, ?_⟩
    have e : (2 * Real.pi / ((6 : ℕ) : ℝ)) = Real.pi / 3 := by push_cast; ring
    rw [e, Real.cos_pi_div_three]
    exact goodK_of_bounds (lo := 0.5) (hi := 0.5) (c := 0.225) h0 h1 hγ hG (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  · refine ⟨4, by norm_num, ?_⟩
    have e : (2 * Real.pi / ((4 : ℕ) : ℝ)) = Real.pi / 2 := by push_cast; ring
    rw [e, Real.cos_pi_div_two]
    exact goodK_of_bounds (lo := 1) (hi := 1) (c := 0.33) h0 h1 hγ hG (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)

/-- Denominator and amplitude of a spiral of ratio `ρ`. -/
noncomputable def denr (K : ℕ) (μ ρ : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((1 + p.1 - p.2 * μ : ℝ) : ℂ) - (ρ : ℂ) * om K - ((p.1 / ρ : ℝ) : ℂ) * (starRingEnd ℂ) (om K)

noncomputable def ampr (K : ℕ) (μ ρ : ℝ) (p : ℝ × ℝ) : ℂ := ((p.2 * (1 - μ) : ℝ) : ℂ) / denr K μ ρ p

lemma ampr_rec {K : ℕ} {μ ρ : ℝ} {p : ℝ × ℝ} (hρ : ρ ≠ 0) (hD : denr K μ ρ p ≠ 0) :
    ampr K μ ρ p * ((ρ : ℂ) * om K) ^ 2 = ((1 + p.1 - p.2 * μ : ℝ) : ℂ) * (ampr K μ ρ p * ((ρ : ℂ) * om K))
      - (p.1 : ℂ) * ampr K μ ρ p - ((p.2 * (1 - μ) : ℝ) : ℂ) * ((ρ : ℂ) * om K) := by
  have h1 : ampr K μ ρ p * denr K μ ρ p = ((p.2 * (1 - μ) : ℝ) : ℂ) := div_mul_cancel₀ _ hD
  have hunit : om K * (starRingEnd ℂ) (om K) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_om]; simp
  have hm : ((p.1 / ρ : ℝ) : ℂ) * (ρ : ℂ) = (p.1 : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hρ]
  have hd : denr K μ ρ p = ((1 + p.1 - p.2 * μ : ℝ) : ℂ) - (ρ : ℂ) * om K - ((p.1 / ρ : ℝ) : ℂ) * (starRingEnd ℂ) (om K) := rfl
  rw [← h1, hd]
  linear_combination (-(ampr K μ ρ p) * (p.1 : ℂ)) * hunit + (-(ampr K μ ρ p) * om K * (starRingEnd ℂ) (om K)) * hm

/-- The arithmetic inside the sharp region. -/
lemma orbit8_real {μ G s τ R : ℝ} (h0 : 0 < μ) (hG0 : 0 < G) (hs0 : 0 < s) (hs1 : s ≤ 1) (hτ0 : 0 ≤ τ) (hT : 8 * τ + 60 * μ ≤ G)
    (hdev : (G / 2 - R) ^ 2 < s * (6 + s) / 64 * G ^ 2 + 8 * μ * G) :
    G * τ * (2 - s) < G * R - (R ^ 2 + τ ^ 2 * (s * (2 - s))) := by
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

/-- **The sharp region.** For every setting that is not slow on a quadratic some polygon has a spiral of ratio `1 - 8μ`,
strictly inside the normal cones. -/
lemma exists_orbit8 {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) {p : ℝ × ℝ} (hp : p ∈ region8 μ) :
    ∃ K : ℕ, 4 ≤ K ∧ denr K μ (1 - 8 * μ) p ≠ 0 ∧ 0 < marg K (ampr K μ (1 - 8 * μ) p) := by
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
  have hF : G * τ * (2 - s) < G * R - (R ^ 2 + τ ^ 2 * (s * (2 - s))) :=
    orbit8_real h0 hG0 hs0 (by linarith) hτ0 hT hdev
  have hR0 : 0 < R := by
    by_contra hh
    push_neg at hh
    have a1 : 0 ≤ G * τ * (2 - s) := mul_nonneg (by positivity) (by linarith)
    have a2 : G * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hG0.le hh
    have a3 : 0 ≤ R ^ 2 + τ ^ 2 * (s * (2 - s)) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg hs0.le (by linarith)))
    linarith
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
  refine div_pos (mul_pos hsn0 ?_) hN0
  rw [hNs]; linarith

end Tuning
