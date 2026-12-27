import Polygon
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! Inside the resonant region heavy ball follows a rotating orbit, stably in the starting point and in `(β, γ)`. -/

namespace Tuning
open InnerProductSpace Complex Filter Topology

/-- `1 - cos(2π/K)` can be placed in any window `[0.2048 a, 0.32 a)`, `0 < a < 4`. -/
lemma exists_K {a : ℝ} (h0 : 0 < a) (h4 : a < 4) :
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

/-- Denominator of the orbit amplitude. -/
noncomputable def den (K : ℕ) (μ : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((1 + p.1 - p.2 * μ : ℝ) : ℂ) - om K - (p.1 : ℂ) * (starRingEnd ℂ) (om K)

/-- Amplitude of the rotating orbit `z ω^t`. -/
noncomputable def amp (K : ℕ) (μ : ℝ) (p : ℝ × ℝ) : ℂ := ((p.2 * (1 - μ) : ℝ) : ℂ) / den K μ p

lemma om_mul_conj (K : ℕ) : om K * (starRingEnd ℂ) (om K) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_om]; simp

lemma amp_rec {K : ℕ} {μ : ℝ} {p : ℝ × ℝ} (hD : den K μ p ≠ 0) :
    amp K μ p * om K ^ 2 = ((1 + p.1 - p.2 * μ : ℝ) : ℂ) * (amp K μ p * om K)
      - (p.1 : ℂ) * amp K μ p - ((p.2 * (1 - μ) : ℝ) : ℂ) * om K := by
  have h1 : amp K μ p * den K μ p = ((p.2 * (1 - μ) : ℝ) : ℂ) := div_mul_cancel₀ _ hD
  have h2 := om_mul_conj K
  rw [← h1, den]
  linear_combination (-(p.1 : ℂ) * amp K μ p) * h2

/-- The resonant region. -/
def region (μ : ℝ) : Set (ℝ × ℝ) :=
  {p | 35.67 * μ ≤ 1 - p.1 ∧ 8.9 * (1 - p.1) ≤ p.2 ∧ p.2 ≤ 2 * (1 + p.1)}

/-- The arithmetic behind the choice of the polygon. -/
lemma orbit_scalar {μ d γ G s : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) (hd0 : 0 < d)
    (e2 : 8.9 * d ≤ γ) (hγ4 : γ < 4) (hG1 : 0.999 * γ ≤ G) (hs1 : s < 0.32 * G) (hs2 : 0.2048 * G ≤ s) :
    0 < (2 - d) * s - γ * μ ∧
      ((2 - d) * s - γ * μ) ^ 2 + d ^ 2 * (s * (2 - s)) < G * (2 * (s - d) - γ * μ) := by
  have hγ0 : 0 < γ := by linarith
  have hG0 : 0 < G := by linarith
  have hs0 : 0 < s := by linarith
  have hds : 1.8 * d ≤ s := by linarith
  have hd1 : d ≤ 1 / 2 := by linarith
  have hγμ' : γ * μ ≤ 0.001 * γ := by
    have := mul_le_mul_of_nonneg_left h1 hγ0.le
    linarith
  have hγμ0 : 0 < γ * μ := mul_pos hγ0 h0
  have hγμ : γ * μ ≤ s / 100 := by linarith
  have hds2 : d * s ≤ 1 / 2 * s := mul_le_mul_of_nonneg_right hd1 hs0.le
  have hA0 : 0 < (2 - d) * s - γ * μ := by linarith
  refine ⟨hA0, ?_⟩
  have hA2 : ((2 - d) * s - γ * μ) ^ 2 ≤ ((2 - d) * s) ^ 2 :=
    pow_le_pow_left₀ hA0.le (by linarith) 2
  have q1 : ((2 - d) * s) ^ 2 + d ^ 2 * (s * (2 - s)) = 4 * s ^ 2 - 4 * d * s ^ 2 + 2 * d ^ 2 * s := by
    ring
  have q2 : 0 ≤ (2 * d * s) * (2 * s - d) := mul_nonneg (by positivity) (by linarith)
  have q3 : 2 * s - 0.22597 * G ≤ 2 * (s - d) - γ * μ := by linarith
  have q4 : G * (2 * s - 0.22597 * G) ≤ G * (2 * (s - d) - γ * μ) :=
    mul_le_mul_of_nonneg_left q3 hG0.le
  have q5 : 0 ≤ (s - 0.2048 * G) * (0.32 * G - s) := mul_nonneg (by linarith) (by linarith)
  have q6 : 0 < G * (0.3646 * G - s) := mul_pos hG0 (by linarith)
  have q8 : 0 < G * G := mul_pos hG0 hG0
  have q7 : 4 * s ^ 2 < G * (2 * s - 0.22597 * G) := by linarith
  linarith

/-- In the region some polygon admits the orbit, strictly inside the normal cones. -/
lemma exists_orbit {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) {p : ℝ × ℝ} (hp : p ∈ region μ) :
    ∃ K : ℕ, 2 ≤ K ∧ den K μ p ≠ 0 ∧ 0 < marg K (amp K μ p) := by
  obtain ⟨β, γ⟩ := p
  obtain ⟨e1, e2, e3⟩ := hp
  simp only at e1 e2 e3
  set d : ℝ := 1 - β with hd
  have hd0 : 0 < d := by linarith
  have hγ0 : 0 < γ := by linarith
  have hγ4 : γ < 4 := by linarith
  set G : ℝ := γ * (1 - μ) with hG
  have hG1 : 0.999 * γ ≤ G := by rw [hG]; nlinarith
  have hG2 : G < 4 := by rw [hG]; nlinarith
  have hG0 : 0 < G := by linarith
  obtain ⟨K, hK4, hs1, hs2⟩ := exists_K hG0 hG2
  refine ⟨K, by omega, ?_⟩
  set c : ℝ := Real.cos (2 * Real.pi / K) with hc
  set s : ℝ := 1 - c with hs
  have hs0 : 0 < s := by linarith
  obtain ⟨hA0', hcond'⟩ := orbit_scalar h0 h1 hd0 e2 hγ4 hG1 hs1 hs2
  set A : ℝ := (2 - d) * s - γ * μ with hA
  have hA0 : 0 < A := hA0'
  have hcond : A ^ 2 + d ^ 2 * (s * (2 - s)) < G * (2 * (s - d) - γ * μ) := hcond'
  clear hcond' hA0'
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
    rw [om, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hs2']
  have hre : (den K μ (β, γ)).re = A := by
    rw [den, hom]; simp [hA, hs, hd]; ring
  have him : (den K μ (β, γ)).im = -(d * (2 * sn * cs)) := by
    rw [den, hom]; simp [hd]; ring
  have hD : den K μ (β, γ) ≠ 0 := by
    intro h; rw [h] at hre; simp at hre; linarith
  refine ⟨hD, ?_⟩
  set N : ℝ := A ^ 2 + (d * (2 * sn * cs)) ^ 2 with hN
  have hN0 : 0 < N := by positivity
  have hns : Complex.normSq (den K μ (β, γ)) = N := by
    rw [Complex.normSq_apply, hre, him, hN]; ring
  have hzre : (amp K μ (β, γ)).re = G * A / N := by
    rw [amp, Complex.div_re, hns, hre]; simp [hG]
  have hzim : (amp K μ (β, γ)).im = G * (d * (2 * sn * cs)) / N := by
    rw [amp, Complex.div_im, hns, him]; simp [hG]; ring
  have hNs : N = A ^ 2 + d ^ 2 * (s * (2 - s)) := by
    have : (2 * sn * cs) ^ 2 = s * (2 - s) := by
      rw [hs, hc2]
      have : sn ^ 2 = 1 - cs ^ 2 := by linarith
      calc (2 * sn * cs) ^ 2 = 4 * sn ^ 2 * cs ^ 2 := by ring
        _ = _ := by rw [this]; ring
    rw [hN, mul_pow, this]
  have hB : 0 ≤ G * (d * (2 * sn * cs)) / N := by positivity
  unfold marg
  rw [hzre, hzim, abs_of_nonneg hB, ← hsn, ← hcs]
  have : (G * A / N - 1) * sn - G * (d * (2 * sn * cs)) / N * cs
      = sn * (G * (2 * (s - d) - γ * μ) - N) / N := by
    have h2 : 2 * (s - d) - γ * μ = A - d * (2 * cs ^ 2) := by rw [hA, hs, hc2]; ring
    rw [h2]; field_simp; ring
  rw [this]
  refine div_pos (mul_pos hsn0 ?_) hN0
  rw [hNs]; linarith

/-- Energy of the linearised motion does not grow. -/
lemma energy {l β : ℝ} (_hl0 : 0 ≤ l) (hβ : β ^ 2 ≤ 1 - l) (e d : ℂ) :
    (1 - l) * ‖β • d - l • e‖ ^ 2 + l * ‖e + (β • d - l • e)‖ ^ 2
      ≤ (1 - l) * ‖d‖ ^ 2 + l * ‖e‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have h1 : 0 ≤ (1 - l - β ^ 2) * (d.re ^ 2 + d.im ^ 2) := by
    apply mul_nonneg (by linarith); positivity
  have h2 : 0 ≤ l ^ 2 * (e.re ^ 2 + e.im ^ 2) := by positivity
  nlinarith

/-- The orbit is followed for ever by all nearby starts. -/
lemma tube {K : ℕ} (hK : 2 ≤ K) {P : ℂ → ℂ} (hP : ∀ x, P x ∈ poly K)
    (hPv : ∀ x, ∀ w ∈ poly K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) {μ β γ m ε : ℝ}
    (hD : den K μ (β, γ) ≠ 0) (hl0 : 0 < γ * μ) (hβ : β ^ 2 ≤ 1 - γ * μ)
    (hm : 0 < m) (hmarg : 2 * m ≤ marg K (amp K μ (β, γ))) (hεm : ε ≤ m)
    (hε : 5 * ε ^ 2 ≤ γ * μ * m ^ 2) {x₀ x₁ : ℂ}
    (h0 : ‖x₀ - amp K μ (β, γ)‖ ≤ ε) (h1 : ‖x₁ - amp K μ (β, γ) * om K‖ ≤ ε) (t : ℕ) :
    ‖hb (fun x => μ • x + (1 - μ) • P x) β γ x₀ x₁ t - amp K μ (β, γ) * om K ^ t‖ ≤ m := by
  set z := amp K μ (β, γ) with hz
  set X := hb (fun x => μ • x + (1 - μ) • P x) β γ x₀ x₁ with hX
  set e : ℕ → ℂ := fun t => X t - z * om K ^ t with he
  set l := γ * μ with hl
  have hl1 : 0 ≤ 1 - l := by nlinarith [sq_nonneg β]
  have hstep : ∀ t, ‖e (t + 1)‖ ≤ m → e (t + 2) = e (t + 1) + (β • (e (t + 1) - e t) - l • e (t + 1)) := by
    intro t ht
    have hpv : P (X (t + 1)) = om K ^ (t + 1) := by
      apply proj_vertex hK hP hPv (z := z)
      have : ‖X (t + 1) - z * om K ^ (t + 1)‖ ≤ m := ht
      linarith
    have hrec := amp_rec hD
    rw [← hz] at hrec
    have hXr : X (t + 2) = X (t + 1) + β • (X (t + 1) - X t)
        - γ • (μ • X (t + 1) + (1 - μ) • P (X (t + 1))) := by rw [hX]; rfl
    simp only [he]
    rw [hXr, hpv]
    simp only [Complex.real_smul, hl]
    push_cast at hrec ⊢
    linear_combination (-(om K ^ t)) * hrec
  have hW : ∀ t, (1 - l) * ‖e (t + 1) - e t‖ ^ 2 + l * ‖e (t + 1)‖ ^ 2 ≤ 5 * ε ^ 2 := by
    intro t
    have hsmall : ∀ t, (1 - l) * ‖e (t + 1) - e t‖ ^ 2 + l * ‖e (t + 1)‖ ^ 2 ≤ 5 * ε ^ 2 →
        ‖e (t + 1)‖ ≤ m := by
      intro t ht
      have h2 : 0 ≤ (1 - l) * ‖e (t + 1) - e t‖ ^ 2 := by positivity
      have h3 : l * ‖e (t + 1)‖ ^ 2 ≤ l * m ^ 2 := by linarith
      exact le_of_sq_le_sq (le_of_mul_le_mul_left h3 hl0) hm.le
    induction t with
    | zero =>
      have a0 : ‖e 0‖ ≤ ε := by simpa [he, hX, hb] using h0
      have a1 : ‖e 1‖ ≤ ε := by simpa [he, hX, hb] using h1
      have a2 : ‖e (0 + 1) - e 0‖ ≤ 2 * ε := (norm_sub_le _ _).trans (by simpa using by linarith)
      have a3 : ‖e (0 + 1) - e 0‖ ^ 2 ≤ (2 * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a2 2
      have a4 : ‖e (0 + 1)‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by simpa using a1) 2
      nlinarith [sq_nonneg ε]
    | succ n ih =>
      have h5 := hstep n (hsmall n ih)
      have h6 := energy (l := l) (β := β) hl0.le hβ (e (n + 1)) (e (n + 1) - e n)
      rw [show n + 1 + 1 = n + 2 from rfl, h5, add_sub_cancel_left]
      exact h6.trans ih
  rcases t with _ | n
  · have a0 : ‖e 0‖ ≤ ε := by simpa [he, hX, hb] using h0
    exact a0.trans hεm
  · have ht := hW n
    have h2 : 0 ≤ (1 - l) * ‖e (n + 1) - e n‖ ^ 2 := by positivity
    have h3 : l * ‖e (n + 1)‖ ^ 2 ≤ l * m ^ 2 := by linarith
    exact le_of_sq_le_sq (le_of_mul_le_mul_left h3 hl0) hm.le

lemma big_of_marg {K : ℕ} (hK : 2 ≤ K) {z : ℂ} {m : ℝ} (hm0 : 0 < m) (h : 2 * m ≤ marg K z) :
    1 + 2 * m ≤ ‖z‖ := by
  have h2 := Complex.abs_re_le_norm z
  have h3 := le_abs_self z.re
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hpi := Real.pi_pos
  have hα0 : 0 < Real.pi / K := by positivity
  have hα2 : Real.pi / K ≤ Real.pi / 2 := div_le_div_of_nonneg_left hpi.le (by norm_num) hK2
  have hsn0 : 0 < Real.sin (Real.pi / K) := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hsn1 := Real.sin_le_one (Real.pi / K)
  have hcs0 : 0 ≤ Real.cos (Real.pi / K) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hα2
  have h4 : 0 ≤ |z.im| * Real.cos (Real.pi / K) := by positivity
  have h5 : 2 * m ≤ (z.re - 1) * Real.sin (Real.pi / K) := by
    unfold marg at h; linarith
  have h6 : 0 ≤ z.re - 1 := by
    by_contra hh
    push_neg at hh
    have := mul_neg_of_neg_of_pos hh hsn0
    linarith
  have h7 : (z.re - 1) * Real.sin (Real.pi / K) ≤ (z.re - 1) * 1 := mul_le_mul_of_nonneg_left hsn1 h6
  linarith

/-- Around every setting of the region, one polygon and one ball of starts keep heavy ball away from the minimiser. -/
lemma local_failure {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) {p : ℝ × ℝ} (hp : p ∈ region μ) :
    ∃ K : ℕ, ∃ z : ℂ, ∃ ε : ℝ, 0 < ε ∧ 2 ≤ K ∧ ∀ᶠ p' in 𝓝 p, p' ∈ region μ →
      ∀ P : ℂ → ℂ, (∀ x, P x ∈ poly K) → (∀ x, ∀ w ∈ poly K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) →
      ∀ x₀ x₁ : ℂ, ‖x₀ - z‖ < ε → ‖x₁ - z * om K‖ < ε →
      ∀ t, 1 ≤ ‖hb (fun x => μ • x + (1 - μ) • P x) p'.1 p'.2 x₀ x₁ t‖ := by
  obtain ⟨K, hK, hD, hmg⟩ := exists_orbit h0 h1 hp
  set z := amp K μ p with hz
  set m := marg K z / 4 with hm
  have hm0 : 0 < m := by positivity
  -- `λ = γ μ ≥ 317 μ²` on the region
  obtain ⟨ε, hε0, hεm, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ m ∧ 5 * (2 * ε) ^ 2 ≤ 317 * μ ^ 2 * m ^ 2 := by
    refine ⟨min (m / 2) (μ * m), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · have := min_le_left (m / 2) (μ * m); linarith
    · have h2 := min_le_right (m / 2) (μ * m)
      have h3 : 0 ≤ min (m / 2) (μ * m) := le_min (by positivity) (by positivity)
      have h4 : (min (m / 2) (μ * m)) ^ 2 ≤ (μ * m) ^ 2 := pow_le_pow_left₀ h3 h2 2
      nlinarith [sq_nonneg (μ * m)]
  have hdenc : Continuous (fun p : ℝ × ℝ => den K μ p) := by
    unfold den; fun_prop
  have hcont : ContinuousAt (fun p : ℝ × ℝ => amp K μ p) p := by
    unfold amp
    exact ContinuousAt.div (by fun_prop) hdenc.continuousAt hD
  refine ⟨K, z, ε, hε0, hK, ?_⟩
  have ev1 : ∀ᶠ p' in 𝓝 p, den K μ p' ≠ 0 := hdenc.continuousAt.eventually_ne hD
  have ev2 : ∀ᶠ p' in 𝓝 p, ‖amp K μ p' - z‖ < ε := by
    have := hcont.eventually (Metric.ball_mem_nhds z hε0)
    filter_upwards [this] with p' hp'
    simpa [dist_eq_norm] using hp'
  filter_upwards [ev1, ev2] with p' hD' hz' hp' P hP hPv x₀ x₁ hx₀ hx₁ t
  obtain ⟨β, γ⟩ := p'
  obtain ⟨e1, e2, e3⟩ := hp'
  simp only at e1 e2 e3
  have hγ0 : 0 < γ := by linarith
  have hl0 : 317 * μ ^ 2 ≤ γ * μ := by nlinarith
  have hβ : β ^ 2 ≤ 1 - γ * μ := by nlinarith
  have hmarg' : 2 * m ≤ marg K (amp K μ (β, γ)) := by
    have := marg_close hK (z := z) (z' := amp K μ (β, γ))
    linarith
  have a0 : ‖x₀ - amp K μ (β, γ)‖ ≤ 2 * ε := by
    have : x₀ - amp K μ (β, γ) = (x₀ - z) - (amp K μ (β, γ) - z) := by ring
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)
  have a1 : ‖x₁ - amp K μ (β, γ) * om K‖ ≤ 2 * ε := by
    have : x₁ - amp K μ (β, γ) * om K = (x₁ - z * om K) - (amp K μ (β, γ) - z) * om K := by ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_om, mul_one]; linarith
  have key := tube hK hP hPv hD' (lt_of_lt_of_le (by positivity) hl0) hβ hm0 hmarg'
    hεm (hε.trans (mul_le_mul_of_nonneg_right hl0 (by positivity))) a0 a1 t
  have hbig : 1 + 2 * m ≤ ‖amp K μ (β, γ)‖ := big_of_marg hK hm0 hmarg'
  have h7 : ‖amp K μ (β, γ)‖ = ‖amp K μ (β, γ) * om K ^ t‖ := by rw [norm_mul, norm_om_pow, mul_one]
  have h8 := norm_sub_norm_le (amp K μ (β, γ) * om K ^ t)
    (hb (fun x => μ • x + (1 - μ) • P x) β γ x₀ x₁ t)
  rw [norm_sub_rev] at h8
  show 1 ≤ ‖hb (fun x => μ • x + (1 - μ) • P x) β γ x₀ x₁ t‖
  linarith

end Tuning
