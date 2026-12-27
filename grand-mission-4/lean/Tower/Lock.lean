import Scalar

/-! The lock: from the centre of the polygon, after the two pushes, the plane part of the orbit stays within
`S² h / 9` of the point `S ω^t`, for every friction `a ≤ S h²/24`. -/

namespace Tuning
open Complex

set_option maxHeartbeats 1000000 in
/-- A two-term recursion whose first difference is almost `β` times the start: bounded for ever. -/
lemma homog_bound {D : ℕ → ℂ} {a σ M δ : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (σ0 : 0 < σ) (hσ : σ ^ 2 ≤ a)
    (rec : ∀ n, D (n + 2) = ((2 - a - σ ^ 2 : ℝ) : ℂ) * D (n + 1) - ((1 - a : ℝ) : ℂ) * D n)
    (h0 : ‖D 0‖ ≤ M) (h1 : ‖D 1 - ((1 - a : ℝ) : ℂ) * D 0‖ ≤ δ) (n : ℕ) :
    ‖D n‖ ≤ 3 * M + 2 * δ / a ∨ ‖D n‖ ≤ 3 * M + δ + δ / σ := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans h0
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans h1
  rcases le_or_lt (4 * (1 - a)) ((2 - a - σ ^ 2) ^ 2) with hd | hd
  · -- real roots
    left
    obtain ⟨r, s, h2, h3, h4, h5⟩ := real_roots (a := 2 - a - σ ^ 2) (b := 1 - a) (z := (2 - a - σ ^ 2) / 2) (by nlinarith)
    have hs0 : 0 ≤ s := by
      by_contra hh; push_neg at hh
      have : 0 < r := by nlinarith
      have := mul_neg_of_pos_of_neg this hh
      linarith
    have hs1 : a / 2 ≤ 1 - s := by nlinarith [sq_nonneg σ]
    have hr1 : r ≤ 1 := by
      have : (1 - r) * (1 - s) = σ ^ 2 := by linear_combination h3 - h2
      by_contra hh; push_neg at hh
      have := mul_neg_of_neg_of_pos (by linarith : 1 - r < 0) (by linarith : 0 < 1 - s)
      nlinarith [sq_nonneg σ]
    have hr0 : 0 ≤ r := by nlinarith
    have hA : ((2 - a - σ ^ 2 : ℝ) : ℂ) = r + s := by rw [← h2]; push_cast; ring
    have hB : ((1 - a : ℝ) : ℂ) = r * s := by rw [← h3]; push_cast; ring
    have p0 : ‖D 1 - (s : ℂ) * D 0‖ ≤ (1 - s) * M + δ := by
      have e : D 1 - (s : ℂ) * D 0 = (D 1 - ((1 - a : ℝ) : ℂ) * D 0) + ((-(s * (1 - r)) : ℝ) : ℂ) * D 0 := by rw [hB]; push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg (mul_nonneg hs0 (by linarith))]
      have k1 : s * (1 - r) ≤ 1 - s := by nlinarith
      have := mul_le_mul k1 h0 (norm_nonneg _) (by linarith)
      linarith
    have p : ∀ n, ‖D (n + 1) - (s : ℂ) * D n‖ ≤ (1 - s) * M + δ := by
      intro n
      induction n with
      | zero => exact p0
      | succ n ih =>
        have e : D (n + 1 + 1) - (s : ℂ) * D (n + 1) = (r : ℂ) * (D (n + 1) - (s : ℂ) * D n) := by
          rw [show n + 1 + 1 = n + 2 from rfl, rec, hA, hB]; ring
        rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
        have := mul_le_mul hr1 ih (norm_nonneg _) zero_le_one
        linarith
    have fin : ‖D n‖ ≤ M + 2 * δ / a := by
      have hM' : 0 ≤ 2 * δ / a := by positivity
      induction n with
      | zero => linarith
      | succ n ih =>
        have e : D (n + 1) = (s : ℂ) * D n + (D (n + 1) - (s : ℂ) * D n) := by ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
        have k1 := mul_le_mul_of_nonneg_left ih hs0
        have k2 := p n
        have k3 : δ ≤ (1 - s) * (2 * δ / a) := by
          have : a / 2 * (2 * δ / a) = δ := by field_simp; ring
          have := mul_le_mul_of_nonneg_right hs1 hM'
          linarith
        linarith
    linarith
  · -- complex roots: energy
    right
    have hσ1 : σ ^ 2 ≤ 1 := hσ.trans a1
    have haσ : a ≤ 2 * σ := by
      refine le_of_not_lt fun hh => ?_
      have k1 : (2 * σ) ^ 2 < (a + σ ^ 2) ^ 2 := pow_lt_pow_left₀ (by linarith [sq_nonneg σ]) (by linarith) two_ne_zero
      linarith
    have E : ∀ n, (1 - σ ^ 2) * ‖D (n + 1) - D n‖ ^ 2 + σ ^ 2 * ‖D (n + 1)‖ ^ 2 ≤ (1 - σ ^ 2) * ‖D 1 - D 0‖ ^ 2 + σ ^ 2 * ‖D 1‖ ^ 2 := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        refine le_trans ?_ ih
        have e1 : D (n + 1 + 1) - D (n + 1) = ((1 - a : ℝ) : ℂ) * (D (n + 1) - D n) - ((σ ^ 2 : ℝ) : ℂ) * D (n + 1) := by
          rw [show n + 1 + 1 = n + 2 from rfl, rec]; push_cast; ring
        have e2 : D (n + 1 + 1) = D (n + 1) + (((1 - a : ℝ) : ℂ) * (D (n + 1) - D n) - ((σ ^ 2 : ℝ) : ℂ) * D (n + 1)) := by rw [← e1]; ring
        rw [e1, e2]
        generalize D (n + 1) = X
        generalize hV : X - D n = V
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        have k : 0 ≤ (1 - σ ^ 2 - (1 - a) ^ 2) * (V.re * V.re + V.im * V.im) := by
          apply mul_nonneg _ (by nlinarith [mul_self_nonneg V.re, mul_self_nonneg V.im])
          nlinarith
        have k2 : 0 ≤ (σ ^ 2) ^ 2 * (X.re * X.re + X.im * X.im) := by
          apply mul_nonneg (by positivity) (by nlinarith [mul_self_nonneg X.re, mul_self_nonneg X.im])
        linarith
    have v0 : ‖D 1 - D 0‖ ≤ a * M + δ := by
      have e : D 1 - D 0 = (D 1 - ((1 - a : ℝ) : ℂ) * D 0) + ((-a : ℝ) : ℂ) * D 0 := by push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg a0.le]
      have := mul_le_mul_of_nonneg_left h0 a0.le
      linarith
    have d1 : ‖D 1‖ ≤ M + δ := by
      have e : D 1 = (D 1 - ((1 - a : ℝ) : ℂ) * D 0) + ((1 - a : ℝ) : ℂ) * D 0 := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have := mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 1 - a)
      nlinarith
    rcases n with _ | n
    · have : 0 ≤ δ / σ := by positivity
      linarith
    have k := E n
    have hdσ : δ / σ * σ = δ := by field_simp
    have b1 : σ * ‖D (n + 1)‖ ≤ σ * (3 * M + δ + δ / σ) := by
      apply le_of_sq_le_sq _ (by positivity)
      have c1 : 0 ≤ (1 - σ ^ 2) * ‖D (n + 1) - D n‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have c2 : (1 - σ ^ 2) * ‖D 1 - D 0‖ ^ 2 ≤ (2 * σ * M + δ) ^ 2 := by
        have c3 : ‖D 1 - D 0‖ ≤ 2 * σ * M + δ := v0.trans (by nlinarith)
        have c4 := pow_le_pow_left₀ (norm_nonneg _) c3 2
        nlinarith [sq_nonneg σ, sq_nonneg ‖D 1 - D 0‖]
      have c5 : σ ^ 2 * ‖D 1‖ ^ 2 ≤ (σ * (M + δ)) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d1 2) (sq_nonneg _)
      have c6 : (σ * (3 * M + δ + δ / σ)) = (2 * σ * M + δ) + σ * (M + δ) := by linear_combination hdσ
      rw [c6, mul_pow]
      have c7 : 0 ≤ (2 * σ * M + δ) * (σ * (M + δ)) := by positivity
      nlinarith
    exact le_of_mul_le_mul_left b1 σ0

set_option maxHeartbeats 1000000 in
/-- The lock. `ω = (k + i h)²`; `a` friction, `g` step times `μ`. -/
theorem lock {h k S a g : ℝ} (h0 : 0 < h) (hk : h ^ 2 + k ^ 2 = 1) (h2 : h ^ 2 ≤ 1 / 2) (S1 : 7 / 5 ≤ S) (S2 : S ≤ 63 / 20)
    (a0 : 0 < a) (ha : a ≤ S * h ^ 2 / 24) (g0 : 0 < g) (hg : g ≤ a * (S * h ^ 2) / 99) {ω : ℂ} (hω : ω = ⟨1 - 2 * h ^ 2, 2 * h * k⟩)
    {u : ℕ → ℂ} (u0 : u 0 = (S : ℂ) * ω) (u1 : u 1 = (S : ℂ) * (ω ^ 2 - ((a + g : ℝ) : ℂ) * ω))
    (rec : ∀ n, u (n + 2) = u (n + 1) + ((1 - a : ℝ) : ℂ) * (u (n + 1) - u n) - (g : ℂ) * u (n + 1) - ((4 * h ^ 2 * S : ℝ) : ℂ) * ω ^ (n + 2)) (n : ℕ) :
    ∃ w : ℂ, u n = (S + w) * ω ^ (n + 1) ∧ ‖w‖ ≤ S ^ 2 * h / 9 := by
  have Sh : S * h ^ 2 ≤ 63 / 40 := by nlinarith
  have a1 : a ≤ 1 / 15 := by linarith
  have ga : g ≤ a := by nlinarith
  have h1 : h ≤ 71 / 100 := by nlinarith
  have k1 : k ^ 2 ≤ 1 := by nlinarith [sq_nonneg h]
  -- unit rotation
  have ωn : ω * (starRingEnd ℂ) ω = 1 := by
    rw [hω]; apply Complex.ext <;> simp <;> nlinarith
  have ωu : ‖ω‖ = 1 := by
    have : Complex.normSq ω = 1 := by exact_mod_cast (Complex.mul_conj ω).symm.trans ωn
    rw [Complex.normSq_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have ω0 : ω ≠ 0 := by intro hh; rw [hh] at ωu; simp at ωu
  set c := (starRingEnd ℂ) ω with hc
  -- the rotating point
  set P : ℂ := ⟨a / 2 + g / (4 * h ^ 2), a * k / (2 * h)⟩ with hP
  have gh : g / (4 * h ^ 2) ≤ a * S / 396 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have gh0 : 0 ≤ g / (4 * h ^ 2) := by positivity
  have hPn : ‖P‖ ≤ S * h / 47 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hP]
    simp only
    have e1 : a / 2 + g / (4 * h ^ 2) ≤ (1.02 * h) * (a / (2 * h)) := by
      have : (1.02 * h) * (a / (2 * h)) = 0.51 * a := by field_simp; ring
      rw [this]; nlinarith
    have e2 : a / (2 * h) ≤ S * h / 48 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have e3 : a * k / (2 * h) = k * (a / (2 * h)) := by ring
    have e4 : 0 ≤ a / (2 * h) := by positivity
    rw [e3]
    set v := a / (2 * h)
    have e5 : (a / 2 + g / (4 * h ^ 2)) * (a / 2 + g / (4 * h ^ 2)) ≤ (1.02 * h * v) * (1.02 * h * v) := mul_self_le_mul_self (by positivity) e1
    have e6 : v ^ 2 ≤ (S * h / 48) ^ 2 := pow_le_pow_left₀ e4 e2 2
    have e7 : (1.02 * h * v) * (1.02 * h * v) + k * v * (k * v) ≤ 1.021 * v ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg v)]
    nlinarith
  have Shs : S * h / 47 ≤ 1 / 20 := by nlinarith
  have hQ : 19 / 20 ≤ ‖1 - P‖ := by
    have := norm_sub_norm_le (1 : ℂ) P
    rw [norm_one] at this; linarith
  have hQ0 : (1 - P) ≠ 0 := by intro hh; rw [hh, norm_zero] at hQ; norm_num at hQ
  set z : ℂ := S / (1 - P) with hz
  have hz1 : z * (1 - P) = S := by rw [hz]; field_simp
  have hzS : ‖z - S‖ ≤ S ^ 2 * h / 44 := by
    have e : z - S = z * P := by linear_combination hz1
    have hzn : ‖z‖ ≤ S * (20 / 19) := by
      rw [hz, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_le_iff₀ (by linarith)]
      nlinarith
    rw [e, norm_mul]
    have := mul_le_mul hzn hPn (norm_nonneg _) (by positivity)
    refine this.trans ?_
    have : 0 ≤ S ^ 2 * h := by positivity
    nlinarith
  -- the defining equation of `z`
  have hzeq : z * (((2 - a - g : ℝ) : ℂ) - ω - ((1 - a : ℝ) : ℂ) * c) = ((4 * h ^ 2 * S : ℝ) : ℂ) := by
    have e : (((2 - a - g : ℝ) : ℂ) - ω - ((1 - a : ℝ) : ℂ) * c) = ((4 * h ^ 2 : ℝ) : ℂ) * (1 - P) := by
      rw [hc, hω, hP]
      apply Complex.ext
      · simp only [Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re, Complex.conj_re, Complex.one_re]; field_simp; ring
      · simp only [Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, Complex.conj_im, Complex.one_im]; field_simp; ring
    rw [e]
    have : z * (((4 * h ^ 2 : ℝ) : ℂ) * (1 - P)) = ((4 * h ^ 2 : ℝ) : ℂ) * (z * (1 - P)) := by ring
    rw [this, hz1]; push_cast; ring
  set D : ℕ → ℂ := fun n => u n - z * ω ^ (n + 1) with hD
  have recD : ∀ n, D (n + 2) = ((2 - a - (Real.sqrt g) ^ 2 : ℝ) : ℂ) * D (n + 1) - ((1 - a : ℝ) : ℂ) * D n := by
    intro n
    simp only [hD]
    rw [Real.sq_sqrt g0.le, rec, ← hzeq]
    have e : ω ^ (n + 2 + 1) = ω ^ (n + 1) * (ω * ω) := by ring
    have e2 : ω ^ (n + 1 + 1) = ω ^ (n + 1) * ω := by ring
    rw [e, e2]
    push_cast
    linear_combination ((1 - (a : ℂ)) * z * ω ^ (n + 1)) * ωn
  -- start of the difference
  have hD0 : ‖D 0‖ ≤ S ^ 2 * h / 44 := by
    have e : D 0 = -((z - S) * ω) := by simp only [hD, u0]; ring
    rw [e, norm_neg, norm_mul, ωu, mul_one]; exact hzS
  have hω1 : ‖c - 1‖ = 2 * h := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hc, hω]
    simp; nlinarith
  have hcne : c - 1 ≠ 0 := by intro hh; rw [hh, norm_zero] at hω1; linarith
  have hD1 : ‖D 1 - ((1 - a : ℝ) : ℂ) * D 0‖ ≤ 53 / 100 * (g * S / h) := by
    -- `(D₁ - β D₀)(c - 1) = - g ω (S c + (z - S))`
    have e : (D 1 - ((1 - a : ℝ) : ℂ) * D 0) * (c - 1) = -((g : ℂ) * (ω * (S * c + (z - S)))) := by
      simp only [hD, u0, u1]
      have hS : (S : ℂ) * ((4 * h ^ 2 : ℝ) : ℂ) = S * (2 - ω - c) := by
        rw [hc, hω]; congr 1; apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat] <;> ring
      have h5 : z * (((2 - a - g : ℝ) : ℂ) - ω - ((1 - a : ℝ) : ℂ) * c) = S * (2 - ω - c) := by
        rw [hzeq, ← hS]; push_cast; ring
      push_cast at h5 ⊢
      linear_combination (-ω) * h5 + (S * ω - z * ω) * ωn
    have h6 : ‖D 1 - ((1 - a : ℝ) : ℂ) * D 0‖ * (2 * h) ≤ g * (S + S ^ 2 * h / 44) := by
      rw [← hω1, ← norm_mul, e, norm_neg, norm_mul, norm_mul, ωu, one_mul, Complex.norm_real, Real.norm_of_nonneg g0.le]
      apply mul_le_mul_of_nonneg_left _ g0.le
      refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) hzS)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hc, Complex.norm_conj, ωu, mul_one]
    have h7 : S ^ 2 * h / 44 ≤ S * (3 / 50) := by nlinarith
    have h8 : ‖D 1 - ((1 - a : ℝ) : ℂ) * D 0‖ * (2 * h) ≤ 53 / 100 * (g * S / h) * (2 * h) := by
      have : 53 / 100 * (g * S / h) * (2 * h) = g * (S * (53 / 50)) := by field_simp; ring
      rw [this]
      refine h6.trans (mul_le_mul_of_nonneg_left (by linarith) g0.le)
    exact le_of_mul_le_mul_right h8 (by positivity)
  have hb := homog_bound (D := D) (σ := Real.sqrt g) a0 (by linarith) (Real.sqrt_pos.2 g0) (by rw [Real.sq_sqrt g0.le]; exact ga) recD hD0 hD1 n
  have ShP : 0 < S ^ 2 * h := by positivity
  have hbound : ‖D n‖ ≤ S ^ 2 * h * (3 / 44 + 1 / 60) := by
    rcases hb with hb | hb
    · refine hb.trans ?_
      have : 2 * (53 / 100 * (g * S / h)) / a ≤ S ^ 2 * h / 60 := by
        rw [div_le_iff₀ a0]
        have e : 2 * (53 / 100 * (g * S / h)) = 53 / 50 * S * (g / h) := by ring
        have e1 : g / h ≤ a * (S * h) / 99 := by rw [div_le_iff₀ h0]; linarith
        rw [e]
        have := mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ 53 / 50 * S)
        nlinarith [mul_pos ShP a0]
      linarith
    · refine hb.trans ?_
      have g2 : g ≤ (S * h ^ 2 / 48) ^ 2 := by
        have := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ S * h ^ 2)
        nlinarith [sq_nonneg (S * h ^ 2)]
      have s1 : Real.sqrt g ≤ S * h ^ 2 / 48 := Real.sqrt_le_iff.2 ⟨by positivity, g2⟩
      have e1 : 53 / 100 * (g * S / h) ≤ S ^ 2 * h / 2000 := by
        have : g / h ≤ a * (S * h) / 99 := by rw [div_le_iff₀ h0]; linarith
        have e : 53 / 100 * (g * S / h) = 53 / 100 * S * (g / h) := by ring
        rw [e]
        have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 53 / 100 * S)
        nlinarith [mul_le_mul_of_nonneg_left a1 ShP.le]
      have e2 : 53 / 100 * (g * S / h) / Real.sqrt g ≤ S ^ 2 * h / 90 := by
        have s0 := Real.sqrt_pos.2 g0
        rw [div_le_iff₀ s0]
        have e : g = Real.sqrt g * Real.sqrt g := (Real.mul_self_sqrt g0.le).symm
        have e3 : g / h ≤ Real.sqrt g * (S * h / 48) := by
          rw [div_le_iff₀ h0]; nth_rewrite 1 [e]; nlinarith
        have e4 : 53 / 100 * (g * S / h) = 53 / 100 * S * (g / h) := by ring
        rw [e4]
        have := mul_le_mul_of_nonneg_left e3 (by linarith : 0 ≤ 53 / 100 * S)
        nlinarith [mul_pos ShP s0]
      linarith
  refine ⟨(z - S) + D n * c ^ (n + 1), ?_, ?_⟩
  · have e : c ^ (n + 1) * ω ^ (n + 1) = 1 := by rw [← mul_pow, mul_comm, ωn, one_pow]
    simp only [hD]
    linear_combination (-(u n - z * ω ^ (n + 1))) * e
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hc, Complex.norm_conj, ωu, one_pow, mul_one]
    linarith

end Tuning
