import Const.Growth

/-! One piece of the finite-time theorem: a function on `ℂ × ℂ` on which heavy ball, started at rest, grows like `(1+γ/32)^t`
for all settings close to a given one. -/

namespace Tuning.Const
open InnerProductSpace

set_option maxHeartbeats 1600000 in
/-- **Local growth from rest.** -/
lemma spiral_piece {μ β₀ γ₀ L : ℝ} (h0 : 0 < μ) (hμ : μ ≤ 1 / 1000) (hL : L = Real.log (1 / μ)) (hL1 : 1 ≤ L)
    (hγ : 140000 * L ^ 2 * μ ≤ γ₀) (hγμ : 10 ^ 7 * μ ≤ γ₀) (hγ1 : γ₀ ≤ 4.2) (hβ1 : 1 - γ₀ / 64 ≤ β₀) (hβ2 : β₀ ≤ 1 + γ₀ / 64)
    (hβ : β₀ ≤ 1 ∨ (β₀ - 1) ^ 2 ≤ 96 * γ₀ * μ) (H : ℕ) :
    ∃ (f : V → ℝ) (g : V → V) (a : V), IsClass μ 1 f g ∧ g 0 = 0 ∧ ‖a‖ = 1 ∧
      ∀ β γ : ℝ, |β - β₀| ≤ μ ^ 7 → |γ - γ₀| ≤ μ ^ 7 → ∀ t, 1 ≤ t → t ≤ H → μ ^ 4 * (1 + γ₀ / 32) ^ t ≤ ‖hb g β γ a a t‖ := by
  have hγ0 : 0 < γ₀ := by linarith [mul_pos (by norm_num : (0 : ℝ) < 10 ^ 7) h0]
  obtain ⟨K, hK, hs, z, hrec, hz3, hu1, hu2, hcone⟩ := exists_spiral h0 hμ hγ0 hγ1 hβ1 hβ2
  have hμ1 : μ ≤ 1 / 2000000 := by linarith
  set x : ℝ := γ₀ / 32 with hx
  set ρ : ℝ := 1 + x with hρ
  have hx0 : 0 < x := by rw [hx]; positivity
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : ρ ≤ 1.13125 := by rw [hρ, hx]; linarith
  clear_value ρ x
  have hG0 : 0 < γ₀ * (1 - μ) := mul_pos hγ0 (by linarith)
  have hp1 : ∀ t : ℕ, 1 ≤ ρ ^ t := fun t => one_le_pow₀ hρ1
  have hp0 : ∀ t : ℕ, 0 < ρ ^ t := fun t => pow_pos hρ0 t
  set w : ℂ := (ρ : ℂ) * om K with hw
  have hwn : ∀ t : ℕ, ‖w ^ t‖ = ρ ^ t := by
    intro t
    rw [hw, mul_pow, norm_mul, norm_om_pow, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  set u := (z - 1).re with hu
  have hz1 : 1.4 ≤ ‖z‖ := by
    have h1 := Complex.abs_re_le_norm z
    have h2 := le_abs_self z.re
    have h3 : u = z.re - 1 := by rw [hu]; simp
    linarith
  clear_value u w
  -- the first gradient
  obtain ⟨h, hh⟩ : ∃ h : ℂ, ((γ₀ * (1 - μ) : ℝ) : ℂ) * h = z * w - z * w ^ 2 - ((γ₀ * μ : ℝ) : ℂ) * (z * w) := by
    refine ⟨(z * w - z * w ^ 2 - ((γ₀ * μ : ℝ) : ℂ) * (z * w)) / ((γ₀ * (1 - μ) : ℝ) : ℂ), ?_⟩
    rw [mul_div_cancel₀]; exact_mod_cast hG0.ne'
  have hzw : ‖z * w‖ ≤ 3.4 := by
    have h1 := hwn 1
    rw [pow_one, pow_one] at h1
    rw [norm_mul, h1]
    linarith [mul_le_mul hz3 hρ2 hρ0.le (by norm_num : (0 : ℝ) ≤ 3)]
  have hhn : ‖h‖ ≤ 16 / γ₀ := by
    have h1 := congrArg norm hh
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hG0.le] at h1
    have h2 : ‖z * w - z * w ^ 2 - ((γ₀ * μ : ℝ) : ℂ) * (z * w)‖ ≤ 3.4 + 3.9 + 0.1 := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hzw ?_)) ?_)
      · have h3 := hwn 2
        rw [norm_mul, h3]
        have : ρ ^ 2 ≤ 1.28 := by have := pow_le_pow_left₀ hρ0.le hρ2 2; linarith
        linarith [mul_le_mul hz3 this (sq_nonneg ρ) (by norm_num : (0 : ℝ) ≤ 3)]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have : γ₀ * μ ≤ 4.2 * (1 / 1000) := mul_le_mul hγ1 hμ h0.le (by norm_num)
        linarith [mul_le_mul this hzw (norm_nonneg (z * w)) (by norm_num)]
    rw [le_div_iff₀ hγ0]
    have h3 : 1 / 2 * γ₀ * ‖h‖ ≤ γ₀ * (1 - μ) * ‖h‖ :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left (by linarith : μ ≤ 1 / 2) hγ0.le]) (norm_nonneg h)
    linarith
  -- the extra coordinate
  set k : ℝ := μ + (1 - μ) * μ with hk
  set g₀ : ℝ := γ₀ * k with hg₀
  have hk1 : μ ≤ k := by rw [hk]; linarith [mul_nonneg (by linarith : 0 ≤ 1 - μ) h0.le]
  have hk2 : k ≤ 2 * μ := by rw [hk]; linarith [sq_nonneg μ]
  have hg1 : γ₀ * μ ≤ g₀ := mul_le_mul_of_nonneg_left hk1 hγ0.le
  have hg2 : g₀ ≤ 2 * γ₀ * μ := by rw [hg₀]; linarith [mul_le_mul_of_nonneg_left hk2 hγ0.le]
  have hγμ0 : 0 < γ₀ * μ := mul_pos hγ0 h0
  have hg0 : 0 ≤ g₀ := by linarith
  set Λ : ℝ := 10 / (γ₀ * μ) ^ 2 with hΛ
  have hΛ1 : Λ * (γ₀ * μ) ^ 2 = 10 := by rw [hΛ]; field_simp
  have hγμ4 : γ₀ * μ ≤ 1 / 100000 := by linarith [mul_le_mul hγ1 hμ1 h0.le (by norm_num)]
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  have hΛγ : 100 / γ₀ + 100 ≤ Λ := by
    have h1 : 1000000 / (γ₀ * μ) ≤ Λ := by
      rw [hΛ, div_le_div_iff₀ hγμ0 (by positivity)]; linarith [mul_le_mul_of_nonneg_right hγμ4 hγμ0.le]
    have h2 : 1000000 / γ₀ ≤ 1000000 / (γ₀ * μ) := by
      apply div_le_div_of_nonneg_left (by norm_num) hγμ0; linarith [mul_le_mul_of_nonneg_left (by linarith : μ ≤ 1) hγ0.le]
    have h3 : 420 / γ₀ ≥ 100 := by rw [ge_iff_le, le_div_iff₀ hγ0]; linarith
    have h4 : 1000000 / γ₀ = 100 / γ₀ + 420 / γ₀ + 999480 / γ₀ := by ring
    have h5 : 0 ≤ 999480 / γ₀ := by positivity
    linarith
  clear_value Λ g₀ k
  have hdγ : 0 < 1 / γ₀ := by positivity
  have hdiv : ∀ c : ℝ, c / γ₀ = c * (1 / γ₀) := fun c => by ring
  rw [hdiv] at hhn hΛγ
  have hβ₀0 : 0 ≤ β₀ := by linarith
  set η : ℕ → ℝ := fun t => Λ * q β₀ g₀ t with hη
  have hηb : ∀ t, |η t| ≤ Λ * ρ ^ t := by
    intro t
    have := forced_growth (e := η) (f := fun _ => 0) (β := β₀) (l := g₀) (ρ := ρ) (ν := γ₀ / 40) (M := Λ) (F := 0)
      hβ₀0 hg0 hρ0 (by linarith [mul_le_mul_of_nonneg_left hρ2 (by positivity : 0 ≤ γ₀ / 40)]) (by
        have h1 : β₀ * (γ₀ / 40) + g₀ ≤ γ₀ / 40 * ρ := by
          have h2 : γ₀ / 64 ≤ ρ - β₀ := by rw [hρ, hx]; linarith
          have h3 : γ₀ / 40 * (γ₀ / 64) ≤ γ₀ / 40 * (ρ - β₀) := mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith [mul_le_mul_of_nonneg_left hγμ hγ0.le]
        have := mul_le_mul_of_nonneg_right h1 hΛ0.le
        linarith) hΛ0.le
      (fun t => by simp only [hη, q_two, smul_eq_mul]; ring) (fun t => by simp)
      (by simp [hη, q, abs_of_pos hΛ0]) (by
        have h1 : η 1 = Λ := by simp only [hη, q, mul_one]
        rw [h1, Real.norm_of_nonneg hΛ0.le]
        linarith [mul_le_mul_of_nonneg_left hρ1 hΛ0.le])
      (by simp only [hη, q]; simp; positivity) t
    simpa [Real.norm_eq_abs] using this
  clear_value η
  -- nominal points and gradients
  set yn : ℕ → ℂ := fun t => if t = 0 then z * w else z * w ^ t with hyn
  set Gy : ℕ → ℂ := fun t => if t = 1 then h else w ^ t with hGy
  set Yn : ℕ → V := fun t => mk (yn t) (η t : ℂ) with hYn
  set Gn : ℕ → V := fun t => mk (Gy t) ((μ * η t : ℝ) : ℂ) with hGn
  have hnom : ∀ t, Yn (t + 2) = Yn (t + 1) + β₀ • (Yn (t + 1) - Yn t) - γ₀ • (μ • Yn (t + 1) + (1 - μ) • Gn (t + 1)) := by
    intro t
    apply V_ext
    · show yn (t + 2) = yn (t + 1) + β₀ • (yn (t + 1) - yn t) - γ₀ • (μ • yn (t + 1) + (1 - μ) • Gy (t + 1))
      simp only [Complex.real_smul]
      rcases t with _ | n
      · simp only [hyn, hGy]
        norm_num
        push_cast at hh ⊢
        linear_combination hh
      · simp only [hyn, hGy, Nat.add_eq_zero, one_ne_zero, and_false, if_false,
          show ¬ (n + 1 + 1 = 1) by omega, show ¬ (n + 1 + 2 = 0) by omega, show ¬ (n + 1 + 1 = 0) by omega]
        push_cast at hrec ⊢
        have e1 : w ^ (n + 1 + 2) = w ^ (n + 1) * w ^ 2 := by ring
        have e2 : w ^ (n + 1 + 1) = w ^ (n + 1) * w := by ring
        rw [e1, e2]
        linear_combination (w ^ (n + 1)) * hrec
    · show ((η (t + 2) : ℝ) : ℂ) = (η (t + 1) : ℂ) + β₀ • ((η (t + 1) : ℂ) - (η t : ℂ))
        - γ₀ • (μ • (η (t + 1) : ℂ) + (1 - μ) • ((μ * η (t + 1) : ℝ) : ℂ))
      simp only [Complex.real_smul, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
      congr 1
      simp only [hη, q_two, hg₀, hk]; ring
  have hynb : ∀ t, ‖yn t‖ ≤ 4 * ρ ^ t := by
    intro t
    simp only [hyn]
    split_ifs with ht
    · rw [ht, pow_zero]; linarith
    · rw [norm_mul, hwn]; exact mul_le_mul_of_nonneg_right (by linarith) (hp0 t).le
  have hYb : ∀ t, ‖Yn t‖ ≤ 2 * Λ * ρ ^ t := by
    intro t
    refine (norm_mk_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 := hynb t
    have h2 := hηb t
    have h3 : 4 * ρ ^ t ≤ Λ * ρ ^ t := mul_le_mul_of_nonneg_right (by linarith) (hp0 t).le
    linarith
  have hGb : ∀ t, ‖Gn (t + 1)‖ ≤ Λ * ρ ^ (t + 1) := by
    intro t
    refine (norm_mk_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos h0]
    have h1 : ‖Gy (t + 1)‖ ≤ (16 * (1 / γ₀) + 1) * ρ ^ (t + 1) := by
      simp only [hGy]
      split_ifs
      · have := mul_le_mul_of_nonneg_left (hp1 (t + 1)) (by positivity : 0 ≤ 16 * (1 / γ₀) + 1)
        linarith
      · rw [hwn]
        have : 1 * ρ ^ (t + 1) ≤ (16 * (1 / γ₀) + 1) * ρ ^ (t + 1) := mul_le_mul_of_nonneg_right (by linarith) (hp0 _).le
        linarith
    have h2 := mul_le_mul_of_nonneg_left (hηb (t + 1)) h0.le
    have h3 : (16 * (1 / γ₀) + 1) * ρ ^ (t + 1) ≤ 1 / 2 * Λ * ρ ^ (t + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (hp0 _).le
    have h4 : μ * (Λ * ρ ^ (t + 1)) ≤ 1 / 2 * (Λ * ρ ^ (t + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_pos hΛ0 (hp0 _)).le
    linarith
  -- values and radii
  set r : ℕ → ℝ := fun t => γ₀ / 200 * ρ ^ t with hr
  have hr0 : ∀ t, 0 ≤ r t := fun t => by simp only [hr]; positivity
  set Ay : ℕ → ℝ := fun t => if t = 1 then 0 else u / 2 * (ρ ^ t) ^ 2 with hAy
  set A : ℕ → ℝ := fun t => Ay t + μ * (1 - μ) / 2 * η t ^ 2 with hA
  clear_value r Ay
  -- the gap of the extra coordinate
  obtain ⟨Hh, hHh⟩ : ∃ Hh : ℝ, Hh = 31 * (1 / γ₀) := ⟨_, rfl⟩
  have hγinv : 0.238 ≤ 1 / γ₀ := by rw [le_div_iff₀ hγ0]; linarith
  have hH7 : 7 ≤ Hh := by rw [hHh]; linarith
  have hy1h : ‖z * w‖ + ‖h‖ ≤ Hh := by rw [hHh]; linarith
  have hhH : ‖h‖ ≤ Hh := by linarith [norm_nonneg (z * w)]
  have hμinv : 32 * Hh ≤ 1 / μ := by
    rw [hHh, le_div_iff₀ h0]
    have : 1 / γ₀ * (10 ^ 7 * μ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hγμ hdγ.le
      rwa [one_div_mul_cancel hγ0.ne'] at this
    linarith
  have hslack : 40 * Hh ^ 2 ≤ μ * (1 - μ) / 4 * (Λ * (γ₀ * μ)) ^ 2 := by
    have e1 : μ * (Λ * (γ₀ * μ)) ^ 2 * (γ₀ * μ) ^ 2 = 100 * μ := by
      calc _ = μ * (Λ * (γ₀ * μ) ^ 2) ^ 2 := by ring
        _ = _ := by rw [hΛ1]; ring
    have e2 : 40 * Hh ^ 2 * (γ₀ * μ) ^ 2 = 38440 * μ ^ 2 := by
      rw [hHh]; field_simp; ring
    have e3 : 40 * Hh ^ 2 * (γ₀ * μ) ^ 2 ≤ μ * (1 - μ) / 4 * (Λ * (γ₀ * μ)) ^ 2 * (γ₀ * μ) ^ 2 := by
      have e4 : μ * (1 - μ) / 4 * (Λ * (γ₀ * μ)) ^ 2 * (γ₀ * μ) ^ 2 = (1 - μ) / 4 * (100 * μ) := by
        rw [← e1]; ring
      rw [e2, e4]; linarith [mul_le_mul_of_nonneg_right hμ1 h0.le]
    exact le_of_mul_le_mul_right e3 (by positivity)
  have hgap : ∀ t, 2 ≤ t → 40 * Hh ^ 2 ≤ μ * (1 - μ) / 4 * (η 1 - η t) ^ 2 ∨ 32 * Hh ≤ ρ ^ t := by
    intro t ht
    rcases lt_or_ge (ρ ^ t) (1 / μ) with h1 | h1
    · left
      have h2 := eta_gap h0 hL hL1 hγ hγ1 hβ₀0 hβ hg0 hg2 ht (by rw [← hx, ← hρ]; exact h1)
      have h3 : Λ * (γ₀ * μ) ≤ η 1 - η t := by
        have : η 1 - η t = Λ * (1 - q β₀ g₀ t) := by simp only [hη, q]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (by linarith) hΛ0.le
      have h4 := pow_le_pow_left₀ (by positivity) h3 2
      have h5 : 0 ≤ μ * (1 - μ) / 4 := by
        have : 0 ≤ 1 - μ := by linarith
        positivity
      exact hslack.trans (mul_le_mul_of_nonneg_left h4 h5)
    · right; exact hμinv.trans h1
  -- inner products split
  have hin : ∀ s t, ⟪Yn s - Gn s, Gn t - Gn s⟫_ℝ
      = ⟪yn s - Gy s, Gy t - Gy s⟫_ℝ + (η s - μ * η s) * (μ * η t - μ * η s) := by
    intro s t
    rw [inner_V]
    congr 1
    show ⟪(η s : ℂ) - ((μ * η s : ℝ) : ℂ), ((μ * η t : ℝ) : ℂ) - ((μ * η s : ℝ) : ℂ)⟫_ℝ = _
    rw [inner_eq]; simp
  have hnd : ∀ s t, ‖Gn t - Gn s‖ ≤ ‖Gy t - Gy s‖ + μ * |η t - η s| := by
    intro s t
    have e : Gn t - Gn s = mk (Gy t - Gy s) ((μ * (η t - η s) : ℝ) : ℂ) := by
      apply V_ext
      · rfl
      · show ((μ * η t : ℝ) : ℂ) - ((μ * η s : ℝ) : ℂ) = _
        rw [mk_false]; push_cast; ring
    rw [e]
    refine (norm_mk_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos h0]
  -- reduction of the pair inequality to the plane
  have hred : ∀ s t, Ay s + ⟪yn s - Gy s, Gy t - Gy s⟫_ℝ + r s * ‖Gy t - Gy s‖ + 2 * μ * r s ^ 2
        ≤ Ay t + μ * (1 - μ) / 4 * (η t - η s) ^ 2 →
      A s + ⟪Yn s - Gn s, Gn t - Gn s⟫_ℝ + r s * ‖Gn t - Gn s‖ ≤ A t := by
    intro s t hst
    rw [hin]
    have h1 := mul_le_mul_of_nonneg_left (hnd s t) (hr0 s)
    have h2 := eta_part (a := η s) (b := η t) (R := r s) h0 hμ
    simp only [hA]
    linarith
  have hsq : ∀ t, 0 ≤ μ * (1 - μ) / 4 * (η t) ^ 2 := by
    intro t
    have : 0 ≤ 1 - μ := by linarith
    positivity
  have hsq2 : ∀ s t, 0 ≤ μ * (1 - μ) / 4 * (η t - η s) ^ 2 := by
    intro s t
    have : 0 ≤ 1 - μ := by linarith
    positivity
  have hrb : ∀ t, r t ≤ 0.021 * ρ ^ t := fun t => by
    simp only [hr]; exact mul_le_mul_of_nonneg_right (by linarith) (hp0 t).le
  have hnn : ‖z - 1‖ ≤ 4 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hy1 : ∀ t, 1 ≤ t → yn t = z * w ^ t := by
    intro t ht; simp only [hyn]; rw [if_neg (by omega)]
  have hG2' : ∀ t, 2 ≤ t → Gy t = w ^ t ∧ Ay t = u / 2 * (ρ ^ t) ^ 2 := by
    intro t ht; simp only [hGy, hAy]; rw [if_neg (by omega), if_neg (by omega)]; exact ⟨rfl, rfl⟩
  have hG1' : Gy 1 = h ∧ Ay 1 = 0 := by exact ⟨by simp [hGy], by simp [hAy]⟩
  have hself : ∀ t, ⟪(z - 1) * w ^ t, w ^ t⟫_ℝ = u * (ρ ^ t) ^ 2 := by
    intro t
    have h1 : (w ^ t).re ^ 2 + (w ^ t).im ^ 2 = (ρ ^ t) ^ 2 := by
      have := Complex.normSq_eq_norm_sq (w ^ t)
      rw [hwn, Complex.normSq_apply] at this; linarith
    rw [inner_eq, ← h1, hu]
    simp only [Complex.mul_re, Complex.mul_im]; ring
  have hR1 : r 1 ≤ 1 / 40 := by
    simp only [hr, pow_one]
    have := mul_le_mul (by linarith : γ₀ / 200 ≤ 0.021) hρ2 hρ0.le (by norm_num)
    linarith
  have hpair : ∀ s t, 1 ≤ s → 1 ≤ t → s ≠ t →
      A s + ⟪Yn s - Gn s, Gn t - Gn s⟫_ℝ + r s * ‖Gn t - Gn s‖ ≤ A t := by
    intro s t hs1 ht1 hst
    apply hred
    rcases Nat.lt_or_ge s 2 with h2 | h2
    · -- the start against the spiral
      have hs' : s = 1 := by omega
      subst hs'
      have ht2 : 2 ≤ t := by omega
      rw [hG1'.1, hG1'.2, (hG2' t ht2).1, (hG2' t ht2).2, hy1 1 le_rfl, pow_one, zero_add]
      have c1 : ‖w ^ t - h‖ ≤ ρ ^ t + Hh := (norm_sub_le _ _).trans (by rw [hwn]; linarith)
      have c2 : ‖z * w - h‖ ≤ Hh := (norm_sub_le _ _).trans hy1h
      have c3 : ⟪z * w - h, w ^ t - h⟫_ℝ ≤ Hh * (ρ ^ t + Hh) :=
        (real_inner_le_norm _ _).trans (mul_le_mul c2 c1 (norm_nonneg _) (by linarith))
      have c4 := mul_le_mul_of_nonneg_left c1 (hr0 1)
      have c5 := slack_first hH7 (hp0 t) (hsq2 1 t) hu1 (hr0 1) hR1 h0.le hμ
        ((hgap t ht2).imp (fun h => by
          have e : (η t - η 1) ^ 2 = (η 1 - η t) ^ 2 := by ring
          rw [e]; exact h) (fun h => by linarith))
      linarith
    · rcases Nat.lt_or_ge t 2 with h3 | h3
      · -- the spiral against the start
        have ht' : t = 1 := by omega
        subst ht'
        rw [hG1'.1, hG1'.2, (hG2' s h2).1, (hG2' s h2).2, hy1 s hs1, zero_add]
        have c1 : ‖h - w ^ s‖ ≤ ρ ^ s + Hh := (norm_sub_le _ _).trans (by rw [hwn]; linarith)
        have e1 : z * w ^ s - w ^ s = (z - 1) * w ^ s := by ring
        have c3 : ⟪z * w ^ s - w ^ s, h - w ^ s⟫_ℝ ≤ 4 * ρ ^ s * Hh - u * (ρ ^ s) ^ 2 := by
          rw [e1, inner_sub_right, hself]
          have := real_inner_le_norm ((z - 1) * w ^ s) h
          rw [norm_mul, hwn] at this
          have c4 : ‖z - 1‖ * ρ ^ s * ‖h‖ ≤ 4 * ρ ^ s * Hh :=
            mul_le_mul (mul_le_mul_of_nonneg_right hnn (hp0 s).le) hhH (norm_nonneg _) (by have := hp0 s; positivity)
          linarith
        have c4 := mul_le_mul_of_nonneg_left c1 (hr0 s)
        have c5 := slack_back hH7 (hp1 s) (hsq2 s 1) hu1 (hr0 s) (hrb s) h0.le hμ (hgap s h2)
        linarith
      · -- two points of the spiral
        rw [(hG2' s h2).1, (hG2' s h2).2, (hG2' t h3).1, (hG2' t h3).2, hy1 s hs1]
        have hK0 : K ≠ 0 := by omega
        set v := om K ^ s with hv
        have hv1 : ‖v‖ = 1 := norm_om_pow K s
        set i := (t + (K - 1) * s) % K with hi
        have hiv : om K ^ t = om K ^ i * v := by
          rw [hi, ← om_mod hK0, hv, ← pow_add]
          have : t + (K - 1) * s + s = K * s + t := by
            obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
            simp; ring
          rw [this, pow_add, pow_mul, om_pow_self hK0, one_pow, one_mul]
        have ew : ∀ t : ℕ, w ^ t = ((ρ ^ t : ℝ) : ℂ) * om K ^ t := by
          intro t; rw [hw, mul_pow]; push_cast; ring
        have e1 : w ^ t - w ^ s = (((ρ ^ t : ℝ) : ℂ) * om K ^ i - ((ρ ^ s : ℝ) : ℂ)) * v := by
          rw [ew, ew, hiv]; ring
        have e2 : z * w ^ s - w ^ s = (((ρ ^ s : ℝ) : ℂ) * (z - 1)) * v := by rw [ew]; ring
        have e3 : ∀ y : ℂ, ⟪((ρ ^ s : ℝ) : ℂ) * (z - 1), y⟫_ℝ = ρ ^ s * ⟪z - 1, y⟫_ℝ := by
          intro y; rw [← Complex.real_smul, real_inner_smul_left]
        rw [e1, e2, inner_rot hv1, e3, norm_mul, hv1, mul_one]
        have c1 := pair_core (n := z - 1) (a := ρ ^ s) (b := ρ ^ t) (μ := μ) hK (Nat.mod_lt _ (by omega) : i < K) hγ0 hγ1 h0.le hμ
          (hp0 s) (hp0 t) hs (by rw [← hu]; exact hu1) (by rw [← hu]; exact hu2) (by rw [← hu]; exact hcone) (fun h => by rw [hρ, hx]; exact pow_gap hγ0 hγ1 hK hst h)
        rw [← hu] at c1
        have c2 := hsq2 s t
        have c3 : r s = γ₀ / 200 * ρ ^ s := by simp only [hr]
        rw [c3]
        linarith
  have hzero : ∀ s, 1 ≤ s → A s + ⟪Yn s - Gn s, 0 - Gn s⟫_ℝ + r s * ‖0 - Gn s‖ ≤ 0 := by
    intro s hs1
    have e1 : (0 : V) - Gn s = mk (0 - Gy s) ((μ * (0 - η s) : ℝ) : ℂ) := by
      apply V_ext
      · rfl
      · show (0 : ℂ) - ((μ * η s : ℝ) : ℂ) = _
        rw [mk_false]; push_cast; ring
    have e2 : ⟪Yn s - Gn s, 0 - Gn s⟫_ℝ = ⟪yn s - Gy s, 0 - Gy s⟫_ℝ + (η s - μ * η s) * (μ * 0 - μ * η s) := by
      rw [e1, inner_V]
      congr 1
      show ⟪(η s : ℂ) - ((μ * η s : ℝ) : ℂ), ((μ * (0 - η s) : ℝ) : ℂ)⟫_ℝ = _
      rw [inner_eq]; simp <;> ring
    have e3 : ‖(0 : V) - Gn s‖ ≤ ‖Gy s‖ + μ * |0 - η s| := by
      rw [e1]
      refine (norm_mk_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos h0, zero_sub, norm_neg]
    have h1 := mul_le_mul_of_nonneg_left e3 (hr0 s)
    have h2 := eta_part (a := η s) (b := 0) (R := r s) h0 hμ
    have goal : Ay s + ⟪yn s - Gy s, 0 - Gy s⟫_ℝ + r s * ‖Gy s‖ + 2 * μ * r s ^ 2 ≤ μ * (1 - μ) / 4 * η s ^ 2 := by
      rcases Nat.lt_or_ge s 2 with h3 | h3
      · have hs' : s = 1 := by omega
        subst hs'
        rw [hG1'.1, hG1'.2, hy1 1 le_rfl, pow_one, zero_add]
        have c2 : ‖z * w - h‖ ≤ Hh := (norm_sub_le _ _).trans hy1h
        have c3 : ⟪z * w - h, 0 - h⟫_ℝ ≤ Hh * Hh := by
          refine (real_inner_le_norm _ _).trans (mul_le_mul c2 ?_ (norm_nonneg _) (by linarith))
          rw [zero_sub, norm_neg]; exact hhH
        have c4 : r 1 * ‖h‖ ≤ 1 / 40 * Hh := mul_le_mul hR1 hhH (norm_nonneg _) (by norm_num)
        have c5 : 2 * μ * r 1 ^ 2 ≤ 1 := by
          have h7 := pow_le_pow_left₀ (hr0 1) hR1 2
          have := mul_le_mul_of_nonneg_right (by linarith : 2 * μ ≤ 1) (sq_nonneg (r 1))
          linarith
        have c6 : (Λ * (γ₀ * μ)) ^ 2 ≤ η 1 ^ 2 := by
          have : η 1 = Λ := by simp only [hη, q, mul_one]
          rw [this]
          apply pow_le_pow_left₀ (by positivity)
          linarith [mul_le_mul_of_nonneg_left (by linarith : γ₀ * μ ≤ 1) hΛ0.le]
        have c7 : 0 ≤ μ * (1 - μ) / 4 := by
          have : 0 ≤ 1 - μ := by linarith
          positivity
        have c8 := mul_le_mul_of_nonneg_left c6 c7
        linarith [mul_le_mul_of_nonneg_left hH7 (by linarith : 0 ≤ Hh)]
      · rw [(hG2' s h3).1, (hG2' s h3).2, hy1 s hs1]
        have e4 : z * w ^ s - w ^ s = (z - 1) * w ^ s := by ring
        rw [e4, inner_sub_right, inner_zero_right, hself, hwn]
        have c1 := hsq s
        have c2 : r s * ρ ^ s ≤ 0.021 * ρ ^ s * ρ ^ s := mul_le_mul_of_nonneg_right (hrb s) (hp0 s).le
        have c3 : 2 * μ * r s ^ 2 ≤ 1 / 500 * (0.021 * ρ ^ s) ^ 2 :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ (hr0 s) (hrb s) 2) (sq_nonneg _) (by norm_num)
        have c4 : 1 / 5 * (ρ ^ s) ^ 2 ≤ u / 2 * (ρ ^ s) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        linarith [sq_nonneg (ρ ^ s)]
    rw [e2]
    simp only [hA]
    have e5 : (0 - η s) ^ 2 = η s ^ 2 := by ring
    rw [e5] at h2
    linarith
  have hApos : ∀ t, 0 ≤ A t := by
    intro t
    have h1 : 0 ≤ Ay t := by
      simp only [hAy]; split_ifs
      · exact le_refl _
      · have : 0 ≤ u := by linarith
        positivity
    have := hsq t
    simp only [hA]; linarith
  obtain ⟨f, g, hcl, hg00, hgr⟩ := exists_interp (E := V) h0.le (by linarith : μ ≤ 1) (n := H + 1) (Y := fun s => Yn (s + 1))
    (G := fun s => Gn (s + 1)) (A := fun s => A (s + 1)) (r := fun s => r (s + 1)) (fun s => hr0 _) (fun s _ => hApos _)
    (fun s _ t _ hst => hpair _ _ (by omega) (by omega) (by omega)) (fun s _ => hzero _ (by omega))
  -- normalise
  set a := Yn 0 with ha
  have ha1 : Yn 1 = a := by
    apply V_ext
    · show yn 1 = yn 0
      simp only [hyn]; norm_num
    · show ((η 1 : ℝ) : ℂ) = (η 0 : ℂ)
      simp only [hη, q]
  have han1 : Λ ≤ ‖a‖ := by
    have h1 := PiLp.norm_apply_le a false
    have h2 : a false = ((η 0 : ℝ) : ℂ) := rfl
    rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
    have h3 : η 0 = Λ := by simp only [hη, q, mul_one]
    rwa [h3, abs_of_pos hΛ0] at h1
  have han2 : ‖a‖ ≤ 2 * Λ := by simpa using hYb 0
  have ha0 : 0 < ‖a‖ := lt_of_lt_of_le hΛ0 han1
  have hw0 : 0 < ‖a‖⁻¹ := inv_pos.2 ha0
  refine ⟨_, _, ‖a‖⁻¹ • a, isClass_scale hw0 hcl, by simp [hg00], ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hw0.le, inv_mul_cancel₀ ha0.ne']
  intro β γ hβd hγd t ht1 htH
  rw [hb_scale hw0.ne', norm_smul, Real.norm_of_nonneg hw0.le]
  -- run with prescribed gradients at the nearby setting
  set X : ℕ → V := fr (fun t y => μ • y + (1 - μ) • Gn t) β γ a a with hX
  have hδ : μ ^ 7 ≤ μ := by
    calc μ ^ 7 = μ ^ 6 * μ := by ring
      _ ≤ 1 * μ := mul_le_mul_of_nonneg_right (pow_le_one₀ h0.le (by linarith)) h0.le
      _ = μ := one_mul μ
  have hδ0 : 0 ≤ μ ^ 7 := by positivity
  obtain ⟨b1, b2⟩ := abs_le.1 hβd
  obtain ⟨c1, c2⟩ := abs_le.1 hγd
  have hβ0 : 0 ≤ β := by linarith
  have hγ' : 0 ≤ γ := by linarith
  -- the forcing constant
  set F : ℝ := 6 * Λ * μ ^ 7 with hF
  have hF0 : 0 ≤ F := by positivity
  set M : ℝ := 3000 * F / γ₀ ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have hMF : M * γ₀ ^ 2 = 3000 * F := by rw [hM]; field_simp
  have hMr : M ≤ γ₀ / 200 := by
    have e1 : M * γ₀ ^ 2 * (γ₀ * μ) ^ 2 = 180000 * μ ^ 7 := by
      rw [hMF, hF]
      calc _ = 18000 * μ ^ 7 * (Λ * (γ₀ * μ) ^ 2) := by ring
        _ = _ := by rw [hΛ1]; ring
    have e2 : 180000 * μ ^ 7 ≤ γ₀ / 200 * γ₀ ^ 2 * (γ₀ * μ) ^ 2 := by
      have e3 : (10 ^ 7 * μ) ^ 5 ≤ γ₀ ^ 5 := pow_le_pow_left₀ (by positivity) hγμ 5
      have e4 : γ₀ / 200 * γ₀ ^ 2 * (γ₀ * μ) ^ 2 = γ₀ ^ 5 * μ ^ 2 / 200 := by ring
      have e5 := mul_le_mul_of_nonneg_right e3 (sq_nonneg μ)
      rw [e4]
      have e6 : (10 ^ 7 * μ) ^ 5 * μ ^ 2 = 10 ^ 35 * μ ^ 7 := by ring
      rw [e6] at e5
      have : 180000 * μ ^ 7 ≤ 10 ^ 35 * μ ^ 7 / 200 := by
        have : 0 ≤ μ ^ 7 := by positivity
        linarith
      linarith
    have e7 : M * (γ₀ ^ 2 * (γ₀ * μ) ^ 2) ≤ γ₀ / 200 * (γ₀ ^ 2 * (γ₀ * μ) ^ 2) := by linarith
    exact le_of_mul_le_mul_right e7 (by positivity)
  have herr : ∀ t, ‖X t - Yn t‖ ≤ M * ρ ^ t := by
    intro t
    refine forced_growth (e := fun t => X t - Yn t)
      (f := fun t => (β - β₀) • (Yn t - Yn (t - 1)) - (γ - γ₀) • (μ • Yn t + (1 - μ) • Gn t))
      (β := β) (l := γ * μ) (ρ := ρ) (ν := γ₀ / 40) (M := M) (F := F) hβ0 (by positivity) hρ0
      (by linarith [mul_le_mul_of_nonneg_left hρ2 (by positivity : 0 ≤ γ₀ / 40)]) ?_ hM0 ?_ ?_ ?_ ?_ ?_ t
    · have h1 : γ₀ / 65 ≤ ρ - β := by rw [hρ, hx]; linarith
      have h2 : γ₀ / 40 * (γ₀ / 65) ≤ γ₀ / 40 * (ρ - β) := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : γ * μ ≤ 2 * γ₀ * μ := mul_le_mul_of_nonneg_right (by linarith) h0.le
      have h4 : γ₀ * (10 ^ 7 * μ) ≤ γ₀ * γ₀ := mul_le_mul_of_nonneg_left hγμ hγ0.le
      have h5 : γ₀ ^ 2 / 3000 ≤ γ₀ / 40 * (ρ - β) - γ * μ := by linarith
      have h6 := mul_le_mul_of_nonneg_right h5 hM0
      have h7 : γ₀ ^ 2 / 3000 * M = F := by linarith
      linarith
    · intro t
      have hXr : X (t + 2) = X (t + 1) + β • (X (t + 1) - X t) - γ • (μ • X (t + 1) + (1 - μ) • Gn (t + 1)) := rfl
      simp only [Nat.add_sub_cancel]
      rw [hXr, hnom]
      module
    · intro t
      simp only [Nat.add_sub_cancel]
      have h1 := hYb (t + 1)
      have h2 : ‖Yn t‖ ≤ 2 * Λ * ρ ^ (t + 1) := (hYb t).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1 (Nat.le_succ t)) (by positivity))
      have h3 := hGb t
      have hq : 0 < ρ ^ (t + 1) := hp0 _
      have k1 : ‖(β - β₀) • (Yn (t + 1) - Yn t)‖ ≤ μ ^ 7 * (4 * Λ * ρ ^ (t + 1)) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hβd ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) hδ0
      have k2 : ‖(γ - γ₀) • (μ • Yn (t + 1) + (1 - μ) • Gn (t + 1))‖ ≤ μ ^ 7 * (2 * Λ * ρ ^ (t + 1)) := by
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul hγd ?_ (norm_nonneg _) hδ0
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - μ)]
        have k3 := mul_le_mul_of_nonneg_left h1 h0.le
        have k4 : (1 - μ) * ‖Gn (t + 1)‖ ≤ 1 * ‖Gn (t + 1)‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        have k5 : μ * (2 * Λ * ρ ^ (t + 1)) ≤ 1 / 1000 * (2 * Λ * ρ ^ (t + 1)) :=
          mul_le_mul_of_nonneg_right hμ (by positivity)
        have k6 : 0 < Λ * ρ ^ (t + 1) := by positivity
        linarith
      refine (norm_sub_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
      rw [hF]; ring
    · show ‖a - Yn 0‖ ≤ M
      rw [← ha, sub_self, norm_zero]; exact hM0
    · show ‖a - Yn 1‖ ≤ M * ρ
      rw [ha1, sub_self, norm_zero]; positivity
    · show ‖(a - Yn 1) - (a - Yn 0)‖ ≤ _
      rw [ha1, ← ha, sub_self, norm_zero]; positivity
  have htube : ∀ t, ‖X t - Yn t‖ ≤ r t := fun t => by
    simp only [hr]; exact (herr t).trans (mul_le_mul_of_nonneg_right hMr (hp0 t).le)
  have hhb : hb g β γ a a t = X t := by
    refine hb_eq_fr_upto (H := H) (fun s hs => ?_) t (by omega)
    exact hgr s (by omega) _ (htube (s + 1))
  rw [hhb]
  -- size of the plane part
  have hsize : ρ ^ t ≤ ‖X t‖ := by
    have h1 := PiLp.norm_apply_le (X t - Yn t) true
    have h2 := PiLp.norm_apply_le (X t) true
    have h3 : (X t - Yn t) true = X t true - z * w ^ t := by
      show X t true - yn t = _
      rw [hy1 t ht1]
    rw [h3] at h1
    have h4 := norm_sub_norm_le (z * w ^ t) (X t true)
    rw [norm_sub_rev, norm_mul, hwn] at h4
    have h5 := htube t
    have h6 := hrb t
    have h7 : 1.4 * ρ ^ t ≤ ‖z‖ * ρ ^ t := mul_le_mul_of_nonneg_right hz1 (hp0 t).le
    have h8 := hp0 t
    linarith
  have hinv : (γ₀ * μ) ^ 2 / 20 ≤ ‖a‖⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by norm_num) ha0]
    have := mul_le_mul_of_nonneg_left han2 (sq_nonneg (γ₀ * μ))
    linarith
  have hμ4 : μ ^ 4 ≤ (γ₀ * μ) ^ 2 / 20 := by
    have h1 : (10 ^ 7 * μ * μ) ^ 2 ≤ (γ₀ * μ) ^ 2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hγμ h0.le) 2
    have h2 : 0 ≤ μ ^ 4 := by positivity
    linarith
  calc μ ^ 4 * ρ ^ t ≤ ‖a‖⁻¹ * ρ ^ t := mul_le_mul_of_nonneg_right (hμ4.trans hinv) (hp0 t).le
    _ ≤ ‖a‖⁻¹ * ‖X t‖ := mul_le_mul_of_nonneg_left hsize hw0.le

end Tuning.Const
