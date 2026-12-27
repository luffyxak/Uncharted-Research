import SharpQuant
import Growth
import InterpInf

/-! A decaying spiral from rest with every constant explicit. -/

namespace Tuning
open InnerProductSpace Complex

set_option maxHeartbeats 3200000 in
/-- **One decaying spiral, with explicit constants.** For a setting in `region9` there is a function on which every setting at distance
at most `μ^14`, started at rest at a point of norm `1`, keeps `‖x_t‖ ≥ μ^7 (1-8μ)^t` for **all** `t`. -/
lemma decay_piece {μ : ℝ} (h0 : 0 < μ) (hμ : μ ≤ 1 / 1000) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ region9 μ) :
    ∃ (f : V → ℝ) (g : V → V) (a : V), IsClass μ 1 f g ∧ g 0 = 0 ∧ ‖a‖ = 1 ∧
      ∀ p : ℝ × ℝ, |p.1 - p₀.1| ≤ μ ^ 14 → |p.2 - p₀.2| ≤ μ ^ 14 → p ∈ region9 μ →
      ∀ t, 1 ≤ t → μ ^ 7 * (1 - 8 * μ) ^ t ≤ ‖hb g p.1 p.2 a a t‖ := by
  have hp₈ := region9_sub h0 hμ hp₀
  obtain ⟨K, hK, hD, hmarg4, hs₀2, hz150⟩ := exists_orbit8_quant h0 hμ hp₈
  obtain ⟨β₀, γ₀⟩ := p₀
  obtain ⟨hγ0, hγ4, hβ1, -, hγμ⟩ := region8_facts h0 hμ hp₈
  have hμ3 : 0 < μ ^ 3 := by positivity
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = 1 - 8 * μ := ⟨_, rfl⟩
  rw [← hρdef] at hD hmarg4 hz150 ⊢
  have hβ2 : β₀ ≤ (1 - 9 * μ) ^ 2 := hp₀.2.1
  set α : ℝ := 1 - 9 * μ with hα
  have hα0 : 0.991 ≤ α := by linarith
  have hgapρ : ρ - α = μ := by rw [hρdef, hα]; ring
  clear_value α
  have hρa : α < ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hmarg : 0 < marg K (ampr K μ ρ (β₀, γ₀)) := lt_of_lt_of_le (by positivity) hmarg4
  have hrec := ampr_rec hρ0.ne' hD
  simp only at hrec
  set z := ampr K μ ρ (β₀, γ₀) with hz
  set w : ℂ := (ρ : ℂ) * om K with hw
  have hp0 : ∀ t : ℕ, 0 < ρ ^ t := fun t => pow_pos hρ0 t
  have hp1 : ∀ t : ℕ, ρ ^ t ≤ 1 := fun t => pow_le_one₀ hρ0.le hρ1.le
  have hwn : ∀ t : ℕ, ‖w ^ t‖ = ρ ^ t := by
    intro t
    rw [hw, mul_pow, norm_mul, norm_om_pow, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  -- the cone
  have hK0r : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hpi := Real.pi_pos
  have hα0' : 0 < Real.pi / K := by positivity
  have hα2' : Real.pi / K ≤ Real.pi / 2 := div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
  have hsn0 : 0 < Real.sin (Real.pi / K) := Real.sin_pos_of_pos_of_lt_pi hα0' (by linarith)
  have hsn1 := Real.sin_le_one (Real.pi / K)
  have hcs0 : 0 ≤ Real.cos (Real.pi / K) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hα2'
  set u := (z - 1).re with hu
  have hure : u = z.re - 1 := by rw [hu]; simp
  set mm := marg K z with hmm
  have hmarg' : mm = u * Real.sin (Real.pi / K) - |(z - 1).im| * Real.cos (Real.pi / K) := by
    rw [hmm, marg, hure]; simp
  have hu0 : 0 < u := by
    by_contra hh
    push_neg at hh
    have h1 : 0 ≤ |(z - 1).im| * Real.cos (Real.pi / K) := by positivity
    have h2 := mul_nonpos_of_nonpos_of_nonneg hh hsn0.le
    linarith
  have hu4 : 4 * μ ^ 3 ≤ u := by
    have h1 : 0 ≤ |(z - 1).im| * Real.cos (Real.pi / K) := by positivity
    have h2 : u * Real.sin (Real.pi / K) ≤ u * 1 := mul_le_mul_of_nonneg_left hsn1 hu0.le
    linarith
  set s₀ := 1 - Real.cos (2 * Real.pi / K) with hs₀
  have hs₀0 : 0 < s₀ := by
    have e : s₀ = 2 * Real.sin (Real.pi / K) ^ 2 := by
      rw [hs₀, show 2 * Real.pi / K = 2 * (Real.pi / K) by ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (Real.pi / K)]
    rw [e]; positivity
  clear_value s₀ mm
  have hcone : ∀ j < K, j ≠ 0 → ⟪z - 1, om K ^ j - 1⟫_ℝ ≤ -(mm * s₀) := by
    intro j hj hj0
    have h1 := cone_ineq (n := (⟨u - mm, (z - 1).im⟩ : ℂ)) (by omega : 2 ≤ K) hj (by
      show |(z - 1).im| * _ ≤ (u - mm) * _
      have : mm * Real.sin (Real.pi / K) ≤ mm * 1 := mul_le_mul_of_nonneg_left hsn1 hmarg.le
      linarith)
    have h2 := vertex_gap (by omega : 2 ≤ K) hj0 hj
    rw [← hs₀] at h2
    rw [inner_eq] at h1 ⊢
    simp only [Complex.sub_re, Complex.one_re] at h1 ⊢
    have h3 := mul_le_mul_of_nonneg_left h2 hmarg.le
    have h4 : (z.re - 1) = u := hure.symm
    rw [h4]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at h1 ⊢
    linarith
  clear_value u w
  -- the first gradient
  have hG0 : 0 < γ₀ * (1 - μ) := mul_pos hγ0 (by linarith)
  obtain ⟨h, hh⟩ : ∃ h : ℂ, ((γ₀ * (1 - μ) : ℝ) : ℂ) * h = z * w - z * w ^ 2 - ((γ₀ * μ : ℝ) : ℂ) * (z * w) := by
    refine ⟨(z * w - z * w ^ 2 - ((γ₀ * μ : ℝ) : ℂ) * (z * w)) / ((γ₀ * (1 - μ) : ℝ) : ℂ), ?_⟩
    rw [mul_div_cancel₀]; exact_mod_cast hG0.ne'
  -- radii
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = μ ^ 5 := ⟨_, rfl⟩
  have hr0 : 0 < r₀ := by rw [hr₀]; positivity
  have hr1 : r₀ ≤ 1 := by rw [hr₀]; exact pow_le_one₀ h0.le (by linarith)
  have hμ4 : 0 < μ ^ 4 := by positivity
  have hμ5 : μ ^ 5 ≤ 1 / 1000 * μ ^ 4 := by
    have := mul_le_mul_of_nonneg_right hμ hμ4.le
    linarith
  have hr2 : 8 * r₀ ≤ mm * s₀ := by
    have h1 : 4 * μ ^ 3 * (9 / 5 * μ) ≤ mm * s₀ := mul_le_mul hmarg4 hs₀2 (by positivity) hmarg.le
    rw [hr₀]; linarith
  have hr3 : 8 * r₀ ≤ u * (1 - ρ) ^ 2 := by
    have h1 : 4 * μ ^ 3 * (8 * μ) ^ 2 ≤ u * (8 * μ) ^ 2 := mul_le_mul_of_nonneg_right hu4 (sq_nonneg _)
    have h2 : 1 - ρ = 8 * μ := by rw [hρdef]; ring
    rw [h2, hr₀]
    have : 0 < μ ^ 5 := by positivity
    linarith
  -- the extra coordinate
  set k : ℝ := μ + (1 - μ) * μ with hk
  set g₀ : ℝ := γ₀ * k with hg₀
  have hk1 : μ ≤ k := by rw [hk]; linarith [mul_nonneg (by linarith : 0 ≤ 1 - μ) h0.le]
  have hk2 : k ≤ 2 * μ := by rw [hk]; linarith [sq_nonneg μ]
  have hg0 : 0 < g₀ := mul_pos hγ0 (by linarith)
  have hg8 : g₀ ≤ 8 * μ := by
    have := mul_le_mul hγ4.le hk2 (by linarith) (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  clear_value g₀ k
  have hback : ∀ t, 2 ≤ t → q β₀ g₀ t ≤ 1 - g₀ / 2 := by
    intro t ht
    refine q_never_back hg0 (by linarith) ?_ ht
    have h1 : β₀ ^ 2 ≤ (α ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hβ2 2
    have h2 : α ^ 2 ≤ 1 - 15 * μ := by rw [hα]; linarith [mul_le_mul_of_nonneg_right hμ h0.le]
    have h3 : (α ^ 2) ^ 2 ≤ (1 - 15 * μ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
    linarith [mul_le_mul_of_nonneg_right hμ h0.le]
  -- scale of the extra coordinate
  obtain ⟨ι, hι⟩ : ∃ ι : ℝ, ι = 1 / μ := ⟨_, rfl⟩
  have hιμ : ι * μ = 1 := by rw [hι]; field_simp
  have hι1 : 1000 ≤ ι := by rw [hι, le_div_iff₀ h0]; linarith
  have hι0 : 0 < ι := by linarith
  have hzw0 := norm_nonneg (z * w)
  have hh0 := norm_nonneg h
  have hz10 := norm_nonneg (z - 1)
  have hzw : ‖z * w‖ ≤ 150 := by
    have h1 := hwn 1
    rw [pow_one, pow_one] at h1
    rw [norm_mul, h1]
    linarith [mul_le_mul hz150 hρ1.le hρ0.le (by norm_num : (0 : ℝ) ≤ 150)]
  have hz1n : ‖z - 1‖ ≤ 151 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hhn : ‖h‖ ≤ 6 * ι := by
    have h1 := congrArg norm hh
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hG0.le] at h1
    have h2 : ‖z * w - z * w ^ 2 - ((γ₀ * μ : ℝ) : ℂ) * (z * w)‖ ≤ 150 + 150 + 0.6 := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hzw ?_)) ?_)
      · rw [norm_mul, hwn]
        linarith [mul_le_mul hz150 (hp1 2) (hp0 2).le (by norm_num : (0 : ℝ) ≤ 150)]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have : γ₀ * μ ≤ 4 * (1 / 1000) := mul_le_mul hγ4.le hμ h0.le (by norm_num)
        linarith [mul_le_mul this hzw hzw0 (by norm_num)]
    have h3 : 63 * μ * ‖h‖ ≤ γ₀ * (1 - μ) * ‖h‖ := by
      apply mul_le_mul_of_nonneg_right _ hh0
      have := mul_le_mul hγμ (by linarith : (0.999 : ℝ) ≤ 1 - μ) (by norm_num) hγ0.le
      linarith
    have h4 : 63 * μ * ‖h‖ ≤ 300.6 := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hι0.le
    have h6 : ι * (63 * μ * ‖h‖) = 63 * (ι * μ) * ‖h‖ := by ring
    rw [h6, hιμ] at h5
    linarith
  obtain ⟨Hh, hHι⟩ : ∃ Hh : ℝ, Hh = 7 * ι := ⟨_, rfl⟩
  have hu151 : u ≤ 151 := by
    have h1 := Complex.abs_re_le_norm (z - 1)
    have h2 := le_abs_self (z - 1).re
    rw [← hu] at h1 h2
    linarith
  have hHh : ‖z * w‖ + ‖h‖ + ‖z - 1‖ + u + 1 ≤ Hh := by rw [hHι]; linarith
  have hH1 : 1 ≤ Hh := by linarith
  have hHH : Hh ≤ Hh * Hh := by have := mul_le_mul_of_nonneg_left hH1 (by linarith : 0 ≤ Hh); linarith
  have h1μ : 0 < 1 - μ := by linarith
  obtain ⟨Λ, hΛι⟩ : ∃ Λ : ℝ, Λ = ι ^ 4 := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := by rw [hΛι]; exact one_le_pow₀ (by linarith)
  have hg60 : 63 * μ ^ 2 ≤ g₀ := by
    rw [hg₀]
    have := mul_le_mul hγμ hk1 h0.le hγ0.le
    linarith [sq_nonneg μ]
  have hΛ2 : 10 * Hh ^ 2 ≤ μ * (1 - μ) / 4 * (Λ * (g₀ / 2)) ^ 2 := by
    have e1 : ι ^ 2 * 31 ≤ Λ * (g₀ / 2) := by
      have h2 : ι ^ 4 * (31 * μ ^ 2) ≤ Λ * (g₀ / 2) := by
        rw [hΛι]; exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg μ]) (by positivity)
      have h3 : ι ^ 4 * (31 * μ ^ 2) = ι ^ 2 * 31 * (ι * μ) ^ 2 := by ring
      rw [h3, hιμ] at h2
      linarith
    have e2 := pow_le_pow_left₀ (by positivity) e1 2
    have e3 : 0.999 / 4 * μ ≤ μ * (1 - μ) / 4 := by
      have := mul_le_mul_of_nonneg_left (by linarith : (0.999 : ℝ) ≤ 1 - μ) h0.le
      linarith
    have e4 := mul_le_mul e3 e2 (by positivity) (by positivity)
    have e5 : 0.999 / 4 * μ * (ι ^ 2 * 31) ^ 2 = 0.999 / 4 * 961 * (ι ^ 3 * (ι * μ)) := by ring
    rw [e5, hιμ] at e4
    have e6 : 1000 * ι ^ 2 ≤ ι * ι ^ 2 := mul_le_mul_of_nonneg_right hι1 (sq_nonneg ι)
    rw [hHι]
    linarith [sq_nonneg ι]
  have hΛ0 : 0 < Λ := by linarith
  set η : ℕ → ℝ := fun t => Λ * q β₀ g₀ t with hη
  obtain ⟨Cη, hCη0, hCη, hηb⟩ : ∃ C : ℝ, 0 ≤ C ∧ C = 4 * ι ^ 6 ∧ ∀ t, |η t| ≤ C * ρ ^ t := by
    obtain ⟨b1, b2, b3, b4⟩ := region9_roots h0 hμ hp₀ hk1 hk2
    rw [← hg₀] at b1 b4
    rw [← hα] at b3 b4
    have hC := two_root_growth (e := fun t => ((η t : ℝ) : ℂ)) (f := fun _ => 0) (A := 1 + β₀ - g₀) (B := β₀) (a := α) (ρ := ρ) (F := 0)
      (by linarith) hρa hρ1.le b1 b2 b3 b4 le_rfl (fun t => by
        simp only [hη, q_two, smul_eq_mul, add_zero]; push_cast; ring) (fun t => by simp)
    refine ⟨4 * ι ^ 6, by positivity, rfl, fun t => ?_⟩
    have h1 := hC t
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (le_of_eq ?_) (hp0 t).le)
    have e0 : η 0 = Λ := by simp only [hη, q, mul_one]
    have e1 : η 1 = Λ := by simp only [hη, q, mul_one]
    simp only [e0, e1]
    rw [hgapρ, Complex.norm_real, Real.norm_of_nonneg hΛ0.le, hΛι, hι]
    field_simp; ring
  have hη0 : η 0 = Λ := by simp only [hη, q, mul_one]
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
  -- bounds
  set CY : ℝ := ‖z‖ + Cη with hCY
  have hCY0 : 0 ≤ CY := by positivity
  have hYb : ∀ t, ‖Yn t‖ ≤ CY * ρ ^ t := by
    intro t
    refine (norm_mk_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖yn t‖ ≤ ‖z‖ * ρ ^ t := by
      simp only [hyn]
      split_ifs with ht
      · have h2 := hwn 1
        rw [pow_one, pow_one] at h2
        rw [ht, pow_zero, norm_mul, h2]
        exact mul_le_mul_of_nonneg_left hρ1.le (norm_nonneg z)
      · rw [norm_mul, hwn]
    have h2 := hηb t
    rw [hCY, add_mul]; linarith
  set CG : ℝ := 2 * ‖h‖ + 1 + Cη with hCG
  have hCG0 : 0 ≤ CG := by positivity
  have hGb : ∀ t, ‖Gn (t + 1)‖ ≤ CG * ρ ^ (t + 1) := by
    intro t
    refine (norm_mk_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos h0]
    have hq := hp0 (t + 1)
    have h1 : ‖Gy (t + 1)‖ ≤ (2 * ‖h‖ + 1) * ρ ^ (t + 1) := by
      simp only [hGy]
      split_ifs with ht
      · rw [ht, pow_one]; linarith [mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ ρ) hh0]
      · rw [hwn]; linarith [mul_nonneg hh0 hq.le]
    have h2 : μ * |η (t + 1)| ≤ 1 * (Cη * ρ ^ (t + 1)) :=
      mul_le_mul (by linarith) (hηb _) (abs_nonneg _) (by norm_num)
    rw [hCG, add_mul]; linarith
  -- values and radii
  set r : ℕ → ℝ := fun t => r₀ * ρ ^ t with hr
  have hr0' : ∀ t, 0 ≤ r t := fun t => by simp only [hr]; positivity
  have hr1' : ∀ t, r t ≤ 1 := fun t => by
    simp only [hr]
    exact mul_le_one₀ hr1 (hp0 t).le (hp1 t)
  set Ay : ℕ → ℝ := fun t => if t = 1 then 0 else u / 2 * (ρ ^ t) ^ 2 with hAy
  clear_value r Ay
  set A : ℕ → ℝ := fun t => Ay t + μ * (1 - μ) / 2 * η t ^ 2 with hA
  have hgap : ∀ t, 2 ≤ t → 10 * Hh ^ 2 ≤ μ * (1 - μ) / 4 * (η 1 - η t) ^ 2 := by
    intro t ht
    have h3 : Λ * (g₀ / 2) ≤ η 1 - η t := by
      have : η 1 - η t = Λ * (1 - q β₀ g₀ t) := by simp only [hη, q]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith [hback t ht]) hΛ0.le
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    exact hΛ2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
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
  have hred : ∀ s t, Ay s + ⟪yn s - Gy s, Gy t - Gy s⟫_ℝ + r s * ‖Gy t - Gy s‖ + 2 * μ * r s ^ 2
        ≤ Ay t + μ * (1 - μ) / 4 * (η t - η s) ^ 2 →
      A s + ⟪Yn s - Gn s, Gn t - Gn s⟫_ℝ + r s * ‖Gn t - Gn s‖ ≤ A t := by
    intro s t hst
    rw [hin]
    have h1 := mul_le_mul_of_nonneg_left (hnd s t) (hr0' s)
    have h2 := eta_part (a := η s) (b := η t) (R := r s) h0 hμ
    simp only [hA]
    linarith
  have hsq : ∀ t, 0 ≤ μ * (1 - μ) / 4 * (η t) ^ 2 := by intro t; positivity
  have hsq2 : ∀ s t, 0 ≤ μ * (1 - μ) / 4 * (η t - η s) ^ 2 := by intro s t; positivity
  have hrsmall : ∀ t, 2 * μ * r t ^ 2 ≤ 1 := by
    intro t
    have := pow_le_one₀ (hr0' t) (hr1' t) (n := 2)
    linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * μ ≤ 1) (sq_nonneg (r t))]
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
  have hu2 : ∀ t, u / 2 * (ρ ^ t) ^ 2 ≤ u := by
    intro t
    have := pow_le_one₀ (hp0 t).le (hp1 t) (n := 2)
    linarith [mul_le_mul_of_nonneg_left this hu0.le]
  have hsepρ : ∀ i j : ℕ, i ≠ j → (1 - ρ) * ρ ^ i ≤ |ρ ^ j - ρ ^ i| := by
    intro i j hij
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · have h1 : ρ ^ j ≤ ρ ^ (i + 1) := pow_le_pow_of_le_one hρ0.le hρ1.le hlt
      rw [pow_succ] at h1
      have h2 := neg_abs_le (ρ ^ j - ρ ^ i)
      linarith
    · have h1 : ρ ^ i ≤ ρ ^ (j + 1) := pow_le_pow_of_le_one hρ0.le hρ1.le hlt
      rw [pow_succ] at h1
      have h2 := le_abs_self (ρ ^ j - ρ ^ i)
      have h3 := hp0 j
      have h4 : (1 - ρ) * ρ ^ i ≤ (1 - ρ) * (ρ ^ j * ρ) := mul_le_mul_of_nonneg_left h1 (by linarith)
      have h5 : 0 ≤ ρ ^ j * (1 - ρ) ^ 2 := by positivity
      linarith
  have hbig1 : ∀ t, ‖w ^ t - h‖ ≤ Hh := by
    intro t
    refine (norm_sub_le _ _).trans ?_
    rw [hwn]; linarith [hp1 t]
  have hbig2 : ‖z * w - h‖ ≤ Hh := (norm_sub_le _ _).trans (by linarith)
  have hpair : ∀ s t, 1 ≤ s → 1 ≤ t → s ≠ t →
      A s + ⟪Yn s - Gn s, Gn t - Gn s⟫_ℝ + r s * ‖Gn t - Gn s‖ ≤ A t := by
    intro s t hs1 ht1 hst
    apply hred
    rcases Nat.lt_or_ge s 2 with h2 | h2
    · have hs' : s = 1 := by omega
      subst hs'
      have ht2 : 2 ≤ t := by omega
      rw [hG1'.1, hG1'.2, (hG2' t ht2).1, (hG2' t ht2).2, hy1 1 le_rfl, pow_one, zero_add]
      have c3 : ⟪z * w - h, w ^ t - h⟫_ℝ ≤ Hh * Hh :=
        (real_inner_le_norm _ _).trans (mul_le_mul hbig2 (hbig1 t) (norm_nonneg _) (by linarith))
      have c4 : r 1 * ‖w ^ t - h‖ ≤ 1 * Hh := mul_le_mul (hr1' 1) (hbig1 t) (norm_nonneg _) (by norm_num)
      have c5 := hgap t ht2
      have e : (η t - η 1) ^ 2 = (η 1 - η t) ^ 2 := by ring
      have c6 : 0 ≤ u / 2 * (ρ ^ t) ^ 2 := by positivity
      rw [e]
      linarith [hrsmall 1, hHH]
    · rcases Nat.lt_or_ge t 2 with h3 | h3
      · have ht' : t = 1 := by omega
        subst ht'
        rw [hG1'.1, hG1'.2, (hG2' s h2).1, (hG2' s h2).2, hy1 s hs1, zero_add]
        have e1 : z * w ^ s - w ^ s = (z - 1) * w ^ s := by ring
        have c1 : ‖h - w ^ s‖ ≤ Hh := by rw [norm_sub_rev]; exact hbig1 s
        have c2 : ‖(z - 1) * w ^ s‖ ≤ Hh := by
          rw [norm_mul, hwn]
          have : ‖z - 1‖ * ρ ^ s ≤ ‖z - 1‖ * 1 := mul_le_mul_of_nonneg_left (hp1 s) hz10
          linarith
        have c3 : ⟪z * w ^ s - w ^ s, h - w ^ s⟫_ℝ ≤ Hh * Hh := by
          rw [e1]
          exact (real_inner_le_norm _ _).trans (mul_le_mul c2 c1 (norm_nonneg _) (by linarith))
        have c4 : r s * ‖h - w ^ s‖ ≤ 1 * Hh := mul_le_mul (hr1' s) c1 (norm_nonneg _) (by norm_num)
        have c5 := hgap s h2
        have c6 : u ≤ Hh := by linarith
        linarith [hrsmall s, hu2 s, hHH]
      · rw [(hG2' s h2).1, (hG2' s h2).2, (hG2' t h3).1, (hG2' t h3).2, hy1 s hs1]
        have hK0 : K ≠ 0 := by omega
        set v := om K ^ s with hv
        have hv1 : ‖v‖ = 1 := norm_om_pow K s
        set i := (t + (K - 1) * s) % K with hi
        have hiK : i < K := Nat.mod_lt _ (by omega)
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
        have c1 := pair_soft (n := z - 1) (a := ρ ^ s) (b := ρ ^ t) (μ := μ) (r₀ := r₀) (l := 1 - ρ) (ε := mm * s₀) hK hiK h0.le hμ
          (hp0 s) (hp0 t) (by rw [← hu]; exact hu0) (mul_pos hmarg hs₀0) (hcone i hiK) (by linarith) (by linarith) hr0 hr1 hr2 (by rw [← hu]; exact hr3) (hsepρ s t hst)
        rw [← hu] at c1
        have c2 := hsq2 s t
        have c3 : r s = r₀ * ρ ^ s := by simp only [hr]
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
    have h1 := mul_le_mul_of_nonneg_left e3 (hr0' s)
    have h2 := eta_part (a := η s) (b := 0) (R := r s) h0 hμ
    have goal : Ay s + ⟪yn s - Gy s, 0 - Gy s⟫_ℝ + r s * ‖Gy s‖ + 2 * μ * r s ^ 2 ≤ μ * (1 - μ) / 4 * η s ^ 2 := by
      rcases Nat.lt_or_ge s 2 with h3 | h3
      · have hs' : s = 1 := by omega
        subst hs'
        rw [hG1'.1, hG1'.2, hy1 1 le_rfl, pow_one, zero_add]
        have c1 : ‖h‖ ≤ Hh := by linarith
        have c3 : ⟪z * w - h, 0 - h⟫_ℝ ≤ Hh * Hh := by
          refine (real_inner_le_norm _ _).trans (mul_le_mul hbig2 ?_ (norm_nonneg _) (by linarith))
          rw [zero_sub, norm_neg]; exact c1
        have c4 : r 1 * ‖h‖ ≤ 1 * Hh := mul_le_mul (hr1' 1) c1 (norm_nonneg _) (by norm_num)
        have c6 : (Λ * (g₀ / 2)) ^ 2 ≤ η 1 ^ 2 := by
          have : η 1 = Λ := by simp only [hη, q, mul_one]
          rw [this]
          apply pow_le_pow_left₀ (by positivity)
          linarith [mul_le_mul_of_nonneg_left (by linarith : g₀ / 2 ≤ 1) hΛ0.le]
        have c8 := mul_le_mul_of_nonneg_left c6 (by positivity : 0 ≤ μ * (1 - μ) / 4)
        linarith [hrsmall 1, hHH]
      · rw [(hG2' s h3).1, (hG2' s h3).2, hy1 s hs1]
        have e4 : z * w ^ s - w ^ s = (z - 1) * w ^ s := by ring
        rw [e4, inner_sub_right, inner_zero_right, hself, hwn]
        have c1 := hsq s
        have hru : 8 * r₀ ≤ u := by
          have : u * (1 - ρ) ^ 2 ≤ u * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith) (by linarith)) hu0.le
          linarith
        have c2 : r s * ρ ^ s = r₀ * (ρ ^ s) ^ 2 := by simp only [hr]; ring
        have c3 : 2 * μ * r s ^ 2 ≤ r₀ * (ρ ^ s) ^ 2 := by
          have : 2 * μ * r s ^ 2 = 2 * μ * r₀ ^ 2 * (ρ ^ s) ^ 2 := by simp only [hr]; ring
          rw [this]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          linarith [mul_le_mul_of_nonneg_left hr1 hr0.le, mul_le_mul_of_nonneg_right (by linarith : 2 * μ ≤ 1) (sq_nonneg r₀)]
        have c5 : 8 * r₀ * (ρ ^ s) ^ 2 ≤ u * (ρ ^ s) ^ 2 := mul_le_mul_of_nonneg_right hru (sq_nonneg _)
        have c6 : 0 ≤ r₀ * (ρ ^ s) ^ 2 := by positivity
        rw [c2]
        linarith
    rw [e2]
    simp only [hA]
    have e5 : (0 - η s) ^ 2 = η s ^ 2 := by ring
    rw [e5] at h2
    linarith
  have hηC : ∀ t, |η t| ≤ Cη := fun t => (hηb t).trans (by
    have := mul_le_mul_of_nonneg_left (hp1 t) hCη0; linarith)
  have hAy01 : ∀ t, 0 ≤ Ay t ∧ Ay t ≤ u := by
    intro t
    simp only [hAy]; split_ifs
    · exact ⟨le_refl _, hu0.le⟩
    · exact ⟨by positivity, hu2 t⟩
  have hApos : ∀ t, 0 ≤ A t := by
    intro t
    have := hsq t
    simp only [hA]; linarith [(hAy01 t).1]
  have hAup : ∀ t, A t ≤ u + Cη ^ 2 := by
    intro t
    have h1 : η t ^ 2 ≤ Cη ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hηC t) 2
    have h2 : μ * (1 - μ) / 2 * η t ^ 2 ≤ 1 * η t ^ 2 := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg μ]) (sq_nonneg _)
    simp only [hA]; linarith [(hAy01 t).2]
  have hYC : ∀ t, ‖Yn t‖ ≤ CY := fun t => (hYb t).trans (by
    have := mul_le_mul_of_nonneg_left (hp1 t) hCY0; linarith)
  have hGC : ∀ t, ‖Gn (t + 1)‖ ≤ CG := fun t => (hGb t).trans (by
    have := mul_le_mul_of_nonneg_left (hp1 (t + 1)) hCG0; linarith)
  have hCη2 : 0 ≤ Cη ^ 2 := sq_nonneg _
  obtain ⟨f, g, hcl, hg00, hgr⟩ := exists_interp_inf (E := V) (B := u + Cη ^ 2 + CY + CG + 1) h0.le (by linarith : μ ≤ 1)
    (Y := fun s => Yn (s + 1)) (G := fun s => Gn (s + 1)) (A := fun s => A (s + 1)) (r := fun s => r (s + 1))
    (fun s => hr0' _) (fun s => hApos _) (fun s => (hAup _).trans (by linarith))
    (fun s => (norm_sub_le _ _).trans (by linarith [hYC (s + 1), hGC s])) (fun s => (hr1' _).trans (by linarith))
    (fun s => (hGC s).trans (by linarith))
    (fun s t hst => hpair _ _ (by omega) (by omega) (by omega)) (fun s => hzero _ (by omega))
  have hY0 : Λ ≤ ‖Yn 0‖ := by
    have h1 := PiLp.norm_apply_le (Yn 0) false
    have h2 : (Yn 0) false = ((η 0 : ℝ) : ℂ) := rfl
    rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
    exact hη0 ▸ (le_abs_self _).trans h1
  set a := Yn 0 with ha
  have ha1 : Yn 1 = a := by
    apply V_ext
    · show yn 1 = yn 0
      simp only [hyn]; norm_num
    · show ((η 1 : ℝ) : ℂ) = (η 0 : ℂ)
      simp only [hη, q]
  -- how close settings must be
  have hι6 : ι ≤ ι ^ 6 := by
    have h1 : 1 ≤ ι ^ 5 := one_le_pow₀ (by linarith)
    have := mul_le_mul_of_nonneg_left h1 hι0.le
    linarith
  have hCY5 : CY ≤ 5 * ι ^ 6 := by rw [hCY, hCη]; linarith
  have hCG5 : CG ≤ 5 * ι ^ 6 := by
    have h2 : 1000 * ι ≤ ι ^ 6 := by
      have h1 : 1000 ≤ ι ^ 5 := hι1.trans (le_self_pow₀ (by linarith) (by norm_num))
      have := mul_le_mul_of_nonneg_left h1 hι0.le
      linarith
    rw [hCG, hCη]; linarith
  set Cst : ℝ := 2 / (ρ - α) ^ 2 with hCst
  have hCst2 : Cst = 2 * ι ^ 2 := by rw [hCst, hgapρ, hι]; field_simp
  have hCst0 : 0 < Cst := by rw [hCst2]; positivity
  have ha0 : 0 < ‖a‖ := lt_of_lt_of_le hΛ0 hY0
  have ha5 : ‖a‖ ≤ 5 * ι ^ 6 := by
    have := hYb 0
    rw [pow_zero, mul_one] at this
    exact this.trans hCY5
  have hw0 : 0 < ‖a‖⁻¹ := inv_pos.2 ha0
  refine ⟨_, _, ‖a‖⁻¹ • a, isClass_scale hw0 hcl, by simp [hg00], ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hw0.le, inv_mul_cancel₀ ha0.ne']
  rintro ⟨β, γ⟩ hβd hγd hp t ht1
  simp only at hβd hγd ⊢
  rw [hb_scale hw0.ne', norm_smul, Real.norm_of_nonneg hw0.le]
  set δ : ℝ := μ ^ 14 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδT : Cst * (δ * (4 * CY + CG)) ≤ r₀ := by
    have h1 : δ * (4 * CY + CG) ≤ δ * (25 * ι ^ 6) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    have h2 := mul_le_mul_of_nonneg_left h1 hCst0.le
    have h3 : Cst * (δ * (25 * ι ^ 6)) = 50 * μ ^ 6 := by
      rw [hCst2, hδ]
      calc _ = 50 * (ι * μ) ^ 8 * μ ^ 6 := by ring
        _ = _ := by rw [hιμ]; ring
    have h4 : 50 * μ ^ 6 ≤ μ ^ 5 := by
      have := mul_le_mul_of_nonneg_right hμ (by positivity : 0 ≤ μ ^ 5)
      have h5 : 0 < μ ^ 5 := by positivity
      linarith
    rw [hr₀]; linarith
  set X : ℕ → V := fr (fun t y => μ • y + (1 - μ) • Gn t) β γ a a with hX
  obtain ⟨b1, b2, b3, b4⟩ := region9_roots (k := μ) h0 hμ hp le_rfl (by linarith)
  rw [← hα] at b3 b4
  have herr : ∀ t, ‖X t - Yn t‖ ≤ r t := by
    intro t
    have h1 := two_root_growth (e := fun t => X t - Yn t)
      (f := fun t => (β - β₀) • (Yn t - Yn (t - 1)) - (γ - γ₀) • (μ • Yn t + (1 - μ) • Gn t))
      (A := 1 + β - γ * μ) (B := β) (a := α) (ρ := ρ) (F := δ * (4 * CY + CG)) (by linarith) hρa hρ1.le b1 b2 b3 b4 (by positivity)
      ?_ ?_ t
    · have e0 : ‖X 0 - Yn 0‖ = 0 := by
        show ‖a - Yn 0‖ = 0
        rw [← ha, sub_self, norm_zero]
      have e1 : ‖X 1 - Yn 1‖ = 0 := by
        show ‖a - Yn 1‖ = 0
        rw [ha1, sub_self, norm_zero]
      rw [e0, e1, zero_add, zero_add] at h1
      simp only [hr]
      exact h1.trans (mul_le_mul_of_nonneg_right hδT (hp0 t).le)
    · intro t
      have hXr : X (t + 2) = X (t + 1) + β • (X (t + 1) - X t) - γ • (μ • X (t + 1) + (1 - μ) • Gn (t + 1)) := rfl
      have cs : ∀ (c : ℝ) (v : V), (c : ℂ) • v = c • v := fun c v => by
        ext i; simp [Complex.real_smul]
      simp only [Nat.add_sub_cancel]
      rw [cs, cs, hXr, hnom]
      module
    · intro t
      simp only [Nat.add_sub_cancel]
      have h1 := hYb (t + 1)
      have h2 : ‖Yn t‖ ≤ 2 * CY * ρ ^ (t + 1) := by
        refine (hYb t).trans ?_
        rw [pow_succ]
        have : CY * ρ ^ t * 1 ≤ CY * ρ ^ t * (2 * ρ) := mul_le_mul_of_nonneg_left (by linarith) (by have := hp0 t; positivity)
        linarith
      have h3 := hGb t
      have hq : 0 < ρ ^ (t + 1) := hp0 _
      have hYq : 0 ≤ CY * ρ ^ (t + 1) := by positivity
      have k1 : ‖(β - β₀) • (Yn (t + 1) - Yn t)‖ ≤ δ * (3 * CY * ρ ^ (t + 1)) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hβd ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) hδ0.le
      have k2 : ‖(γ - γ₀) • (μ • Yn (t + 1) + (1 - μ) • Gn (t + 1))‖ ≤ δ * ((CY + CG) * ρ ^ (t + 1)) := by
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul hγd ?_ (norm_nonneg _) hδ0.le
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg h1μ.le]
        have k3 : μ * ‖Yn (t + 1)‖ ≤ 1 * ‖Yn (t + 1)‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        have k4 : (1 - μ) * ‖Gn (t + 1)‖ ≤ 1 * ‖Gn (t + 1)‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        linarith
      refine (norm_sub_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
      ring
  have hhb : hb g β γ a a t = X t := by
    refine hb_eq_fr_upto (H := t) (fun s hs => ?_) t (by omega)
    exact hgr s _ (herr (s + 1))
  rw [hhb]
  have hsize : ρ ^ t ≤ ‖X t‖ := by
    have h1 := PiLp.norm_apply_le (X t - Yn t) true
    have h2 := PiLp.norm_apply_le (X t) true
    have h3 : (X t - Yn t) true = X t true - z * w ^ t := by
      show X t true - yn t = _
      rw [hy1 t ht1]
    rw [h3] at h1
    have h4 := norm_sub_norm_le (z * w ^ t) (X t true)
    rw [norm_sub_rev, norm_mul, hwn] at h4
    have h5 := herr t
    have hru : r₀ ≤ u := by
      have h7 : u * (1 - ρ) ^ 2 ≤ u * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith) (by linarith)) hu0.le
      linarith
    have h6 : r t ≤ u * ρ ^ t := by simp only [hr]; exact mul_le_mul_of_nonneg_right hru (hp0 t).le
    have hz1 : 1 + u ≤ ‖z‖ := by
      have a1 := Complex.abs_re_le_norm z
      have a2 := le_abs_self z.re
      linarith
    have h7 : (1 + u) * ρ ^ t ≤ ‖z‖ * ρ ^ t := mul_le_mul_of_nonneg_right hz1 (hp0 t).le
    linarith
  have hinv : μ ^ 7 ≤ ‖a‖⁻¹ := by
    rw [← one_div, le_div_iff₀ ha0]
    have h1 := mul_le_mul_of_nonneg_left ha5 (by positivity : 0 ≤ μ ^ 7)
    have h2 : μ ^ 7 * (5 * ι ^ 6) = 5 * μ := by
      calc _ = 5 * (ι * μ) ^ 6 * μ := by ring
        _ = _ := by rw [hιμ]; ring
    rw [h2] at h1
    linarith
  exact mul_le_mul hinv hsize (hp0 t).le hw0.le

end Tuning
