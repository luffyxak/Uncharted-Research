import Tower.Phase
import Mathlib.Data.Real.Pi.Bounds

/-! The ladder: for weak friction, among the curvatures `1/8` and `(1 + 3/2^j)/8`, `j ≤ J`, one quadratic is not near zero at step `n+1`.
This is the only place where single steps matter: every single quadratic passes through zero again and again. -/

namespace Tuning
open Real

lemma arctan_nonneg' {x : ℝ} (h : 0 ≤ x) : 0 ≤ arctan x := by
  rw [← arctan_zero]; exact arctan_strictMono.monotone h

lemma arctan_le_self' {x : ℝ} (h : 0 ≤ x) : arctan x ≤ x := by
  rcases h.eq_or_lt with h | h
  · rw [← h, arctan_zero]
  · have h0 : 0 < arctan x := by rw [← arctan_zero]; exact arctan_strictMono h
    have h1 := lt_tan h0 (arctan_lt_pi_div_two x)
    rw [tan_arctan] at h1; exact h1.le

/-- halving argument: a sequence that at most halves, starts above `b` and ends below `2b`, has a member in `[b, 2b]` -/
lemma halving {D : ℕ → ℝ} {b : ℝ} {J : ℕ} (h0 : b ≤ D 0) (hh : ∀ j, D j ≤ 2 * D (j + 1)) (hJ : D J ≤ 2 * b) :
    ∃ j ≤ J, b ≤ D j ∧ D j ≤ 2 * b := by
  induction J with
  | zero => exact ⟨0, le_refl _, h0, hJ⟩
  | succ J ih =>
    by_cases h : b ≤ D (J + 1)
    · exact ⟨J + 1, le_refl _, h, hJ⟩
    · push_neg at h
      obtain ⟨j, hj, h1⟩ := ih (by linarith [hh J])
      exact ⟨j, by omega, h1⟩

lemma arccos_double {c c0 : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (h : c0 ≤ 2 * c ^ 2 - 1) : 2 * arccos c ≤ arccos c0 := by
  have h2 : arccos c ≤ π / 2 := arccos_le_pi_div_two.2 h0
  have h3 : arccos (2 * c ^ 2 - 1) = 2 * arccos c := by
    rw [← arccos_cos (x := 2 * arccos c) (by linarith [arccos_nonneg c]) (by linarith), cos_two_mul, cos_arccos (by linarith) h1]
  rw [← h3]; exact arccos_le_arccos h

lemma arccos_close {c e m : ℝ} (h0 : 0 ≤ c - e) (he : 0 ≤ e) (h1 : c < 1) (hm : 0 ≤ m) (h : 18 * m ^ 2 * e ≤ 1) :
    m * (arccos (c - e) - arccos c) ≤ π / 6 := by
  set w := arccos c with hw
  set d := arccos (c - e) - w with hd
  have d0 : 0 ≤ d := by rw [hd]; linarith [arccos_le_arccos (by linarith : c - e ≤ c)]
  have w0 : 0 ≤ w := arccos_nonneg c
  have t1 : w + d ≤ π / 2 := by rw [hd]; linarith [arccos_le_pi_div_two.2 h0]
  have e1 : cos w = c := cos_arccos (by linarith) h1.le
  have e2 : cos (w + d) = c - e := by rw [hd, add_sub_cancel]; exact cos_arccos (by linarith) (by linarith)
  have pp := pi_pos
  have s1 : 2 / π * (d / 2) ≤ sin (d / 2) := mul_le_sin (by linarith) (by linarith)
  have s2 : sin (d / 2) ≤ sin (w + d / 2) := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have s3 : e = 2 * sin (w + d / 2) * sin (d / 2) := by
    have : e = cos w - cos (w + d) := by rw [e1, e2]; ring
    rw [this, cos_sub_cos]
    rw [show (w + (w + d)) / 2 = w + d / 2 by ring, show (w - (w + d)) / 2 = -(d / 2) by ring, sin_neg]; ring
  have s4 : 0 ≤ 2 / π * (d / 2) := by positivity
  have s5 : 2 * (2 / π * (d / 2)) ^ 2 ≤ e := by
    rw [s3]
    have := mul_le_mul (s1.trans s2) s1 s4 (s4.trans (s1.trans s2))
    nlinarith
  have s6 : (m * d) ^ 2 ≤ (π / 6) ^ 2 := by
    have a1 : 2 * (2 / π * (d / 2)) ^ 2 = 2 * d ^ 2 / π ^ 2 := by field_simp; ring
    rw [a1, div_le_iff₀ (by positivity)] at s5
    have a2 := mul_le_mul_of_nonneg_left s5 (sq_nonneg m)
    have a3 := mul_le_mul_of_nonneg_right h (sq_nonneg π)
    have b1 : (m * d) ^ 2 = m ^ 2 * (2 * d ^ 2) / 2 := by ring
    have b2 : (π / 6) ^ 2 = π ^ 2 / 36 := by ring
    have b3 : 18 * m ^ 2 * e * π ^ 2 = 18 * (m ^ 2 * (e * π ^ 2)) := by ring
    rw [b1, b2]; rw [b3] at a3
    clear b1 b2 b3 a1 s5
    generalize m ^ 2 * (2 * d ^ 2) = X at *
    generalize m ^ 2 * (e * π ^ 2) = Y at *
    generalize π ^ 2 = Z at *
    linarith
  exact abs_le_of_sq_le_sq' s6 (by positivity) |>.2

/-- choosing the rung -/
lemma pick_rung {m c E b : ℝ} {J : ℕ} (hm : 0 ≤ m) (hE : 0 ≤ E) (h0 : 0 ≤ c - E) (h1 : c < 1) (hJ : 18 * m ^ 2 ≤ 2 ^ J) (hE1 : E ≤ 1)
    (hb0 : b ≤ m * arccos c) (hb : π / 6 ≤ 2 * b) (hc : 4 * (1 - c) ≤ 1 - (c - E)) :
    ∃ j ≤ J, b ≤ m * (arccos (c - E / 2 ^ j) - arccos c) ∧ m * (arccos (c - E / 2 ^ j) - arccos c) ≤ 2 * b := by
  have p2 : ∀ j : ℕ, E / 2 ^ j ≤ E := fun j => div_le_self hE (one_le_pow₀ (by norm_num))
  have p3 : ∀ j : ℕ, 0 ≤ E / 2 ^ j := fun j => by positivity
  refine halving (D := fun j => m * (arccos (c - E / 2 ^ j) - arccos c)) ?_ ?_ ?_
  · simp only [pow_zero, div_one]
    have := arccos_double (c0 := c - E) (by linarith) h1.le (by nlinarith)
    have := mul_le_mul_of_nonneg_left (by linarith : arccos c ≤ arccos (c - E) - arccos c) hm
    linarith
  · intro j
    have h := ph_mid (ρ := 0) hm le_rfl zero_le_one (a := c - E / 2 ^ j) (b := c) (by linarith [p2 j]) (by linarith [p3 j]) h1
    have e : (c - E / 2 ^ j + c) / 2 = c - E / 2 ^ (j + 1) := by rw [pow_succ]; field_simp; ring
    rw [e] at h
    simp only [ph, zero_mul, arctan_zero] at h
    simp only; linarith
  · refine le_trans (arccos_close (by linarith [p2 J]) (p3 J) h1 hm ?_) hb
    have : 0 < (2 : ℝ) ^ J := by positivity
    rw [mul_div_assoc', div_le_one this]
    nlinarith [sq_nonneg m]

set_option maxHeartbeats 800000 in
/-- choosing the rung when the extra angle grows with the curvature (momentum at most one) -/
lemma pick_rung' {m ρ c E : ℝ} {J : ℕ} (hm : 0 ≤ m) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hE : 0 ≤ E) (h0 : 0 ≤ c - E) (h1 : c < 1) (hJ : 18 * m ^ 2 ≤ 2 ^ J) (hE1 : E ≤ 1)
    (hb0 : π / 3 ≤ m * arccos c) (hc : 4 * (1 - c) ≤ 1 - (c - E)) :
    ∃ j ≤ J, π / 3 ≤ ph m ρ (c - E / 2 ^ j) - ph m ρ c ∧ ph m ρ (c - E / 2 ^ j) - ph m ρ c ≤ 2 * (π / 3) := by
  have p2 : ∀ j : ℕ, E / 2 ^ j ≤ E := fun j => div_le_self hE (one_le_pow₀ (by norm_num))
  have p3 : ∀ j : ℕ, 0 ≤ E / 2 ^ j := fun j => by positivity
  refine halving (D := fun j => ph m ρ (c - E / 2 ^ j) - ph m ρ c) ?_ ?_ ?_
  · simp only [pow_zero, div_one]
    have := arccos_double (c0 := c - E) (by linarith) h1.le (by nlinarith)
    have := mul_le_mul_of_nonneg_left (by linarith : arccos c ≤ arccos (c - E) - arccos c) hm
    have := kap_anti (ρ := ρ) (a := c - E) (b := c) hρ0 h0 (by linarith) h1
    rw [ph_eq, ph_eq]; linarith
  · intro j
    have h := ph_mid (m := m) (ρ := ρ) hm hρ0 hρ1 (a := c - E / 2 ^ j) (b := c) (by linarith [p2 j]) (by linarith [p3 j]) h1
    have e : (c - E / 2 ^ j + c) / 2 = c - E / 2 ^ (j + 1) := by rw [pow_succ]; field_simp; ring
    rw [e] at h
    simp only; linarith
  · have h2 := arccos_close (c := c) (e := E / 2 ^ J) (m := m) (by linarith [p2 J]) (p3 J) h1 hm (by
      have : 0 < (2 : ℝ) ^ J := by positivity
      rw [mul_div_assoc', div_le_one this]
      nlinarith [sq_nonneg m])
    have h3 := kap_nonneg_part (c := c - E / 2 ^ J) hρ0
    have h4 := kap_pos ρ c
    simp only [ph_eq]; linarith

/-- the curvatures of the ladder -/
def Rung (J : ℕ) (l : ℝ) : Prop := l = 1 / 8 ∨ ∃ j ≤ J, l = (1 + 3 / 2 ^ j) / 8

lemma cos_window {d : ℝ} (h1 : π / 3 - 1 / 10 ≤ d) (h2 : d ≤ 2 * (π / 3) + 1 / 10) : |cos d| ≤ 5 / 8 := by
  have pp := pi_gt_three
  have key : cos (π / 3 - 1 / 10) ≤ 5 / 8 := by
    rw [cos_sub, cos_pi_div_three, sin_pi_div_three]
    have h3 : √3 ≤ 1.7321 := by rw [sqrt_le_left (by norm_num)]; norm_num
    have h4 : sin (1 / 10 : ℝ) ≤ 1 / 10 := sin_le (by norm_num)
    have h5 : 0 ≤ sin (1 / 10 : ℝ) := sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith)
    have h6 := cos_le_one (1 / 10 : ℝ)
    nlinarith [sqrt_nonneg 3]
  rw [abs_le]
  constructor
  · have h3 : cos (π - (π / 3 - 1 / 10)) ≤ cos d := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [cos_pi_sub] at h3; linarith
  · exact (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1).trans key

set_option maxHeartbeats 1600000 in
/-- **Ladder lemma.** -/
theorem ladder {μ β γ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 100000) (hβ0 : 9 / 10 ≤ β) (hβ2 : β ≤ 1 ∨ (1 < β ∧ (β - 1) ^ 2 ≤ 96 * (γ * μ))) (hβ3 : β ≤ 2)
    (hγ : 0 < γ) (hγ1 : γ ≤ 2 * (1 + β)) {n J : ℕ} (hJ : 18 * ((n : ℝ) + 1 / 2) ^ 2 ≤ 2 ^ J) :
    ∃ l, Rung J l ∧ 1 / 25 * (min 1 β) ^ (n + 1) ≤ q β (γ * l) (n + 1) ^ 2 := by
  have pp := pi_gt_three
  have pp2 := pi_lt_d2
  obtain ⟨r, hr⟩ : ∃ r, r = √β := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact sqrt_pos.2 (by linarith)
  have hr2 : β = r ^ 2 := by rw [hr, sq_sqrt (by linarith)]
  have hr9 : 9 / 10 ≤ r := by nlinarith
  have hr3 : r ≤ 3 / 2 := by nlinarith
  obtain ⟨c, hc⟩ : ∃ c, c = (1 + β - γ * (1 / 8)) / (2 * r) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 3 * γ / (16 * r) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hcr : 1 + β - γ * (1 / 8) = 2 * r * c := by rw [hc]; field_simp; ring
  have hEr : 2 * r * E = 3 * γ / 8 := by rw [hE]; field_simp; ring
  have hc0 : 0 ≤ c - E := by
    have : 0 ≤ 2 * r * (c - E) := by rw [mul_sub, ← hcr, hEr]; linarith
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have hmin1 : (min 1 β) ^ (n + 1) ≤ 1 := pow_le_one₀ (le_min zero_le_one (by linarith)) (min_le_left _ _)
  have hmin : (min 1 β) ^ (n + 1) ≤ (r ^ n) ^ 2 := by
    rcases le_total β 1 with h | h
    · rw [min_eq_right h, pow_succ, ← pow_mul, mul_comm n 2, pow_mul, ← hr2]
      exact mul_le_of_le_one_right (by positivity) h
    · refine hmin1.trans ?_
      rw [← pow_mul, mul_comm n 2, pow_mul, ← hr2]; exact one_le_pow₀ h
  rcases le_or_lt 1 c with hc1 | hc1
  · -- real roots
    have hβ1 : β ≤ 1 := by
      rcases hβ2 with h | ⟨h, h'⟩
      · exact h
      · exfalso
        have h2 : 2 * r ≤ 1 + β - γ * (1 / 8) := by rw [hcr]; nlinarith
        have r1 : 1 < r := by nlinarith
        have h3 : γ / 8 ≤ (r - 1) ^ 2 := by nlinarith
        have h4 : 4 * (r - 1) ^ 2 ≤ (β - 1) ^ 2 := by
          have : β - 1 = (r - 1) * (r + 1) := by rw [hr2]; ring
          rw [this, mul_pow, mul_comm]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
        nlinarith
    have r1 : r ≤ 1 := by nlinarith
    refine ⟨1 / 8, Or.inl rfl, ?_⟩
    have h := q_slow (β := β) (g := γ * (1 / 8)) (ρ := r) (by linarith) hr0 r1 (by rw [hcr, hr2]; nlinarith) (n + 1)
    have h2 := pow_le_pow_left₀ (by positivity) h 2
    have h3 : (min 1 β) ^ (n + 1) ≤ (r ^ (n + 1)) ^ 2 := by
      rw [min_eq_right hβ1, ← pow_mul, mul_comm _ 2, pow_mul, ← hr2]
    have : 0 ≤ (min 1 β) ^ (n + 1) := by positivity
    linarith
  -- complex roots
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (n : ℝ) + 1 / 2 := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  rw [← hm] at hJ
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 - r) / (1 + r) := ⟨_, rfl⟩
  have hcE : 4 * (1 - c) ≤ 1 - (c - E) := by
    have h1 : 3 * (1 - c) ≤ E := by
      have : 2 * r * (3 * (1 - c)) ≤ 2 * r * E := by
        rw [hEr]
        have : 2 * r * (3 * (1 - c)) = 3 * (2 * r - 2 * r * c) := by ring
        rw [this, ← hcr, hr2]; nlinarith [sq_nonneg (r - 1)]
      exact le_of_mul_le_mul_left this (by positivity)
    linarith
  have hE1 : E ≤ 1 := by linarith
  -- a good phase gives a large value
  have good : ∀ l c' : ℝ, 1 + β - γ * l = 2 * r * c' → 0 ≤ c' → c' < 1 → 7 / 20 ≤ |sin (ph m ρ c')| → 1 / 25 * (min 1 β) ^ (n + 1) ≤ q β (γ * l) (n + 1) ^ 2 := by
    intro l c' h1 h2 h3 h4
    obtain ⟨D, hD, hid⟩ := q_phase hr0 hr2 h1 h2 h3
    have hid := hid n
    rw [← hm, ← hρ] at hid
    set S := √((1 - c') / 2)
    set C := √((1 + c') / 2) with hC
    have S0 : 0 < S := sqrt_pos.2 (by linarith)
    have C0 : 0 < C := sqrt_pos.2 (by linarith)
    have C1 : C ≤ 1 := sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow]; linarith⟩
    have hrn : 0 < r ^ n := by positivity
    have k1 : |q β (γ * l) (n + 1)| * (2 * S * C) = r ^ n * (D * |sin (ph m ρ c')|) := by
      rw [← abs_of_pos (by positivity : 0 < 2 * S * C), ← abs_mul, hid, abs_mul, abs_mul, abs_of_pos hrn, abs_of_nonneg (by have := mul_pos (by linarith : 0 < 1 + r) S0; linarith : 0 ≤ D)]
    have k2 : r ^ n * ((1 + r) * S * (7 / 20)) ≤ |q β (γ * l) (n + 1)| * (2 * S * C) := by
      rw [k1]; apply mul_le_mul_of_nonneg_left _ hrn.le
      exact mul_le_mul hD h4 (by norm_num) (by have := mul_pos (by linarith : 0 < 1 + r) S0; linarith)
    have k3 : |q β (γ * l) (n + 1)| * (2 * S * C) ≤ |q β (γ * l) (n + 1)| * (2 * S) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    have k4 : r ^ n * (1 / 5) ≤ |q β (γ * l) (n + 1)| := by
      have : r ^ n * (1 / 5) * (2 * S) ≤ |q β (γ * l) (n + 1)| * (2 * S) := by
        refine le_trans ?_ (k2.trans k3)
        have : r ^ n * S * (2 / 5) ≤ r ^ n * S * ((1 + r) * (7 / 20)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      exact le_of_mul_le_mul_right this (by positivity)
    have k5 := pow_le_pow_left₀ (by positivity) k4 2
    rw [sq_abs, mul_pow] at k5
    linarith
  have rung : ∀ j : ℕ, 1 + β - γ * ((1 + 3 / 2 ^ j) / 8) = 2 * r * (c - E / 2 ^ j) := by
    intro j
    have e1 : 2 * r * (E / 2 ^ j) = 3 * γ / 8 / 2 ^ j := by rw [← hEr]; ring
    rw [mul_sub, ← hcr, e1]; field_simp; ring
  have p2 : ∀ j : ℕ, E / 2 ^ j ≤ E := fun j => div_le_self hE0 (one_le_pow₀ (by norm_num))
  have p3 : ∀ j : ℕ, 0 ≤ E / 2 ^ j := fun j => by positivity
  by_cases hs : 1 / 2 ≤ |sin (ph m ρ c)|
  · exact ⟨1 / 8, Or.inl rfl, good _ c hcr (by linarith) hc1 (by linarith)⟩
  push_neg at hs
  have hω0 : 0 ≤ arccos c := arccos_nonneg c
  have hωle : arccos c ≤ π / 2 := arccos_le_pi_div_two.2 (by linarith)
  rcases hβ2 with hβ1 | ⟨hβ1, hsm⟩
  · -- momentum at most one
    have r1 : r ≤ 1 := by nlinarith
    have hρ0 : 0 ≤ ρ := by rw [hρ]; exact div_nonneg (by linarith) (by linarith)
    have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one (by linarith)]; linarith
    have hk0 := kap_pos ρ c
    have hk1 := kap_nonneg_part (c := c) hρ0
    have hph : ph m ρ c = m * arccos c + kap ρ c := ph_eq _ _ _
    have hmω : 0 ≤ m * arccos c := by positivity
    rcases le_or_lt (ph m ρ c) (5 * π / 6) with h5 | h5
    · -- the first descent
      have h6 : ph m ρ c < π / 6 := by
        refine lt_of_not_le fun hh => ?_
        have : 1 / 2 ≤ sin (ph m ρ c) := by
          rcases le_total (ph m ρ c) (π / 2) with h7 | h7
          · rw [← sin_pi_div_six]; exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h7 hh
          · rw [← sin_pi_div_six, ← sin_pi_sub (ph m ρ c)]
            exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
        linarith [le_abs_self (sin (ph m ρ c))]
      refine ⟨1 / 8, Or.inl rfl, ?_⟩
      obtain ⟨D, hD, hid⟩ := q_phase hr0 hr2 hcr (by linarith) hc1
      have i0 := hid 0
      have in' := hid n
      rw [← hρ] at i0; rw [← hm, ← hρ] at in'
      have S0 : 0 < √((1 - c) / 2) := sqrt_pos.2 (by linarith)
      have C0 : 0 < √((1 + c) / 2) := sqrt_pos.2 (by linarith)
      have D0 : 0 ≤ D := by have := mul_pos (by linarith : 0 < 1 + r) S0; linarith
      have q1 : q β (γ * (1 / 8)) (0 + 1) = 1 := rfl
      rw [q1, pow_zero, one_mul, one_mul] at i0
      have hle : ph ((0 : ℕ) + 1 / 2) ρ c ≤ ph m ρ c := by
        rw [ph_eq, ph_eq]
        have : ((0 : ℕ) + 1 / 2 : ℝ) ≤ m := by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [mul_le_mul_of_nonneg_right this hω0]
      have hge : 0 ≤ ph ((0 : ℕ) + 1 / 2) ρ c := by
        rw [ph_eq]; have : 0 ≤ ((0 : ℕ) + 1 / 2 : ℝ) * arccos c := by positivity
        linarith
      have hsin := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hle
      have k1 : r ^ n * (2 * √((1 - c) / 2) * √((1 + c) / 2)) ≤ q β (γ * (1 / 8)) (n + 1) * (2 * √((1 - c) / 2) * √((1 + c) / 2)) := by
        rw [in', i0]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsin D0) (by positivity)
      have k2 := le_of_mul_le_mul_right k1 (by positivity)
      have k3 := pow_le_pow_left₀ (by positivity) k2 2
      have : 0 ≤ (min 1 β) ^ (n + 1) := by positivity
      linarith
    · obtain ⟨j, hj, h7, h8⟩ := pick_rung' (ρ := ρ) (c := c) (E := E) (J := J) hm0 hρ0 hρ1 hE0 hc0 hc1 hJ hE1 (by linarith) hcE
      refine ⟨_, Or.inr ⟨j, hj, rfl⟩, good _ (c - E / 2 ^ j) (rung j) (by linarith [p2 j]) (by linarith [p3 j]) ?_⟩
      have h9 := sin_shift hs (cos_window (d := ph m ρ (c - E / 2 ^ j) - ph m ρ c) (by linarith) (by linarith))
      rwa [add_sub_cancel] at h9
  · -- momentum above one: the extra angle is almost `π/2`
    have r1 : 1 < r := by nlinarith
    have hγμ : γ * μ ≤ γ * (1 / 100000) := mul_le_mul_of_nonneg_left hμ hγ.le
    have hrs : 4 * (r - 1) ^ 2 ≤ 96 * (γ * μ) := by
      have : β - 1 = (r - 1) * (r + 1) := by rw [hr2]; ring
      rw [this, mul_pow, mul_comm] at hsm
      refine le_trans ?_ hsm
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have hkap : ∀ c', 0 ≤ c' → c' ≤ c → 0 ≤ kap ρ c' - π / 2 ∧ kap ρ c' - π / 2 ≤ 1 / 20 := by
      intro c' h1 h2
      have hc'1 : c' < 1 := by linarith
      have h3 : kap ρ c' - π / 2 = arctan (-(ρ * √((1 + c') / (1 - c')))) := by rw [kap, arctan_neg]; ring
      have h4 : 0 ≤ -(ρ * √((1 + c') / (1 - c'))) := by
        rw [← neg_mul]; apply mul_nonneg _ (sqrt_nonneg _)
        rw [hρ, ← neg_div]; exact div_nonneg (by linarith) (by linarith)
      rw [h3]; refine ⟨arctan_nonneg' h4, ?_⟩
      refine (arctan_le_self' h4).trans ?_
      have h5 : (-(ρ * √((1 + c') / (1 - c')))) ^ 2 ≤ (1 / 20) ^ 2 := by
        rw [neg_sq, mul_pow, sq_sqrt (div_nonneg (by linarith) (by linarith)), hρ, div_pow, div_mul_div_comm, div_le_iff₀ (mul_pos (by positivity) (by linarith))]
        have h6 : γ / 40 ≤ 1 - c' := by
          have a1 : γ / 8 - (r - 1) ^ 2 = 2 * r * (1 - c) := by rw [mul_sub, ← hcr, hr2]; ring
          have a2 : 2 * r * (1 - c) ≤ 3 * (1 - c) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          linarith
        have h7 : (1 - r) ^ 2 * (1 + c') ≤ (1 - r) ^ 2 * 2 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        have h8 : (1 : ℝ) * (1 - c') ≤ (1 + r) ^ 2 * (1 - c') := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
        have h9 : (1 + r) ^ 2 * (1 - c') ≥ 4 * (γ / 40) := by nlinarith
        have h10 : (1 - r) ^ 2 = (r - 1) ^ 2 := by ring
        rw [h10] at h7 ⊢
        nlinarith
      exact abs_le_of_sq_le_sq' h5 (by norm_num) |>.2
    have k0 := (hkap c (by linarith) le_rfl)
    have hph : ph m ρ c = m * arccos c + kap ρ c := ph_eq _ _ _
    have hmω : 0 ≤ m * arccos c := by positivity
    have h5 : 5 * π / 6 < ph m ρ c := by
      refine lt_of_not_le fun hh => ?_
      have : 1 / 2 ≤ sin (ph m ρ c) := by
        rcases le_total (ph m ρ c) (π / 2) with h7 | h7
        · rw [← sin_pi_div_six]; exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h7 (by linarith)
        · rw [← sin_pi_div_six, ← sin_pi_sub (ph m ρ c)]
          exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      linarith [le_abs_self (sin (ph m ρ c))]
    obtain ⟨j, hj, h7, h8⟩ := pick_rung (m := m) (c := c) (E := E) (b := π / 3 - 1 / 20) (J := J) hm0 hE0 hc0 hc1 hJ hE1 (by linarith) (by linarith) hcE
    have k1 := (hkap (c - E / 2 ^ j) (by linarith [p2 j]) (by linarith [p3 j]))
    refine ⟨_, Or.inr ⟨j, hj, rfl⟩, good _ (c - E / 2 ^ j) (rung j) (by linarith [p2 j]) (by linarith [p3 j]) ?_⟩
    have e : ph m ρ (c - E / 2 ^ j) - ph m ρ c = m * (arccos (c - E / 2 ^ j) - arccos c) + (kap ρ (c - E / 2 ^ j) - kap ρ c) := by
      rw [ph_eq, ph_eq]; ring
    have h9 := sin_shift hs (cos_window (d := ph m ρ (c - E / 2 ^ j) - ph m ρ c) (by rw [e]; linarith) (by rw [e]; linarith))
    rwa [add_sub_cancel] at h9

end Tuning
