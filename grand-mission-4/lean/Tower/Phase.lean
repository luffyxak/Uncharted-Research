import Quad
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Deriv

/-! Phase of a damped quadratic run by heavy ball from rest. With `β = r²` and `1 + β - g = 2 r cos ω`,
`q (n+1) · sin ω = r^n · D · sin ((n+1/2) ω + κ)`, `D ≥ (1+r) sin(ω/2)`. The phase is a concave function of `cos ω`. -/

namespace Tuning
open Real

/-- closed form from rest -/
lemma q_trig {β g r ω : ℝ} (hβ : β = r ^ 2) (hc : 1 + β - g = 2 * r * cos ω) (n : ℕ) :
    q β g (n + 1) * sin ω = r ^ n * (sin ((n + 1) * ω) - r * sin (n * ω)) := by
  subst hβ
  have : ∀ n : ℕ, q (r ^ 2) g (n + 1) * sin ω = r ^ n * (sin ((n + 1) * ω) - r * sin (n * ω)) ∧
      q (r ^ 2) g (n + 2) * sin ω = r ^ (n + 1) * (sin ((n + 2) * ω) - r * sin ((n + 1) * ω)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [q], ?_⟩
      rw [q_two, hc]
      have e : sin (((0 : ℕ) + 2) * ω) = 2 * sin ω * cos ω := by
        rw [← sin_two_mul]; norm_num
      rw [e]; simp [q]; ring
    | succ n ih =>
      refine ⟨by push_cast at ih ⊢; rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]; exact ih.2, ?_⟩
      rw [q_two, hc]
      have e1 : sin (((n + 1 : ℕ) + 2) * ω) = 2 * cos ω * sin ((n + 2) * ω) - sin ((n + 1) * ω) := by
        have h1 : (((n + 1 : ℕ) : ℝ) + 2) * ω = (n + 2) * ω + ω := by push_cast; ring
        have h2 : ((n : ℝ) + 1) * ω = (n + 2) * ω - ω := by ring
        rw [h1, h2, sin_add, sin_sub]; ring
      have e2 : sin (((n + 1 : ℕ) + 1) * ω) = sin ((n + 2) * ω) := by push_cast; ring_nf
      have e3 : sin (n * ω) = 2 * cos ω * sin ((n + 1) * ω) - sin ((n + 2) * ω) := by
        have h1 : (n : ℝ) * ω = (n + 1) * ω - ω := by ring
        have h2 : ((n : ℝ) + 2) * ω = (n + 1) * ω + ω := by ring
        rw [h1, h2, sin_add, sin_sub]; ring
      rw [e1, e2]
      have i1 := ih.1
      have i2 := ih.2
      rw [e3] at i1
      rw [show n + 1 + 1 = n + 2 from rfl, sub_mul, mul_assoc, mul_assoc (r ^ 2)]
      rw [i1, i2]; ring
  exact (this n).1

/-- the phase as a function of `c = cos ω`; `ρ = (1-r)/(1+r)` -/
noncomputable def ph (m ρ c : ℝ) : ℝ := m * arccos c + (π / 2 - arctan (ρ * √((1 + c) / (1 - c))))

lemma ph_deriv (m ρ : ℝ) {c : ℝ} (h0 : 0 < 1 + c) (h1 : c < 1) :
    HasDerivAt (ph m ρ) (-((m + ρ / ((1 - c) + ρ ^ 2 * (1 + c))) / √(1 - c ^ 2))) c := by
  have hc1 : 0 < 1 - c := by linarith
  have hs2 : 0 < 1 - c ^ 2 := by nlinarith
  have hs : 0 < √(1 - c ^ 2) := sqrt_pos.2 hs2
  have hu : 0 < (1 + c) / (1 - c) := by positivity
  have d1 := (hasDerivAt_arccos (x := c) (by linarith) (by linarith)).const_mul m
  have d2 : HasDerivAt (fun c : ℝ => (1 + c) / (1 - c)) (2 / (1 - c) ^ 2) c := by
    have := ((hasDerivAt_id c).const_add 1).div ((hasDerivAt_id c).const_sub 1) hc1.ne'
    refine this.congr_deriv ?_
    simp only [id]; field_simp; ring
  have d3 := ((d2.sqrt hu.ne').const_mul ρ).arctan
  have d4 := d1.add (d3.const_sub (π / 2))
  refine d4.congr_deriv ?_
  have e1 : √((1 + c) / (1 - c)) = √(1 - c ^ 2) / (1 - c) := by
    rw [show (1 + c) / (1 - c) = (1 - c ^ 2) / (1 - c) ^ 2 by field_simp; ring, sqrt_div' _ (sq_nonneg _), sqrt_sq hc1.le]
  have e2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := sq_sqrt hs2.le
  rw [e1]
  set s := √(1 - c ^ 2) with hsdef
  have hpos : 0 < (1 - c) + ρ ^ 2 * (1 + c) := by positivity
  have hpos2 : 0 < 1 + (ρ * (s / (1 - c))) ^ 2 := by positivity
  have e3 : 1 + (ρ * (s / (1 - c))) ^ 2 = ((1 - c) + ρ ^ 2 * (1 + c)) / (1 - c) := by
    rw [mul_pow, div_pow, e2]; field_simp; ring
  rw [e3]
  field_simp
  ring_nf
/-- concavity between two values of `cos ω`, midpoint form -/
lemma ph_mid {m ρ : ℝ} (hm : 0 ≤ m) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    (ph m ρ a + ph m ρ b) / 2 ≤ ph m ρ ((a + b) / 2) := by
  have hcv : ConcaveOn ℝ (Set.Ico 0 1) (ph m ρ) := by
    have hd : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt (ph m ρ) _ x := fun x hx => ph_deriv m ρ (by linarith [hx.1]) hx.2
    refine AntitoneOn.concaveOn_of_deriv (convex_Ico 0 1) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx y hy hxy
    rw [interior_Ico] at hx hy
    rw [(hd x ⟨hx.1.le, hx.2⟩).deriv, (hd y ⟨hy.1.le, hy.2⟩).deriv, neg_le_neg_iff]
    have k1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have k2 : 1 - y ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hy.1]
    have k3 : √(1 - y ^ 2) ≤ √(1 - x ^ 2) := sqrt_le_sqrt k2
    have k4 : 0 < √(1 - y ^ 2) := sqrt_pos.2 k1
    have k5 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ1
    have k6 : 0 < (1 - y) + ρ ^ 2 * (1 + y) := by
      have : 0 ≤ ρ ^ 2 * (1 + y) := mul_nonneg (sq_nonneg _) (by linarith [hy.1])
      linarith [hy.2]
    have k7 : (1 - y) + ρ ^ 2 * (1 + y) ≤ (1 - x) + ρ ^ 2 * (1 + x) := by nlinarith
    have k8 : ρ / ((1 - x) + ρ ^ 2 * (1 + x)) ≤ ρ / ((1 - y) + ρ ^ 2 * (1 + y)) := div_le_div_of_nonneg_left hρ0 k6 k7
    have k9 : 0 ≤ ρ / ((1 - y) + ρ ^ 2 * (1 + y)) := div_nonneg hρ0 k6.le
    exact div_le_div₀ (by linarith) (by linarith) k4 k3
  have h := hcv.2 (⟨ha, by linarith⟩ : a ∈ Set.Ico (0 : ℝ) 1) (⟨by linarith, hb⟩ : b ∈ Set.Ico (0 : ℝ) 1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * a + 1 / 2 * b = (a + b) / 2 by ring] at h
  linarith

/-- the extra angle -/
noncomputable def kap (ρ c : ℝ) : ℝ := π / 2 - arctan (ρ * √((1 + c) / (1 - c)))

lemma ph_eq (m ρ c : ℝ) : ph m ρ c = m * arccos c + kap ρ c := rfl

lemma kap_anti {ρ a b : ℝ} (hρ0 : 0 ≤ ρ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) : kap ρ b ≤ kap ρ a := by
  unfold kap
  have h1 : (1 + a) / (1 - a) ≤ (1 + b) / (1 - b) := div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  have h2 := arctan_strictMono.monotone (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h1) hρ0)
  linarith

lemma kap_nonneg_part {ρ c : ℝ} (hρ0 : 0 ≤ ρ) : kap ρ c ≤ π / 2 := by
  unfold kap
  have : 0 ≤ arctan (ρ * √((1 + c) / (1 - c))) := by
    rw [← arctan_zero]; exact arctan_strictMono.monotone (mul_nonneg hρ0 (sqrt_nonneg _))
  linarith

lemma kap_pos (ρ c : ℝ) : 0 < kap ρ c := by
  unfold kap; linarith [arctan_lt_pi_div_two (ρ * √((1 + c) / (1 - c)))]

/-- amplitude and phase: `sin ω = 2 sin(ω/2) cos(ω/2)`, and the bracket is `D sin((n+1/2)ω+κ)` with `D ≥ (1+r) sin(ω/2)`. -/
lemma q_phase {β g r c : ℝ} (hr : 0 < r) (hβ : β = r ^ 2) (hc : 1 + β - g = 2 * r * c) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ D : ℝ, (1 + r) * √((1 - c) / 2) ≤ D ∧ ∀ n : ℕ,
      q β g (n + 1) * (2 * √((1 - c) / 2) * √((1 + c) / 2)) = r ^ n * (D * sin (ph (n + 1 / 2) ((1 - r) / (1 + r)) c)) := by
  set ω := arccos c with hω
  have hcos : cos ω = c := cos_arccos (by linarith) hc1.le
  have hω0 : 0 < ω := arccos_pos.2 hc1
  have hω1 : ω ≤ π := arccos_le_pi c
  have h1 := q_trig hβ (by rw [hcos]; exact hc : 1 + β - g = 2 * r * cos ω)
  set S := √((1 - c) / 2) with hS
  set C := √((1 + c) / 2) with hC
  have hs : sin (ω / 2) = S := by rw [sin_half_eq_sqrt hω0.le (by linarith), hcos]
  have hC' : cos (ω / 2) = C := by rw [cos_half (by linarith) hω1, hcos]
  have S0 : 0 < S := sqrt_pos.2 (by linarith)
  have C0 : 0 < C := sqrt_pos.2 (by linarith)
  have h2 : sin ω = 2 * S * C := by
    rw [← hs, ← hC', ← sin_two_mul]; ring_nf
  set ρ := (1 - r) / (1 + r) with hρ
  have r1 : 0 < 1 + r := by linarith
  have hroot : √((1 + c) / (1 - c)) = C / S := by
    rw [hC, hS, ← sqrt_div' _ (by linarith)]; congr 1; field_simp
  set u := ρ * (C / S) with hu
  have hD0 : 0 < √(1 + u ^ 2) := sqrt_pos.2 (by positivity)
  refine ⟨(1 + r) * S * √(1 + u ^ 2), ?_, ?_⟩
  · have : 1 ≤ √(1 + u ^ 2) := by rw [one_le_sqrt]; nlinarith [sq_nonneg u]
    have h3 : 0 ≤ (1 + r) * S := by positivity
    nlinarith
  · intro n
    rw [← h2, h1]
    congr 1
    have e1 : ph (n + 1 / 2) ρ c = ((n + 1 / 2) * ω) + (π / 2 - arctan u) := by rw [ph, hroot]
    rw [e1, sin_add, sin_pi_div_two_sub, cos_pi_div_two_sub, cos_arctan, sin_arctan]
    have e2 : ((n : ℝ) + 1) * ω = (n + 1 / 2) * ω + ω / 2 := by ring
    have e3 : (n : ℝ) * ω = (n + 1 / 2) * ω - ω / 2 := by ring
    rw [e2, e3, sin_add, sin_sub, hs, hC']
    have e4 : u * ((1 + r) * S) = (1 - r) * C := by rw [hu, hρ]; field_simp
    have e5 : ∀ x y : ℝ, (1 + r) * S * √(1 + u ^ 2) * (x * (u / √(1 + u ^ 2)) + y * (1 / √(1 + u ^ 2))) = x * (u * ((1 + r) * S)) + (1 + r) * S * y := by
      intro x y; field_simp; ring
    rw [e5, e4]; ring
/-- a phase shift away from a multiple of `π` moves the sine away from zero -/
lemma sin_shift {a d : ℝ} (h1 : |sin a| < 1 / 2) (h2 : |cos d| ≤ 5 / 8) : 7 / 20 ≤ |sin (a + d)| := by
  have a1 := sin_sq_add_cos_sq a
  have d1 := sin_sq_add_cos_sq d
  have a2 : sin a ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h1.le 2
    rw [sq_abs] at this; linarith
  have d2 : cos d ^ 2 ≤ 25 / 64 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at this; linarith
  have c1 : 433 / 500 ≤ |cos a| := by
    refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
    rw [sq_abs]; linarith
  have c2 : 39 / 50 ≤ |sin d| := by
    refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
    rw [sq_abs]; linarith
  have h3 : |cos a * sin d| ≤ |sin (a + d)| + |sin a * cos d| := by
    have : cos a * sin d = sin (a + d) - sin a * cos d := by rw [sin_add]; ring
    rw [this]; exact abs_sub _ _
  rw [abs_mul, abs_mul] at h3
  have h4 : 433 / 500 * (39 / 50) ≤ |cos a| * |sin d| := mul_le_mul c1 c2 (by norm_num) (abs_nonneg _)
  have h5 : |sin a| * |cos d| ≤ 1 / 2 * (5 / 8) := mul_le_mul h1.le h2 (abs_nonneg _) (by norm_num)
  linarith

end Tuning
