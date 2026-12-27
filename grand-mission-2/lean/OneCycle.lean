import Spiral
import Mathlib.Order.Interval.Finset.Defs

/-! Exact cosine cycles of heavy ball in dimension one. -/

namespace Tuning
open Filter Topology

/-- Among odd multiples of `π/(2K)` the sine is smallest, in absolute value, at `π/(2K)`. -/
lemma sin_odd {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    Real.sin (Real.pi / (2 * K)) ^ 2 ≤ Real.sin (Real.pi * (2 * n + 1) / (2 * K)) ^ 2 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hodd : (2 * n + 1) % (2 * K) ≠ 0 := by
    intro h
    have h1 : (2 * n + 1) % (2 * K) % 2 = (2 * n + 1) % 2 := Nat.mod_mod_of_dvd _ (Dvd.intro K rfl)
    rw [h] at h1; omega
  have h1 := vertex_gap (K := 2 * K) (j := (2 * n + 1) % (2 * K)) (by omega) hodd (Nat.mod_lt _ (by omega))
  rw [← om_mod (by omega), om_pow, Complex.exp_ofReal_mul_I_re] at h1
  have e1 : (2 * Real.pi / ((2 * K : ℕ) : ℝ)) = 2 * (Real.pi / (2 * K)) := by push_cast; ring
  have e2 : (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ)) = 2 * (Real.pi * (2 * n + 1) / (2 * K)) := by push_cast; ring
  rw [e1, e2, Real.cos_two_mul, Real.cos_two_mul] at h1
  have h2 := Real.sin_sq_add_cos_sq (Real.pi / (2 * K))
  have h3 := Real.sin_sq_add_cos_sq (Real.pi * (2 * n + 1) / (2 * K))
  linarith

/-- The phase of the cycle at time `t`. -/
noncomputable def ph (K : ℕ) (φ : ℝ) (t : ℕ) : ℝ := 2 * Real.pi / K * (t + 1 / 4) + φ

/-- The gradient along the cycle. -/
noncomputable def cg (A B : ℝ) (x : ℝ) : ℝ := A * Real.cos x + B * Real.sin x

/-- The cosine is an exact heavy-ball orbit for these gradients. -/
lemma cos_orbit {K : ℕ} {β γ A B : ℝ} (hA : γ * A = (1 + β) * (1 - Real.cos (2 * Real.pi / K)))
    (hB : γ * B = (1 - β) * Real.sin (2 * Real.pi / K)) (φ : ℝ) (t : ℕ) :
    Real.cos (ph K φ (t + 2)) = Real.cos (ph K φ (t + 1)) + β * (Real.cos (ph K φ (t + 1)) - Real.cos (ph K φ t))
      - γ * cg A B (ph K φ (t + 1)) := by
  have e1 : ph K φ (t + 2) = ph K φ (t + 1) + 2 * Real.pi / K := by simp only [ph]; push_cast; ring
  have e2 : ph K φ t = ph K φ (t + 1) - 2 * Real.pi / K := by simp only [ph]; push_cast; ring
  have e3 : γ * cg A B (ph K φ (t + 1)) = (1 + β) * (1 - Real.cos (2 * Real.pi / K)) * Real.cos (ph K φ (t + 1))
      + (1 - β) * Real.sin (2 * Real.pi / K) * Real.sin (ph K φ (t + 1)) := by
    rw [← hA, ← hB, cg]; ring
  rw [e3, e1, e2, Real.cos_add, Real.cos_sub]; ring

lemma ph_period {K : ℕ} (hK : 1 ≤ K) (φ : ℝ) (t : ℕ) :
    Real.cos (ph K φ t) = Real.cos (ph K φ (t % K)) ∧ Real.sin (ph K φ t) = Real.sin (ph K φ (t % K)) := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have e : ph K φ t = ph K φ (t % K) + (t / K : ℕ) * (2 * Real.pi) := by
    have h1 : (t : ℝ) = K * (t / K : ℕ) + (t % K : ℕ) := by exact_mod_cast (Nat.div_add_mod t K).symm
    simp only [ph]
    rw [h1]
    generalize ((t / K : ℕ) : ℝ) = a
    have h2 : (((K * (t / K) + t % K : ℕ) : ℝ)) = K * ((t / K : ℕ) : ℝ) + ((t % K : ℕ) : ℝ) := by push_cast; ring
    field_simp; ring
  rw [e, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  exact ⟨rfl, rfl⟩

/-- Slopes of the gradient between two points of the unperturbed cycle lie strictly between `μ` and `1`. -/
lemma slope_zero {K : ℕ} (hK : 1 ≤ K) {A B μ : ℝ} (hB : 0 ≤ B)
    (hlow : B * Real.cos (Real.pi / (2 * K)) < (A - μ) * Real.sin (Real.pi / (2 * K)))
    (hup : B * Real.cos (Real.pi / (2 * K)) < (1 - A) * Real.sin (Real.pi / (2 * K)))
    {s t : ℕ} (hs : s < K) (ht : t < K) (hst : s ≠ t) :
    0 < (Real.cos (ph K 0 t) - Real.cos (ph K 0 s)) *
        (cg A B (ph K 0 t) - cg A B (ph K 0 s) - μ * (Real.cos (ph K 0 t) - Real.cos (ph K 0 s))) ∧
    0 < (Real.cos (ph K 0 t) - Real.cos (ph K 0 s)) *
        ((Real.cos (ph K 0 t) - Real.cos (ph K 0 s)) - (cg A B (ph K 0 t) - cg A B (ph K 0 s))) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hpi := Real.pi_pos
  obtain ⟨d, hd⟩ : ∃ d, d = Real.sin ((ph K 0 t - ph K 0 s) / 2) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sin ((ph K 0 t + ph K 0 s) / 2) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cos ((ph K 0 t + ph K 0 s) / 2) := ⟨_, rfl⟩
  have h1 : Real.cos (ph K 0 t) - Real.cos (ph K 0 s) = -2 * S * d := by rw [Real.cos_sub_cos, hS, hd]
  have h2 : Real.sin (ph K 0 t) - Real.sin (ph K 0 s) = 2 * d * C := by rw [Real.sin_sub_sin, hC, hd]
  have h3 : cg A B (ph K 0 t) - cg A B (ph K 0 s) = A * (-2 * S * d) + B * (2 * d * C) := by
    rw [← h1, ← h2, cg, cg]; ring
  have hd0 : d ≠ 0 := by
    have e : (ph K 0 t - ph K 0 s) / 2 = Real.pi * ((t : ℝ) - s) / K := by simp only [ph]; ring
    rw [hd, e]
    rcases Nat.lt_or_gt_of_ne hst with h | h
    · have a1 : (s : ℝ) < t := by exact_mod_cast h
      have a2 : (t : ℝ) < K := by exact_mod_cast ht
      have a3 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      apply ne_of_gt
      apply Real.sin_pos_of_pos_of_lt_pi
      · exact div_pos (mul_pos hpi (by linarith)) hK0
      · rw [div_lt_iff₀ hK0]; exact mul_lt_mul_of_pos_left (by linarith) hpi
    · have a1 : (t : ℝ) < s := by exact_mod_cast h
      have a2 : (s : ℝ) < K := by exact_mod_cast hs
      have a3 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have e2 : Real.pi * ((t : ℝ) - s) / K = -(Real.pi * ((s : ℝ) - t) / K) := by ring
      rw [e2, Real.sin_neg]
      apply ne_of_lt
      rw [neg_lt_zero]
      apply Real.sin_pos_of_pos_of_lt_pi
      · exact div_pos (mul_pos hpi (by linarith)) hK0
      · rw [div_lt_iff₀ hK0]; exact mul_lt_mul_of_pos_left (by linarith) hpi
  -- the half sum is an odd multiple of `π/(2K)`
  have hodd := sin_odd hK (s + t)
  have e4 : Real.pi * (2 * ((s + t : ℕ) : ℝ) + 1) / (2 * K) = (ph K 0 t + ph K 0 s) / 2 := by simp only [ph]; push_cast; ring
  rw [e4, ← hS] at hodd
  obtain ⟨s', hs'⟩ : ∃ s', s' = Real.sin (Real.pi / (2 * K)) := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = Real.cos (Real.pi / (2 * K)) := ⟨_, rfl⟩
  rw [← hs'] at hodd hlow hup
  rw [← hc'] at hlow hup
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hang0 : 0 < Real.pi / (2 * K) := by positivity
  have hang1 : Real.pi / (2 * K) ≤ Real.pi / 2 := div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
  have hs0 : 0 < s' := by rw [hs']; exact Real.sin_pos_of_pos_of_lt_pi hang0 (by linarith)
  have hc0 : 0 ≤ c' := by rw [hc']; exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hang1
  have p1 : s' ^ 2 + c' ^ 2 = 1 := by rw [hs', hc']; exact Real.sin_sq_add_cos_sq _
  have p2 : S ^ 2 + C ^ 2 = 1 := by rw [hS, hC]; exact Real.sin_sq_add_cos_sq _
  have hSs : s' ≤ |S| := by
    apply le_of_sq_le_sq _ (abs_nonneg S); rw [sq_abs]; exact hodd
  have hCc : |C| ≤ c' := by
    apply le_of_sq_le_sq _ hc0; rw [sq_abs]; linarith
  have hS0 : 0 < |S| := lt_of_lt_of_le hs0 hSs
  have hd2 : 0 < d ^ 2 := by positivity
  have hSC : |S * C| = |S| * |C| := abs_mul S C
  have hSS : S ^ 2 = |S| * |S| := by rw [← sq_abs]; ring
  -- the basic estimate, for a coefficient `a`
  have key : ∀ a : ℝ, B * c' < a * s' → 0 < a * S ^ 2 - B * |S * C| := by
    intro a ha
    have ha0 : 0 < a := by
      refine lt_of_not_le fun hh => ?_
      have q1 := mul_nonneg hB hc0
      have q2 := mul_nonpos_of_nonpos_of_nonneg hh hs0.le
      linarith
    have k1 : a * s' ≤ a * |S| := mul_le_mul_of_nonneg_left hSs ha0.le
    have k2 : B * |C| ≤ B * c' := mul_le_mul_of_nonneg_left hCc hB
    have k3 : 0 < |S| * (a * |S| - B * |C|) := mul_pos hS0 (by linarith)
    rw [hSC, hSS]; linarith
  have a1 := key _ hlow
  have a2 := key _ hup
  have b1 := neg_abs_le (S * C)
  have b2 := le_abs_self (S * C)
  have b3 := mul_le_mul_of_nonneg_left b1 hB
  have b4 := mul_le_mul_of_nonneg_left b2 hB
  constructor
  · rw [h3, h1]
    have : -2 * S * d * (A * (-2 * S * d) + B * (2 * d * C) - μ * (-2 * S * d))
        = 4 * d ^ 2 * ((A - μ) * S ^ 2 - B * (S * C)) := by ring
    rw [this]
    exact mul_pos (by linarith) (by linarith)
  · rw [h3, h1]
    have : -2 * S * d * (-2 * S * d - (A * (-2 * S * d) + B * (2 * d * C)))
        = 4 * d ^ 2 * ((1 - A) * S ^ 2 + B * (S * C)) := by ring
    rw [this]
    exact mul_pos (by linarith) (by linarith)

lemma cont_ph (K t : ℕ) : Continuous fun φ => ph K φ t := by unfold ph; fun_prop

/-- A small change of phase keeps the slopes and makes every gradient nonzero. -/
lemma exists_phase {K : ℕ} (hK : 1 ≤ K) {A B μ : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hlow : B * Real.cos (Real.pi / (2 * K)) < (A - μ) * Real.sin (Real.pi / (2 * K)))
    (hup : B * Real.cos (Real.pi / (2 * K)) < (1 - A) * Real.sin (Real.pi / (2 * K))) :
    ∃ φ : ℝ, (∀ t < K, cg A B (ph K φ t) ≠ 0) ∧ ∀ s < K, ∀ t < K, s ≠ t →
      0 < (Real.cos (ph K φ t) - Real.cos (ph K φ s)) *
          (cg A B (ph K φ t) - cg A B (ph K φ s) - μ * (Real.cos (ph K φ t) - Real.cos (ph K φ s))) ∧
      0 < (Real.cos (ph K φ t) - Real.cos (ph K φ s)) *
          ((Real.cos (ph K φ t) - Real.cos (ph K φ s)) - (cg A B (ph K φ t) - cg A B (ph K φ s))) := by
  have cc : ∀ t, Continuous fun φ => Real.cos (ph K φ t) := fun t => Real.continuous_cos.comp (cont_ph K t)
  have cs : ∀ t, Continuous fun φ => Real.sin (ph K φ t) := fun t => Real.continuous_sin.comp (cont_ph K t)
  have cG : ∀ t, Continuous fun φ => cg A B (ph K φ t) := fun t =>
    ((continuous_const.mul (cc t)).add (continuous_const.mul (cs t)))
  -- nonzero gradients
  have e1 : ∀ t, ∀ᶠ φ in 𝓝[≠] (0 : ℝ), cg A B (ph K φ t) ≠ 0 := by
    intro t
    by_cases h : cg A B (ph K 0 t) = 0
    · have hs : ∀ᶠ φ in 𝓝[≠] (0 : ℝ), Real.sin φ ≠ 0 := by
        have h1 : ∀ᶠ φ : ℝ in 𝓝 0, φ ∈ Set.Ioo (-Real.pi) Real.pi :=
          Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with φ h2 h3
        rcases lt_or_gt_of_ne h3 with h4 | h4
        · exact (Real.sin_neg_of_neg_of_neg_pi_lt h4 h2.1).ne
        · exact (Real.sin_pos_of_pos_of_lt_pi h4 h2.2).ne'
      filter_upwards [hs] with φ hφ
      obtain ⟨x, hx⟩ : ∃ x, x = ph K 0 t := ⟨_, rfl⟩
      have e : ph K φ t = x + φ := by rw [hx]; simp only [ph]; ring
      rw [← hx] at h
      have e2 : cg A B (x + φ) = (B * Real.cos x - A * Real.sin x) * Real.sin φ := by
        have : cg A B (x + φ) = cg A B x * Real.cos φ + (B * Real.cos x - A * Real.sin x) * Real.sin φ := by
          simp only [cg, Real.cos_add, Real.sin_add]; ring
        rw [this, h]; ring
      rw [e, e2]
      refine mul_ne_zero (fun h5 => ?_) hφ
      have h6 := Real.sin_sq_add_cos_sq x
      simp only [cg] at h
      have h7 : (A ^ 2 + B ^ 2) * (Real.sin x ^ 2 + Real.cos x ^ 2) = 0 := by
        have : (A ^ 2 + B ^ 2) * (Real.sin x ^ 2 + Real.cos x ^ 2)
            = (A * Real.cos x + B * Real.sin x) ^ 2 + (B * Real.cos x - A * Real.sin x) ^ 2 := by ring
        rw [this, h, h5]; ring
      rw [h6] at h7
      have : 0 < A ^ 2 := by positivity
      linarith [sq_nonneg B]
    · exact nhdsWithin_le_nhds ((cG t).continuousAt.eventually_ne h)
  have e2 : ∀ s < K, ∀ t < K, s ≠ t → ∀ᶠ φ in 𝓝[≠] (0 : ℝ),
      0 < (Real.cos (ph K φ t) - Real.cos (ph K φ s)) *
          (cg A B (ph K φ t) - cg A B (ph K φ s) - μ * (Real.cos (ph K φ t) - Real.cos (ph K φ s))) ∧
      0 < (Real.cos (ph K φ t) - Real.cos (ph K φ s)) *
          ((Real.cos (ph K φ t) - Real.cos (ph K φ s)) - (cg A B (ph K φ t) - cg A B (ph K φ s))) := by
    intro s hs t ht hst
    obtain ⟨h1, h2⟩ := slope_zero hK hB hlow hup hs ht hst
    have d := (cc t).sub (cc s)
    have dg := (cG t).sub (cG s)
    exact nhdsWithin_le_nhds (((d.mul (dg.sub (continuous_const.mul d))).continuousAt.eventually (lt_mem_nhds h1)).and
      ((d.mul (d.sub dg)).continuousAt.eventually (lt_mem_nhds h2)))
  have e3 : ∀ᶠ φ in 𝓝[≠] (0 : ℝ), ∀ t ∈ Finset.range K, cg A B (ph K φ t) ≠ 0 :=
    (Filter.eventually_all_finset _).2 fun t _ => e1 t
  have e4 : ∀ᶠ φ in 𝓝[≠] (0 : ℝ), ∀ s ∈ Finset.range K, ∀ t ∈ Finset.range K, s ≠ t →
      0 < (Real.cos (ph K φ t) - Real.cos (ph K φ s)) *
          (cg A B (ph K φ t) - cg A B (ph K φ s) - μ * (Real.cos (ph K φ t) - Real.cos (ph K φ s))) ∧
      0 < (Real.cos (ph K φ t) - Real.cos (ph K φ s)) *
          ((Real.cos (ph K φ t) - Real.cos (ph K φ s)) - (cg A B (ph K φ t) - cg A B (ph K φ s))) := by
    refine (Filter.eventually_all_finset _).2 fun s hs => (Filter.eventually_all_finset _).2 fun t ht => ?_
    by_cases hst : s = t
    · exact Filter.Eventually.of_forall fun φ h => absurd hst h
    · filter_upwards [e2 s (Finset.mem_range.1 hs) t (Finset.mem_range.1 ht) hst] with φ h _ using h
  obtain ⟨φ, h1, h2⟩ := (e3.and e4).exists
  exact ⟨φ, fun t ht => h1 t (Finset.mem_range.2 ht), fun s hs t ht hst => h2 s (Finset.mem_range.2 hs) t (Finset.mem_range.2 ht) hst⟩

end Tuning
