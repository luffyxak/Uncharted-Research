import Tower.Poly
import Tower.Lock
import Tower.Gate

/-! One block of the tower: a regular `K`-gon in the plane and two tilted facets that launch the orbit. One start at rest;
every setting with `7/5 ≤ γ(1-μ)R ≤ 63/20`, `R = 1/(4 sin²(π/K))`, and friction between `399 μ` and `γ/100` runs round the polygon for ever. -/

namespace Tuning
open InnerProductSpace Complex

section
variable (μ : ℝ) (K : ℕ)

/-- circumradius constant -/
noncomputable def RR : ℝ := 1 / (4 * Real.sin (Real.pi / K) ^ 2)
/-- starting height -/
noncomputable def HH : ℝ := 200 * RR K ^ 2 / μ
/-- threshold levels -/
noncomputable def Ab : ℝ := 10 * RR K * (HH μ K - 812 * RR K / (1 - μ)) + 12.1 * RR K
noncomputable def Aa : ℝ := Ab μ K + 10 * RR K * (HH μ K - 280 * RR K / (1 - μ)) + 28 * RR K ^ 2

/-- slopes of the facets: `K` vertices, then the first push, then the second push -/
noncomputable def PP (j : ℕ) : W3 :=
  if j < K then pt (om K ^ j) 0 else if j = K then pt ((-RR K : ℝ) * om K) (20 * RR K) else pt ((RR K : ℝ) * (2 - om K) * om K) (10 * RR K)
/-- offsets of the facets -/
noncomputable def AA (j : ℕ) : ℝ := if j < K then 0 else if j = K then Aa μ K else Ab μ K

/-- which facet is active at step `t` -/
def idx (t : ℕ) : ℕ := if t = 0 then K else if t = 1 then K + 1 else t % K
end

variable {μ : ℝ} {K : ℕ}

lemma RR_facts (hK : 4 ≤ K) : 0 < Real.sin (Real.pi / K) ∧ Real.sin (Real.pi / K) ^ 2 ≤ 1 / 2 ∧ 1 / 2 ≤ RR K ∧ 4 * Real.sin (Real.pi / K) ^ 2 * RR K = 1 := by
  have hK2 : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hp := Real.pi_pos
  have h1 : 0 < Real.sin (Real.pi / K) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self hp (by linarith))
  have h2 : Real.sin (Real.pi / K) ≤ Real.sin (Real.pi / 4) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have : 0 < Real.pi / K := by positivity
      linarith
    · linarith
    · exact div_le_div_of_nonneg_left hp.le (by norm_num) hK2
  have h3 : Real.sin (Real.pi / K) ^ 2 ≤ 1 / 2 := by
    refine (pow_le_pow_left₀ h1.le h2 2).trans (le_of_eq ?_)
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨h1, h3, ?_, ?_⟩
  · rw [RR, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [RR]; field_simp

set_option maxHeartbeats 4000000 in
/-- **Block of the tower.** -/
theorem tower_piece (h0 : 0 < μ) (hμ : μ ≤ 1 / 100000) (hK : 4 ≤ K) :
    ∃ (f : W3 → ℝ) (g : W3 → W3) (x₀ : W3), IsClass μ 1 f g ∧ f 0 = 0 ∧ g 0 = 0 ∧ (∀ x, 0 ≤ f x) ∧ x₀ ≠ 0 ∧ f x₀ ≤ 21000 * RR K ^ 4 / μ ∧
      ∀ β γ : ℝ, 0 ≤ β → 399 * μ ≤ 1 - β → 100 * (1 - β) ≤ γ → 7 / 5 ≤ γ * (1 - μ) * RR K → γ * (1 - μ) * RR K ≤ 63 / 20 →
        ∀ t, 2 ≤ t → 1 / 2 ≤ f (hb g β γ x₀ x₀ (t + 1)) := by
  obtain ⟨hs0, hs2, R1, hR⟩ := RR_facts hK
  have hKp : 0 < K := by omega
  have hωh := om_half K
  have hωn := norm_om K
  have hcs := Real.sin_sq_add_cos_sq (Real.pi / K)
  have hωre : (om K).re = 1 - 2 * Real.sin (Real.pi / K) ^ 2 := by rw [hωh]
  have hωsq : (om K).re ^ 2 + (om K).im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq (om K)
    rw [hωn, Complex.normSq_apply] at this; linarith
  set h := Real.sin (Real.pi / K) with hh
  set k := Real.cos (Real.pi / K) with hk
  obtain ⟨R, hRR⟩ : ∃ R, R = RR K := ⟨_, rfl⟩
  have m1 : 0 < 1 - μ := by linarith
  obtain ⟨ν, hν⟩ : ∃ ν, ν = 1 / (1 - μ) := ⟨_, rfl⟩
  have ν1 : ν * (1 - μ) = 1 := by rw [hν]; field_simp
  have νa : 1 ≤ ν := by rw [hν, le_div_iff₀ m1]; linarith
  have νb : ν ≤ 1.0001 := by rw [hν, div_le_iff₀ m1]; linarith
  obtain ⟨H, hH⟩ : ∃ H, H = HH μ K := ⟨_, rfl⟩
  have hHμ : μ * H = 200 * R ^ 2 := by rw [hH, HH, ← hRR]; field_simp
  have hH1 : 100000 * (200 * R ^ 2) ≤ H := by
    have : 0 < H := by rw [hH, HH, ← hRR]; have : 0 < R := by rw [hRR]; linarith
                       positivity
    have := mul_le_mul_of_nonneg_right hμ this.le
    linarith
  rw [← hRR] at R1 hR
  have R0 : 0 < R := by linarith
  have RR2 : R / 2 ≤ R ^ 2 := by
    have := mul_le_mul_of_nonneg_left R1 R0.le
    linarith
  have Rν1 : R ≤ R * ν := le_mul_of_one_le_right R0.le νa
  have Rν2 : R * ν ≤ R * 1.0001 := mul_le_mul_of_nonneg_left νb R0.le
  have Rν3 : R ^ 2 ≤ R ^ 2 * ν := le_mul_of_one_le_right (sq_nonneg R) νa
  have re2 : R ^ 2 * (om K).re = R ^ 2 - R / 2 := by
    rw [hωre]; linear_combination (-R / 2) * hR
  have hAb : Ab μ K = 10 * R * (H - 812 * R * ν) + 12.1 * R := by rw [Ab, ← hRR, ← hH, hν]; ring
  have hAa : Aa μ K = Ab μ K + 10 * R * (H - 280 * R * ν) + 28 * R ^ 2 := by rw [Aa, ← hRR, ← hH, hν]; ring
  have Ab0 : 0 ≤ Ab μ K := by
    rw [hAb]
    have : 0 ≤ H - 812 * R * ν := by linarith
    positivity
  have Aa0 : 0 ≤ Aa μ K := by
    rw [hAa]
    have : 0 ≤ H - 280 * R * ν := by linarith
    positivity
  have hA : ∀ s < K + 2, 0 ≤ AA μ K s := by
    intro s _; unfold AA; split_ifs <;> first | exact le_rfl | exact Aa0 | exact Ab0
  obtain ⟨f, g, hcl, f0, g0, fpos, hfg⟩ := exists_block (E := W3) h0.le (by linarith) (PP K) (AA μ K) (K + 2) hA
  -- values of the facets
  have Pv : ∀ j < K, PP K j = pt (om K ^ j) 0 ∧ AA μ K j = 0 := fun j hj => by simp [PP, AA, hj]
  have Pa : PP K K = pt ((-R : ℝ) * om K) (20 * R) ∧ AA μ K K = Aa μ K := by simp [PP, AA, ← hRR]
  have Pb : PP K (K + 1) = pt ((R : ℝ) * (2 - om K) * om K) (10 * R) ∧ AA μ K (K + 1) = Ab μ K := by simp [PP, AA, ← hRR]
  -- one lemma for all facet comparisons
  have cmp : ∀ (s : ℕ) (x : W3), s < K + 2 → (∀ j < K, ⟪x - PP K s, PP K j⟫_ℝ ≤ ⟪x - PP K s, PP K s⟫_ℝ - AA μ K s) →
      ⟪x - PP K s, PP K K⟫_ℝ - Aa μ K ≤ ⟪x - PP K s, PP K s⟫_ℝ - AA μ K s →
      ⟪x - PP K s, PP K (K + 1)⟫_ℝ - Ab μ K ≤ ⟪x - PP K s, PP K s⟫_ℝ - AA μ K s →
      ∀ j < K + 2, ⟪x - PP K s, PP K j⟫_ℝ - AA μ K j ≤ ⟪x - PP K s, PP K s⟫_ℝ - AA μ K s := by
    intro s x hs h1 h2 h3 j hj
    rcases lt_or_ge j K with h4 | h4
    · rw [(Pv j h4).2, sub_zero]; exact h1 j h4
    · rcases (by omega : j = K ∨ j = K + 1) with rfl | rfl
      · rw [Pa.2]; exact h2
      · rw [Pb.2]; exact h3
  -- planar inner products with the pushes
  have re_eq : 2 * R * (1 - (om K).re) = 1 := by rw [hωre]; linarith
  have ip1 : ∀ p r : ℂ, ⟪p * om K, r * om K⟫_ℝ = p.re * r.re + p.im * r.im := fun p r => by rw [inner_rot hωn, inner_eq]
  have vb : ∀ (p : ℂ) (j : ℕ), ⟪p, om K ^ j⟫_ℝ ≤ ‖p‖ := by
    intro p j
    have := real_inner_le_norm p (om K ^ j)
    rwa [norm_om_pow, mul_one] at this
  set x₀ : W3 := pt 0 H with hx₀
  -- the first facet
  have hx0a : ∀ j < K + 2, ⟪x₀ - PP K K, PP K j⟫_ℝ - AA μ K j ≤ ⟪x₀ - PP K K, PP K K⟫_ℝ - AA μ K K := by
    have ev : ⟪x₀ - PP K K, PP K K⟫_ℝ - AA μ K K = -R ^ 2 + (H - 20 * R) * (20 * R) - Aa μ K := by
      rw [Pa.2, Pa.1, hx₀, inner_W3]
      simp only [WithLp.sub_fst, WithLp.sub_snd, pt_fst, pt_snd]
      rw [show (0 : ℂ) - ((-R : ℝ) : ℂ) * om K = (R : ℂ) * om K by push_cast; ring, ip1]
      simp; ring
    have big : R ≤ -R ^ 2 + (H - 20 * R) * (20 * R) - Aa μ K := by
      rw [hAa, hAb]; linarith
    apply cmp K x₀ (by omega)
    · intro j hj
      rw [ev]; refine le_trans ?_ big
      rw [(Pv j hj).1, Pa.1, hx₀, inner_W3]
      simp only [WithLp.sub_fst, WithLp.sub_snd, pt_fst, pt_snd, mul_zero, add_zero]
      refine (vb _ j).trans ?_
      rw [show (0 : ℂ) - ((-R : ℝ) : ℂ) * om K = (R : ℂ) * om K by push_cast; ring, norm_mul, hωn, Complex.norm_real, Real.norm_of_nonneg R0.le, mul_one]
    · rw [← Pa.2]
    · rw [ev, Pb.1, Pa.1, hx₀, inner_W3]
      simp only [WithLp.sub_fst, WithLp.sub_snd, pt_fst, pt_snd]
      rw [show (0 : ℂ) - ((-R : ℝ) : ℂ) * om K = (R : ℂ) * om K by push_cast; ring, ip1]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofNat]
      rw [hAa]
      linarith
  have hx0b : 0 ≤ ⟪x₀ - PP K K, PP K K⟫_ℝ - AA μ K K := by
    have := hx0a 0 (by omega)
    have h2 := hx0a K (by omega)
    have ev : ⟪x₀ - PP K K, PP K K⟫_ℝ - AA μ K K = -R ^ 2 + (H - 20 * R) * (20 * R) - Aa μ K := by
      rw [Pa.2, Pa.1, hx₀, inner_W3]
      simp only [WithLp.sub_fst, WithLp.sub_snd, pt_fst, pt_snd]
      rw [show (0 : ℂ) - ((-R : ℝ) : ℂ) * om K = (R : ℂ) * om K by push_cast; ring, ip1]
      simp; ring
    rw [ev, hAa, hAb]; linarith
  have H0 : 0 < H := by linarith
  have hxne : x₀ ≠ 0 := by
    intro hh
    have := congrArg (fun x : W3 => x.snd) hh
    simp only [hx₀, pt_snd, WithLp.zero_snd] at this
    linarith
  refine ⟨f, g, x₀, hcl, f0, g0, fpos, hxne, ?_, ?_⟩
  · -- the starting value
    rw [(hfg K (by omega) x₀ hx0a hx0b).2, Pa.2, Pa.1, hx₀, inner_W3, normsq_W3, normsq_W3]
    simp only [pt_fst, pt_snd, inner_zero_left, norm_zero, norm_mul, hωn, Complex.norm_real, norm_neg, Real.norm_of_nonneg R0.le, mul_one]
    rw [hAa, hAb, ← hRR, le_div_iff₀ h0]
    have e1 : μ / 2 * (0 ^ 2 + H ^ 2) * μ = 20000 * R ^ 4 := by linear_combination (μ * H / 2 + 100 * R ^ 2) * hHμ
    have e2 : (1 - μ) * (0 + H * (20 * R) - (R ^ 2 + (20 * R) ^ 2) / 2 - (10 * R * (H - 812 * R * ν) + 12.1 * R + 10 * R * (H - 280 * R * ν) + 28 * R ^ 2)) =
        10920 * R ^ 2 * (ν * (1 - μ)) - (1 - μ) * (12.1 * R + 228.5 * R ^ 2) := by ring
    rw [add_mul, e1, e2, ν1]
    have e3 : 0 ≤ (1 - μ) * (12.1 * R + 228.5 * R ^ 2) := by positivity
    have e4 : R ^ 2 ≤ 4 * R ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) R1 2
      have := mul_le_mul_of_nonneg_left this (sq_nonneg R)
      linarith
    have e5 : R ^ 2 * μ ≤ 4 * R ^ 4 * (1 / 100000) := mul_le_mul e4 hμ h0.le (by positivity)
    have e6 : 0 ≤ R ^ 4 := by positivity
    have e7 := mul_nonneg e3 h0.le
    linarith
  intro β γ β0 hβ hγ hS1 hS2
  obtain ⟨S, hS⟩ : ∃ S, S = γ * (1 - μ) * RR K := ⟨_, rfl⟩
  rw [← hS] at hS1 hS2
  rw [← hRR] at hS
  obtain ⟨a, ha⟩ : ∃ a, a = 1 - β := ⟨_, rfl⟩
  have hβa : β = 1 - a := by linarith
  have a0 : 0 < a := by linarith
  have γ0 : 0 < γ := by linarith
  have hγS : γ * (1 - μ) = 4 * h ^ 2 * S := by rw [hS]; linear_combination (-γ * (1 - μ)) * hR
  have hγν : γ = 4 * h ^ 2 * S * ν := by rw [← hγS]; linear_combination (-γ) * ν1
  have hSh : 0 < S * h ^ 2 := by positivity
  have hau : a ≤ S * h ^ 2 / 24 := by
    have : 100 * a ≤ 4 * h ^ 2 * S * ν := by rw [← hγν]; linarith
    have := mul_le_mul_of_nonneg_left νb hSh.le
    linarith
  have hgu : γ * μ ≤ a * (S * h ^ 2) / 99 := by
    have h1 : γ * μ ≤ γ * (a / 399) := mul_le_mul_of_nonneg_left (by linarith) γ0.le
    have h2 : γ * (a / 399) = a * (S * h ^ 2) * (4 * ν / 399) := by rw [hγν]; ring
    rw [h2] at h1
    have h3 : 4 * ν / 399 ≤ 1 / 99 := by linarith
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ a * (S * h ^ 2))
    linarith
  have gm0 : 0 < γ * μ := by positivity
  have Sh2 : S * h ^ 2 ≤ 63 / 20 * (1 / 2) := mul_le_mul hS2 hs2 (sq_nonneg h) (by norm_num)
  have Sh3 : S * h ^ 2 ≤ S * (1 / 2) := mul_le_mul_of_nonneg_left hs2 (by linarith)
  have a1 : a ≤ 1 / 15 := by linarith
  have SS : S ^ 2 ≤ 4.55 * S - 4.41 := by
    have := mul_nonneg (sub_nonneg.2 hS1) (sub_nonneg.2 hS2)
    linarith
  have gsm : γ * μ ≤ 1 / 10000 := by
    have k1 : γ ≤ 7 := by
      have := mul_le_mul_of_nonneg_left νb hSh.le
      rw [hγν]; linarith
    have := mul_le_mul k1 hμ h0.le (by norm_num)
    linarith
  have gma : γ * μ ≤ a / 50 := by
    have := mul_le_mul_of_nonneg_left Sh2 a0.le
    linarith
  have a2 : a ^ 2 ≤ a / 15 := by
    have := mul_le_mul_of_nonneg_left a1 a0.le
    linarith
  have hgH : γ * μ * H = 200 * R * (S * ν) := by
    have : γ * R = S * ν := by rw [hS]; linear_combination (-γ * R) * ν1
    linear_combination γ * hHμ + 200 * R * this
  -- the path
  set G : ℕ → W3 → W3 := fun t x => μ • x + (1 - μ) • PP K (idx K t) with hG
  set X := fr G β γ x₀ with hX
  have X0 : X 0 = x₀ := rfl
  have X1 : X 1 = x₀ - γ • (μ • x₀ + (1 - μ) • PP K K) := by simp [hX, fr, hG, idx]
  have X2 : ∀ t, X (t + 2) = X (t + 1) + β • (X (t + 1) - X t) - γ • (μ • X (t + 1) + (1 - μ) • PP K (idx K (t + 1))) := fun t => rfl
  -- plane part
  have U1 : (X 1).fst = (S : ℂ) * om K := by
    rw [X1, Pa.1, hx₀]
    simp only [WithLp.sub_fst, WithLp.smul_fst, WithLp.add_fst, pt_fst, smul_zero, zero_add, zero_sub, Complex.real_smul]
    rw [hS]; push_cast; ring
  have Y1 : (X 1).snd = H - γ * μ * H - 20 * S := by
    rw [X1, Pa.1, hx₀]
    simp only [WithLp.sub_snd, WithLp.smul_snd, WithLp.add_snd, pt_snd, smul_eq_mul]
    rw [hS]; ring
  have i1 : idx K 1 = K + 1 := by simp [idx]
  have it : ∀ t, 2 ≤ t → idx K t = t % K := fun t ht => by simp [idx, show t ≠ 0 by omega, show t ≠ 1 by omega]
  have U2 : (X 2).fst = (S : ℂ) * (om K ^ 2 - ((a + γ * μ : ℝ) : ℂ) * om K) := by
    rw [X2 0, zero_add, i1, Pb.1]
    simp only [WithLp.sub_fst, WithLp.smul_fst, WithLp.add_fst, pt_fst, Complex.real_smul]
    rw [U1, X0, hx₀, pt_fst, hβa]
    have : (S : ℂ) = γ * (1 - μ) * R := by rw [hS]; push_cast; ring
    rw [this]; push_cast; ring
  have Y2 : (X 2).snd = (X 1).snd + β * ((X 1).snd - H) - γ * μ * (X 1).snd - 10 * S := by
    rw [X2 0, zero_add, i1, Pb.1]
    simp only [WithLp.sub_snd, WithLp.smul_snd, WithLp.add_snd, pt_snd, smul_eq_mul]
    rw [X0, hx₀, pt_snd, hS]; ring
  have Urec : ∀ n, (X (n + 1 + 2)).fst = (X (n + 1 + 1)).fst + ((1 - a : ℝ) : ℂ) * ((X (n + 1 + 1)).fst - (X (n + 1)).fst) - ((γ * μ : ℝ) : ℂ) * (X (n + 1 + 1)).fst
      - ((4 * h ^ 2 * S : ℝ) : ℂ) * om K ^ (n + 2) := by
    intro n
    rw [X2 (n + 1), it (n + 1 + 1) (by omega), (Pv _ (Nat.mod_lt _ hKp)).1]
    simp only [WithLp.sub_fst, WithLp.smul_fst, WithLp.add_fst, pt_fst, Complex.real_smul]
    rw [← om_mod (by omega), ← hγS, hβa]; push_cast; ring
  have Yrec : ∀ n, (X (n + 1 + 2)).snd = (X (n + 1 + 1)).snd + β * ((X (n + 1 + 1)).snd - (X (n + 1)).snd) - γ * μ * (X (n + 1 + 1)).snd := by
    intro n
    rw [X2 (n + 1), it (n + 1 + 1) (by omega), (Pv _ (Nat.mod_lt _ hKp)).1]
    simp only [WithLp.sub_snd, WithLp.smul_snd, WithLp.add_snd, pt_snd, smul_eq_mul]
    ring
  -- lock and gate
  have L := lock (h := h) (k := k) (S := S) (a := a) (g := γ * μ) hs0 hcs hs2 hS1 hS2 a0 hau gm0 hgu hωh (u := fun n => (X (n + 1)).fst) U1 U2 Urec
  have Gt := gate (β := β) (g := γ * μ) (S := S) (e := 10 * S / (γ * μ * H)) (w := fun n => (X (n + 1)).snd / H) gm0 gsm hS1 hS2 β0
    (by rw [hβa]; linarith) (by linarith) (by positivity)
    (by rw [div_le_iff₀ (by positivity), hgH]; have := mul_le_mul_of_nonneg_left (R1.trans Rν1) (by linarith : 0 ≤ S); linarith)
    (by simp only [zero_add]; rw [Y1]; field_simp; ring)
    (by simp only [zero_add]; rw [show 1 + 1 = 2 from rfl, Y2]; field_simp; ring)
    (by intro n; simp only; rw [Yrec]; field_simp)
  have Yb : ∀ t, 2 ≤ t → (X t).snd ≤ H - 812 * R * ν := by
    intro t ht
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 + 1 := ⟨t - 2, by omega⟩
    have h1 := Gt (n + 1) (by omega)
    simp only at h1
    have h2 : S * (H - (X (n + 1 + 1)).snd) ≥ S * (812 * R * ν) := by
      have e : S * (H - (X (n + 1 + 1)).snd) = S * (1 - (X (n + 1 + 1)).snd / H) * H := by field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_right h1 H0.le
      have e2 : 4.06 * (γ * μ) * H = S * (812 * R * ν) := by linear_combination 4.06 * hgH
      linarith
    have := le_of_mul_le_mul_left h2 (by linarith : 0 < S)
    linarith
  -- active facet at every step
  have act : ∀ t, idx K t < K + 2 ∧ (∀ j < K + 2, ⟪X t - PP K (idx K t), PP K j⟫_ℝ - AA μ K j ≤ ⟪X t - PP K (idx K t), PP K (idx K t)⟫_ℝ - AA μ K (idx K t)) ∧
      0 ≤ ⟪X t - PP K (idx K t), PP K (idx K t)⟫_ℝ - AA μ K (idx K t) ∧ (2 ≤ t → 3 / 5 ≤ ⟪X t - PP K (idx K t), PP K (idx K t)⟫_ℝ - AA μ K (idx K t) + 1 / 2) := by
    intro t
    rcases Nat.lt_or_ge t 2 with ht | ht
    · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · have : idx K 0 = K := by simp [idx]
        rw [this, X0]
        exact ⟨by omega, hx0a, hx0b, by omega⟩
      · rw [i1]
        have eX : (X 1 - PP K (K + 1)).fst = ((S : ℂ) - (R : ℂ) * (2 - om K)) * om K := by rw [WithLp.sub_fst, U1, Pb.1, pt_fst]; ring
        have eY : (X 1 - PP K (K + 1)).snd = H - γ * μ * H - 20 * S - 10 * R := by rw [WithLp.sub_snd, Y1, Pb.1, pt_snd]
        have ev : ⟪X 1 - PP K (K + 1), PP K (K + 1)⟫_ℝ - AA μ K (K + 1) = S * R + S / 2 - R ^ 2 - 2 * R + (H - γ * μ * H - 20 * S - 10 * R) * (10 * R) - Ab μ K := by
          rw [Pb.2, inner_W3, eX, eY, Pb.1, pt_fst, pt_snd, ip1]
          simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.re_ofNat, Complex.im_ofNat]
          have q2 : R ^ 2 * ((om K).re ^ 2 + (om K).im ^ 2) = R ^ 2 := by rw [hωsq, mul_one]
          linear_combination (S / 2 - 2 * R) * re_eq - q2
        have ea : ⟪X 1 - PP K (K + 1), PP K K⟫_ℝ = -R * S + R ^ 2 + R / 2 + (H - γ * μ * H - 20 * S - 10 * R) * (20 * R) := by
          rw [inner_W3, eX, eY, Pa.1, pt_fst, pt_snd, ip1]
          simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.re_ofNat, Complex.im_ofNat]
          linear_combination (R / 2) * re_eq
        have key1 : 280 * R * ν ≤ 200 * R * (S * ν) := by
          have := mul_nonneg (by linarith : 0 ≤ R * ν) (sub_nonneg.2 hS1)
          linarith
        have key2 : 200 * R * (S * ν) ≤ 630 * R * ν := by
          have := mul_nonneg (by linarith : 0 ≤ R * ν) (sub_nonneg.2 hS2)
          linarith
        have RS : 0 ≤ R * S := mul_nonneg R0.le (by linarith)
        have RS2 : R * S ≤ R * (63 / 20) := mul_le_mul_of_nonneg_left hS2 R0.le
        have big : S + 3 * R ≤ S * R + S / 2 - R ^ 2 - 2 * R + (H - γ * μ * H - 20 * S - 10 * R) * (10 * R) - Ab μ K := by
          rw [hAb, hgH]
          have : 182 * R ≤ 812 * R * ν - 200 * R * (S * ν) := by linarith
          have := mul_le_mul_of_nonneg_left this R0.le
          linarith
        have bnd : 0 ≤ ⟪X 1 - PP K (K + 1), PP K (K + 1)⟫_ℝ - AA μ K (K + 1) := by rw [ev]; linarith
        refine ⟨by omega, ?_, bnd, by omega⟩
        apply cmp (K + 1) (X 1) (by omega)
        · intro j hj
          rw [ev]; refine le_trans ?_ big
          rw [(Pv j hj).1, inner_W3, pt_fst, pt_snd, mul_zero, add_zero]
          refine (vb _ j).trans ?_
          rw [eX, norm_mul, hωn, mul_one]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg R0.le, Real.norm_of_nonneg (by linarith : 0 ≤ S)]
          have : ‖(2 : ℂ) - om K‖ ≤ 3 := by
            refine (norm_sub_le _ _).trans ?_
            rw [hωn]; norm_num
          have := mul_le_mul_of_nonneg_left this R0.le
          linarith
        · rw [ev, ea, hAa, hgH]
          have := mul_le_mul_of_nonneg_left key1 R0.le
          linarith
        · rw [← Pb.2]
    · -- polygon steps
      have hlt : t % K < K := Nat.mod_lt _ hKp
      rw [it t ht]
      obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
      obtain ⟨w, hw1, hw2⟩ := L n
      simp only at hw1
      have hv : PP K ((n + 1) % K) = pt (om K ^ (n + 1)) 0 := by rw [(Pv _ hlt).1, ← om_mod (by omega)]
      have eX : (X (n + 1) - PP K ((n + 1) % K)).fst = ((S : ℂ) + w - 1) * om K ^ (n + 1) := by rw [WithLp.sub_fst, hw1, hv, pt_fst]; ring
      have eY : (X (n + 1) - PP K ((n + 1) % K)).snd = (X (n + 1)).snd := by rw [WithLp.sub_snd, hv, pt_snd, sub_zero]
      have hh1 : h ≤ 71 / 100 := abs_le_of_sq_le_sq' (by linarith : h ^ 2 ≤ (71 / 100) ^ 2) (by norm_num) |>.2
      have wre := (abs_le.1 (Complex.abs_re_le_norm w)).1
      have wim := Complex.abs_im_le_norm w
      have w1 : ‖w‖ ≤ 79 / 100 := hw2.trans (by
        have : S ^ 2 * h ≤ 10 * (71 / 100) := mul_le_mul (by linarith) hh1 hs0.le (by norm_num)
        linarith)
      have w2 : ‖w‖ ≤ S - 11 / 10 := hw2.trans (by
        have : S ^ 2 * h ≤ S ^ 2 * (71 / 100) := mul_le_mul_of_nonneg_left hh1 (sq_nonneg S)
        linarith)
      have nre : ((S : ℂ) + w - 1).re = S + w.re - 1 := by simp
      have nim : ((S : ℂ) + w - 1).im = w.im := by simp
      have ev : ⟪X (n + 1) - PP K ((n + 1) % K), PP K ((n + 1) % K)⟫_ℝ - AA μ K ((n + 1) % K) = S + w.re - 1 := by
        rw [(Pv _ hlt).2, inner_W3, eX, hv, pt_fst, pt_snd, mul_zero, add_zero, sub_zero]
        nth_rewrite 2 [← one_mul (om K ^ (n + 1))]
        rw [inner_rot (norm_om_pow K _), inner_eq, nre]; simp
      have k0 : 0 ≤ k := by
        apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        · have := Real.pi_pos; have : 0 ≤ Real.pi / K := by positivity
          linarith
        · have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast (by omega : 2 ≤ K)
          exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hK2
      have cone : |((S : ℂ) + w - 1).im| * k ≤ ((S : ℂ) + w - 1).re * h := by
        rw [nre, nim]
        have hhk : h + k ≤ 3 / 2 := abs_le_of_sq_le_sq' (by linarith [sq_nonneg (h - k)] : (h + k) ^ 2 ≤ (3 / 2) ^ 2) (by norm_num) |>.2
        have c1 : |w.im| * k ≤ ‖w‖ * k := mul_le_mul_of_nonneg_right wim k0
        have c2 : (S - ‖w‖ - 1) * h ≤ (S + w.re - 1) * h := mul_le_mul_of_nonneg_right (by linarith) hs0.le
        have c3 : ‖w‖ * (h + k) ≤ S ^ 2 * h / 9 * (3 / 2) := mul_le_mul hw2 hhk (by linarith) (by positivity)
        have c4 : S ^ 2 / 6 ≤ S - 1 := by linarith
        have c5 := mul_le_mul_of_nonneg_right c4 hs0.le
        linarith
      have nn : ‖(S : ℂ) + w - 1‖ ≤ 3 := by
        have : (S : ℂ) + w - 1 = ((S - 1 : ℝ) : ℂ) + w := by push_cast; ring
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
      have yb := Yb (n + 1) ht
      refine ⟨by omega, ?_, by rw [ev]; linarith, fun _ => by rw [ev]; linarith⟩
      apply cmp _ _ (by omega)
      · intro j hj
        have := cone_rot (by omega : 2 ≤ K) (n + 1) j cone
        have e1 : ⟪X (n + 1) - PP K ((n + 1) % K), PP K j⟫_ℝ = ⟪((S : ℂ) + w - 1) * om K ^ (n + 1), om K ^ j⟫_ℝ := by
          rw [inner_W3, eX, (Pv j hj).1, pt_fst, pt_snd, mul_zero, add_zero]
        have e2 : ⟪X (n + 1) - PP K ((n + 1) % K), PP K ((n + 1) % K)⟫_ℝ = ⟪((S : ℂ) + w - 1) * om K ^ (n + 1), om K ^ (n + 1)⟫_ℝ := by
          rw [inner_W3, eX, hv, pt_fst, pt_snd, mul_zero, add_zero]
        rw [(Pv _ hlt).2, sub_zero, e1, e2]
        exact this
      · rw [ev]
        have : ⟪X (n + 1) - PP K ((n + 1) % K), PP K K⟫_ℝ ≤ 3 * R + (H - 812 * R * ν) * (20 * R) := by
          rw [inner_W3, eX, eY, Pa.1, pt_fst, pt_snd]
          have c1 := real_inner_le_norm (((S : ℂ) + w - 1) * om K ^ (n + 1)) (((-R : ℝ) : ℂ) * om K)
          rw [norm_mul, norm_mul, norm_om_pow, hωn, mul_one, mul_one, Complex.norm_real, norm_neg, Real.norm_of_nonneg R0.le] at c1
          have c2 := mul_le_mul_of_nonneg_right nn R0.le
          have c3 := mul_le_mul_of_nonneg_right yb (by linarith : 0 ≤ 20 * R)
          linarith
        rw [hAa, hAb]
        linarith
      · rw [ev]
        have : ⟪X (n + 1) - PP K ((n + 1) % K), PP K (K + 1)⟫_ℝ ≤ 9 * R + (H - 812 * R * ν) * (10 * R) := by
          rw [inner_W3, eX, eY, Pb.1, pt_fst, pt_snd]
          have c1 := real_inner_le_norm (((S : ℂ) + w - 1) * om K ^ (n + 1)) ((R : ℂ) * (2 - om K) * om K)
          rw [norm_mul, norm_mul, norm_mul, norm_om_pow, hωn, mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg R0.le] at c1
          have c4 : ‖(2 : ℂ) - om K‖ ≤ 3 := by
            refine (norm_sub_le _ _).trans ?_
            rw [hωn]; norm_num
          have c5 : R * ‖(2 : ℂ) - om K‖ ≤ R * 3 := mul_le_mul_of_nonneg_left c4 R0.le
          have c2 := mul_le_mul nn c5 (by positivity) (by norm_num)
          have c3 := mul_le_mul_of_nonneg_right yb (by linarith : 0 ≤ 10 * R)
          linarith
        rw [hAb]; linarith
  have path := hb_eq_fr (G := G) (g := g) (β := β) (γ := γ) (x₀ := x₀) (fun t => (hfg _ (act t).1 _ (act t).2.1 (act t).2.2.1).1)
  intro t ht
  rw [path t]
  obtain ⟨b1, b2, b3, b4⟩ := act t
  rw [(hfg _ b1 _ b2 b3).2]
  have b5 := b4 ht
  have hlt : t % K < K := Nat.mod_lt _ hKp
  rw [it t ht] at b5 ⊢
  have n1 : ‖PP K (t % K)‖ ^ 2 = 1 := by rw [(Pv _ hlt).1, normsq_W3, pt_fst, pt_snd, norm_om_pow]; norm_num
  rw [inner_sub_left, real_inner_self_eq_norm_sq, n1] at b5
  have b6 : 0 ≤ μ / 2 * ‖X t‖ ^ 2 := by positivity
  rw [n1]
  have b7 := mul_le_mul_of_nonneg_left (by linarith : 3 / 5 ≤ ⟪X t, PP K (t % K)⟫_ℝ - 1 / 2 - AA μ K (t % K)) m1.le
  have : (1 - μ) * (3 / 5) ≥ 1 / 2 := by linarith
  linarith

end Tuning
