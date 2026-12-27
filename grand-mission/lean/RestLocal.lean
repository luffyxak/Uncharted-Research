import Forced

/-! For each setting of the region: one function on `ℂ × ℂ` and one starting point, such that heavy ball started at rest
near it does not converge, for all nearby settings. -/

namespace Tuning
open InnerProductSpace Filter Topology

/-- The prescribed field: polygon vertex `ω^t` in the plane; in the extra coordinate a fixed slope up to time `N`, curvature `k` later. -/
noncomputable def fld (K : ℕ) (μ c : ℝ) (N : ℕ) (e : ℕ → ℂ) (t : ℕ) (y : V) : V :=
  μ • y + (1 - μ) • mk (om K ^ t) (if t ≤ N then c • e t else c • y false)

lemma cont_true : Continuous fun w : V => w true := (continuous_apply true).comp (PiLp.continuous_equiv 2 _)
lemma cont_false : Continuous fun w : V => w false := (continuous_apply false).comp (PiLp.continuous_equiv 2 _)

lemma cont_mk {X : Type*} [TopologicalSpace X] (a : ℂ) {b : X → ℂ} (hb : Continuous b) :
    Continuous fun x => mk a (b x) := by
  refine (PiLp.continuous_equiv_symm 2 _).comp (continuous_pi fun i => ?_)
  cases i
  · exact hb
  · exact continuous_const

lemma fld_cont (K : ℕ) (μ c : ℝ) (N : ℕ) (e : ℕ → ℂ) (t : ℕ) : Continuous (fld K μ c N e t) := by
  unfold fld
  refine (continuous_id.const_smul μ).add (Continuous.const_smul ?_ _)
  apply cont_mk
  split_ifs
  · exact continuous_const
  · exact cont_false.const_smul c

/-- Points near the orbit see the vertex `ω^t`. -/
lemma cone_near {K : ℕ} (hK : 2 ≤ K) {z x : ℂ} {t : ℕ} (hx : 2 * ‖x - z * om K ^ t‖ ≤ marg K z) :
    ∀ u ∈ poly K, ⟪x - om K ^ t, u - om K ^ t⟫_ℝ ≤ 0 := by
  obtain ⟨P, hP, hPv⟩ := exists_P (K := K) (by omega)
  have h := proj_vertex hK hP hPv hx
  have h2 := hPv x
  rwa [h] at h2

/-- The error of the plane part against the rotating orbit obeys the homogeneous recursion, whatever happens in the other coordinate. -/
lemma plane_error {K N : ℕ} {μ c β γ : ℝ} {e : ℕ → ℂ} {y₀ y₁ : V} (hD : den K μ (β, γ) ≠ 0) (t : ℕ) :
    let u : ℕ → ℂ := fun t => fr (fld K μ c N e) β γ y₀ y₁ t true - amp K μ (β, γ) * om K ^ t
    u (t + 2) = u (t + 1) + (β • (u (t + 1) - u t) - (γ * μ) • u (t + 1)) := by
  intro u
  have hrec := amp_rec hD
  have hX : fr (fld K μ c N e) β γ y₀ y₁ (t + 2) true
      = fr (fld K μ c N e) β γ y₀ y₁ (t + 1) true
        + β • (fr (fld K μ c N e) β γ y₀ y₁ (t + 1) true - fr (fld K μ c N e) β γ y₀ y₁ t true)
        - γ • (μ • fr (fld K μ c N e) β γ y₀ y₁ (t + 1) true + (1 - μ) • om K ^ (t + 1)) := rfl
  simp only [u]
  rw [hX]
  simp only [Complex.real_smul]
  push_cast at hrec ⊢
  linear_combination (-(om K ^ t)) * hrec

/-- After time `N` the extra coordinate obeys the homogeneous recursion with curvature `k`. -/
lemma aux_rec {K N : ℕ} {μ c k β γ : ℝ} {e : ℕ → ℂ} {y₀ y₁ : V} (hc : (1 - μ) * c = k - μ) {t : ℕ} (ht : N ≤ t) :
    let u : ℕ → ℂ := fun t => fr (fld K μ c N e) β γ y₀ y₁ t false
    u (t + 2) = u (t + 1) + (β • (u (t + 1) - u t) - (γ * k) • u (t + 1)) := by
  intro u
  have hX : u (t + 2) = u (t + 1) + β • (u (t + 1) - u t)
        - γ • (μ • u (t + 1) + (1 - μ) • (if t + 1 ≤ N then c • e (t + 1) else c • u (t + 1))) := rfl
  rw [hX, if_neg (by omega)]
  have hk : k = μ + (1 - μ) * c := by linarith
  rw [hk]; module

/-- If the prescribed slopes come from the quadratic itself, the extra coordinate is the quadratic orbit. -/
lemma aux_nominal {K N : ℕ} {μ c k β γ : ℝ} (hc : (1 - μ) * c = k - μ) (x : ℂ) (L : ℂ) (t : ℕ) :
    fr (fld K μ c N fun t => ((Rp β γ t).eval k : ℝ) • L) β γ (mk x L) (mk x L) t false = ((Rp β γ t).eval k : ℝ) • L := by
  set e : ℕ → ℂ := fun t => ((Rp β γ t).eval k : ℝ) • L with he
  have hk : k = μ + (1 - μ) * c := by linarith
  have : ∀ t, fr (fld K μ c N e) β γ (mk x L) (mk x L) t false = e t ∧
      fr (fld K μ c N e) β γ (mk x L) (mk x L) (t + 1) false = e (t + 1) := by
    intro t
    induction t with
    | zero => exact ⟨by simp [fr, he, Rp], by simp [fr, he, Rp]⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hX : fr (fld K μ c N e) β γ (mk x L) (mk x L) (n + 2) false
          = fr (fld K μ c N e) β γ (mk x L) (mk x L) (n + 1) false
            + β • (fr (fld K μ c N e) β γ (mk x L) (mk x L) (n + 1) false
              - fr (fld K μ c N e) β γ (mk x L) (mk x L) n false)
            - γ • (μ • fr (fld K μ c N e) β γ (mk x L) (mk x L) (n + 1) false
              + (1 - μ) • (if n + 1 ≤ N then c • e (n + 1)
                else c • fr (fld K μ c N e) β γ (mk x L) (mk x L) (n + 1) false)) := rfl
      show fr (fld K μ c N e) β γ (mk x L) (mk x L) (n + 2) false = e (n + 2)
      rw [hX, ih.1, ih.2, ite_self]
      have h1 := hb_eq_Rp β γ k L
      have h2 : e (n + 2) = e (n + 1) + β • (e (n + 1) - e n) - γ • (k • e (n + 1)) := by
        simp only [he]
        rw [← h1, ← h1, ← h1]; rfl
      rw [h2, hk]; module
  exact (this t).1

set_option maxHeartbeats 4000000 in
/-- **Local failure from rest.** -/
lemma local_rest {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ region μ) :
    ∃ (f : V → ℝ) (g : V → V) (a : V) (δ : ℝ), IsClass μ 1 f g ∧ 0 < δ ∧ ∀ p : ℝ × ℝ, dist p p₀ < δ → p ∈ region μ →
      ∀ y₀ y₁ : V, ‖y₀ - a‖ < δ → ‖y₁ - a‖ < δ →
      ∀ v : V, ¬ Tendsto (fun t => ‖hb g p.1 p.2 y₀ y₁ t - v‖) atTop (𝓝 0) := by
  obtain ⟨K, hK, hD, hmg⟩ := exists_orbit h0 h1 hp₀
  obtain ⟨β₀, γ₀⟩ := p₀
  have hγ₀ : 0 < γ₀ := by
    obtain ⟨e1, e2, e3⟩ := hp₀
    simp only at e1 e2 e3
    linarith
  have hK0 : K ≠ 0 := by omega
  set z := amp K μ (β₀, γ₀) with hz
  have hω : 0 < ‖om K - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 (om_ne_one hK))
  obtain ⟨m, hm0, hm1, hm2⟩ : ∃ m > 0, 4 * m ≤ marg K z ∧ 8 * m ≤ ‖om K - 1‖ :=
    ⟨min (marg K z / 4) (‖om K - 1‖ / 8), lt_min (by linarith) (by linarith),
      by have := min_le_left (marg K z / 4) (‖om K - 1‖ / 8); linarith,
      by have := min_le_right (marg K z / 4) (‖om K - 1‖ / 8); linarith⟩
  -- waiting time in the plane
  obtain ⟨N, hN⟩ := uniform_decay (R := ‖z‖ + m + 1) h0 h1 hm0
  -- the extra coordinate
  obtain ⟨k, hk1, hk2, hr1, hr2⟩ := exists_generic (β := β₀) (γ := γ₀) h0 hγ₀.ne'
  set r : ℕ → ℝ := fun t => (Rp β₀ γ₀ t).eval k with hr
  have hrsmall : ∀ σ > 0, ∃ T, ∀ t, T ≤ t → |r (t + 1)| ≤ σ := by
    intro σ hσ
    obtain ⟨T, hT⟩ := uniform_decay (R := 1) h0 h1 hσ
    refine ⟨T, fun t ht => ?_⟩
    have := hT β₀ γ₀ k hp₀ hk1.le hk2.le (hb (fun x : ℂ => k • x) β₀ γ₀ 1 1)
      (fun t => by simp only [hb]; module) (by simp [hb]) (by simp [hb]) t ht
    rw [hb_eq_Rp, norm_smul, norm_one, mul_one, Real.norm_eq_abs] at this
    exact this
  obtain ⟨ρ, hρ, hgap⟩ := exists_gap (r := fun t => r (t + 1)) hr1 hr2 hrsmall N
  have h1μ : 0 < 1 - μ := by linarith
  set c : ℝ := (k - μ) / (1 - μ) with hc
  have hc0 : 0 < c := div_pos (by linarith) h1μ
  have hc1 : c < 1 := by rw [hc, div_lt_one h1μ]; linarith
  have hck : (1 - μ) * c = k - μ := by rw [hc]; field_simp
  -- nominal plane points do not depend on the extra coordinate
  set xs : ℕ → ℂ := fun t => fr (fun t (x : ℂ) => μ • x + (1 - μ) • om K ^ t) β₀ γ₀ 0 0 t with hxs
  have hplane : ∀ (e : ℕ → ℂ) (L : ℂ) (t : ℕ), fr (fld K μ c N e) β₀ γ₀ (mk 0 L) (mk 0 L) t true = xs t := by
    intro e L t
    have : ∀ t, fr (fld K μ c N e) β₀ γ₀ (mk 0 L) (mk 0 L) t true = xs t ∧
        fr (fld K μ c N e) β₀ γ₀ (mk 0 L) (mk 0 L) (t + 1) true = xs (t + 1) := by
      intro t
      induction t with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        have hX : fr (fld K μ c N e) β₀ γ₀ (mk 0 L) (mk 0 L) (n + 2) true
            = fr (fld K μ c N e) β₀ γ₀ (mk 0 L) (mk 0 L) (n + 1) true
              + β₀ • (fr (fld K μ c N e) β₀ γ₀ (mk 0 L) (mk 0 L) (n + 1) true
                - fr (fld K μ c N e) β₀ γ₀ (mk 0 L) (mk 0 L) n true)
              - γ₀ • (μ • fr (fld K μ c N e) β₀ γ₀ (mk 0 L) (mk 0 L) (n + 1) true + (1 - μ) • om K ^ (n + 1)) := rfl
        show fr (fld K μ c N e) β₀ γ₀ (mk 0 L) (mk 0 L) (n + 2) true = xs (n + 2)
        rw [hX, ih.1, ih.2]; rfl
    exact (this t).1
  set B : ℝ := ∑ s ∈ Finset.range N, 2 * ‖xs (s + 1) - om K ^ (s + 1)‖ with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  have hB : ∀ s < N, 2 * ‖xs (s + 1) - om K ^ (s + 1)‖ ≤ B := fun s hs =>
    Finset.single_le_sum (f := fun s => 2 * ‖xs (s + 1) - om K ^ (s + 1)‖) (fun _ _ => by positivity)
      (Finset.mem_range.2 hs)
  have hcc : 0 < c * (1 - c) := mul_pos hc0 (by linarith)
  obtain ⟨g₀, hg1, hg2⟩ : ∃ g₀ : ℝ, 1 ≤ g₀ ∧ 2 * (B + 3) ≤ c * (1 - c) * g₀ := by
    refine ⟨max 1 (2 * (B + 3) / (c * (1 - c))), le_max_left _ _, ?_⟩
    have := le_max_right 1 (2 * (B + 3) / (c * (1 - c)))
    rw [div_le_iff₀ hcc] at this
    linarith
  have hg0 : 0 < g₀ := by linarith
  set Λ : ℝ := 2 * g₀ / ρ with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hΛρ : ρ * Λ = 2 * g₀ := by rw [hΛ]; field_simp
  set es : ℕ → ℂ := fun t => r t • (Λ : ℂ) with hes
  have hnormΛ : ‖(Λ : ℂ)‖ = Λ := by rw [Complex.norm_real, Real.norm_of_nonneg hΛ0.le]
  have hsep : ∀ s < N, ∀ t, s ≠ t → 2 * g₀ ≤ ‖es (s + 1) - es (t + 1)‖ := by
    intro s hs t hst
    simp only [hes]
    rw [← sub_smul, norm_smul, hnormΛ, Real.norm_eq_abs, ← hΛρ]
    exact mul_le_mul_of_nonneg_right ((hgap s hs).2 t hst) hΛ0.le
  have hfar : ∀ s < N, 2 * g₀ ≤ ‖es (s + 1)‖ := by
    intro s hs
    simp only [hes]
    rw [norm_smul, hnormΛ, Real.norm_eq_abs, ← hΛρ]
    exact mul_le_mul_of_nonneg_right (hgap s hs).1 hΛ0.le
  obtain ⟨f, g, hclass, hforce, htail⟩ := exists_piece hK0 h0.le (by linarith : μ ≤ 1) hc0 hc1
    (N := N) (v := fun s => om K ^ (s + 1)) (xs := fun s => xs (s + 1)) (es := fun s => es (s + 1))
    (fun s _ => om_mem hK0 _) (fun s _ => (norm_om_pow K _).le) hB hB0 hg1 hg2
    (fun s hs t _ hst => by have := hsep s hs t hst; linarith)
  -- closeness for finitely many steps
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ : ∃ σ > 0, σ ≤ 1 ∧ σ ≤ μ * g₀ :=
    ⟨min 1 (μ * g₀), lt_min one_pos (by positivity), min_le_left _ _, min_le_right _ _⟩
  have hσg : σ ≤ g₀ := hσ2.trans (by nlinarith)
  obtain ⟨T', hT'⟩ := hrsmall (σ / Λ) (by positivity)
  set T := max T' N + 1 with hT
  have hTN : N < T := by have := le_max_right T' N; omega
  have hesT : ∀ t, T ≤ t → ‖es t‖ ≤ σ := by
    intro t ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have h2 := hT' t' (by have := le_max_left T' N; omega)
    simp only [hes]
    rw [norm_smul, hnormΛ, Real.norm_eq_abs]
    rwa [le_div_iff₀ hΛ0] at h2
  set a : V := mk 0 (Λ : ℂ) with ha
  set Y : ℝ × ℝ × V × V → ℕ → V := fun q => fr (fld K μ c N es) q.1 q.2.1 q.2.2.1 q.2.2.2 with hY
  set q₀ : ℝ × ℝ × V × V := (β₀, γ₀, a, a) with hq₀
  have hYf : ∀ t, Y q₀ t false = es t := fun t => aux_nominal hck 0 (Λ : ℂ) t
  have hYt : ∀ t, Y q₀ t true = xs t := fun t => hplane es (Λ : ℂ) t
  have hev : ∀ᶠ q in 𝓝 q₀, ∀ t ∈ Finset.range (T + 2), ‖Y q t - Y q₀ t‖ < σ := by
    rw [Filter.eventually_all_finset]
    intro t _
    have h2 := (fr_continuous (fld_cont K μ c N es) t).continuousAt (x := q₀)
    have h3 := h2.eventually (Metric.ball_mem_nhds _ hσ0)
    filter_upwards [h3] with q hq
    rwa [dist_eq_norm] at hq
  obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.eventually_nhds_iff.1 hev
  have hdenc : Continuous (fun p : ℝ × ℝ => den K μ p) := by unfold den; fun_prop
  have hcont : ContinuousAt (fun p : ℝ × ℝ => amp K μ p) (β₀, γ₀) := by
    unfold amp
    exact ContinuousAt.div (by fun_prop) hdenc.continuousAt hD
  have ev1 : ∀ᶠ p in 𝓝 (β₀, γ₀), den K μ p ≠ 0 := hdenc.continuousAt.eventually_ne hD
  have ev2 : ∀ᶠ p in 𝓝 (β₀, γ₀), ‖amp K μ p - z‖ < m := by
    have := hcont.eventually (Metric.ball_mem_nhds _ hm0)
    filter_upwards [this] with p hp
    rwa [dist_eq_norm] at hp
  obtain ⟨δ₂, hδ₂, hamp⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
  refine ⟨f, g, a, min 1 (min δ₁ δ₂), hclass, lt_min one_pos (lt_min hδ₁ hδ₂), ?_⟩
  rintro ⟨β, γ⟩ hdist hp y₀ y₁ hy₀ hy₁ v hlim
  have hd1 : min 1 (min δ₁ δ₂) ≤ 1 := min_le_left _ _
  have hd2 : min 1 (min δ₁ δ₂) ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : min 1 (min δ₁ δ₂) ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hD', hz'⟩ := hamp (lt_of_lt_of_le hdist hd3)
  set z' := amp K μ (β, γ) with hz'def
  have hclose' : ∀ t < T + 2, ‖Y (β, γ, y₀, y₁) t - Y q₀ t‖ < σ := by
    have hq : dist ((β, γ, y₀, y₁) : ℝ × ℝ × V × V) q₀ < δ₁ := by
      rw [Prod.dist_eq] at hdist
      have e1 := lt_of_le_of_lt (le_max_left _ _) hdist
      have e2 := lt_of_le_of_lt (le_max_right _ _) hdist
      rw [hq₀, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      refine max_lt (lt_of_lt_of_le e1 hd2) (max_lt (lt_of_lt_of_le e2 hd2) (max_lt ?_ ?_))
      · rw [dist_eq_norm]; exact lt_of_lt_of_le hy₀ hd2
      · rw [dist_eq_norm]; exact lt_of_lt_of_le hy₁ hd2
    exact fun t ht => hclose hq t (Finset.mem_range.2 ht)
  set y : ℕ → V := Y (β, γ, y₀, y₁) with hy
  have hcoord : ∀ (w : V) (i : Bool), ‖w i‖ ≤ ‖w‖ := fun w i => PiLp.norm_apply_le w i
  -- the plane part follows the orbit from time `N + 1` on
  have hz'n : ‖z'‖ ≤ ‖z‖ + m := by
    have := norm_sub_norm_le z' z; linarith
  have htube : ∀ t, N ≤ t → ‖y (t + 1) true - z' * om K ^ (t + 1)‖ ≤ m := by
    refine hN β γ μ hp le_rfl (by linarith) (fun t => y t true - z' * om K ^ t) (plane_error hD') ?_ ?_
    · have h2 : ‖y₀ true‖ < 1 := by
        have h3 := hcoord (y₀ - a) true
        have h4 : (y₀ - a) true = y₀ true := by show y₀ true - 0 = _; rw [sub_zero]
        rw [h4] at h3; linarith
      show ‖y₀ true - z' * om K ^ 0‖ ≤ _
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_om_pow, mul_one]; linarith
    · have h2 : ‖y₁ true‖ < 1 := by
        have h3 := hcoord (y₁ - a) true
        have h4 : (y₁ - a) true = y₁ true := by show y₁ true - 0 = _; rw [sub_zero]
        rw [h4] at h3; linarith
      show ‖y₁ true - z' * om K ^ 1‖ ≤ _
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_om_pow, mul_one]; linarith
  -- the extra coordinate stays away from the forcing steps
  have hsmall : ∀ t, T ≤ t → ‖y (t + 1) false‖ ≤ g₀ := by
    intro t ht
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
    obtain ⟨r1, r2, r3⟩ := region_facts h0 h1 hp hk1.le hk2.le
    have hl0 : 0 < γ * k := lt_of_lt_of_le (by positivity) r1
    have hμ2 : 0 < μ ^ 2 := by positivity
    have hμ3 : μ ^ 2 ≤ 1 := by nlinarith
    have hW := W_le (θ := μ ^ 2) (by linarith) hl0.le hμ3 r3 (u := fun t => y t false) (n := T)
      (fun t ht => aux_rec hck (by omega)) j
    have hb1 : ∀ t < T + 2, T ≤ t → ‖y t false‖ ≤ 2 * σ := by
      intro t h2 h3
      have h4 := (hcoord (y t - Y q₀ t) false).trans (hclose' t h2).le
      have h5 : (y t - Y q₀ t) false = y t false - es t := by rw [← hYf t]; rfl
      rw [h5] at h4
      have h6 := norm_sub_norm_le (y t false) (es t)
      have h7 := hesT t h3
      linarith
    have hW0 := W_bound (u := fun t => y t false) (t := T) hl0.le r2 (hb1 T (by omega) le_rfl) (hb1 (T + 1) (by omega) (by omega))
    refine norm_le_of_W (u := fun t => y t false) hl0 r2 hg0.le ?_
    have h8 : (1 - μ ^ 2) ^ j ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h9 : 0 ≤ (1 - μ ^ 2) ^ j := pow_nonneg (by linarith) j
    have h10 : σ ^ 2 ≤ (μ * g₀) ^ 2 := pow_le_pow_left₀ hσ0.le hσ2 2
    calc _ ≤ (1 - μ ^ 2) ^ j * W (γ * k) (fun t => y t false) T := hW
      _ ≤ (1 - μ ^ 2) ^ j * (5 * (2 * σ) ^ 2) := mul_le_mul_of_nonneg_left hW0 h9
      _ ≤ 1 * (5 * (2 * σ) ^ 2) := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ ≤ 317 * μ ^ 2 * g₀ ^ 2 := by
          have : 0 ≤ (μ * g₀) ^ 2 := by positivity
          nlinarith
      _ ≤ γ * k * g₀ ^ 2 := mul_le_mul_of_nonneg_right r1 (by positivity)
  have haway : ∀ t, N ≤ t → ∀ s < N, g₀ ≤ ‖y (t + 1) false - es (s + 1)‖ := by
    intro t ht s hs
    rcases Nat.lt_or_ge t T with h | h
    · have h4 := (hcoord (y (t + 1) - Y q₀ (t + 1)) false).trans (hclose' (t + 1) (by omega)).le
      have h5 : (y (t + 1) - Y q₀ (t + 1)) false = y (t + 1) false - es (t + 1) := by rw [← hYf (t + 1)]; rfl
      rw [h5] at h4
      have h6 := hsep s hs t (by omega)
      have h7 : es (s + 1) - es (t + 1) = (y (t + 1) false - es (t + 1)) - (y (t + 1) false - es (s + 1)) := by abel
      rw [h7] at h6
      have h8 := norm_sub_le (y (t + 1) false - es (t + 1)) (y (t + 1) false - es (s + 1))
      linarith
    · have h4 := hsmall t h
      have h5 := hfar s hs
      have h6 := norm_sub_norm_le (es (s + 1)) (y (t + 1) false)
      rw [norm_sub_rev] at h6
      linarith
  -- so the true gradient is the prescribed one
  have hmarg' : 2 * m ≤ marg K z' := by
    have := marg_close hK (z := z) (z' := z')
    linarith
  have hfield : ∀ t, g (y (t + 1)) = fld K μ c N es (t + 1) (y (t + 1)) := by
    intro t
    unfold fld
    rcases Nat.lt_or_ge t N with h | h
    · rw [if_pos (by omega)]
      refine hforce t h _ ?_
      have h2 := hclose' (t + 1) (by omega)
      have h3 : mk (xs (t + 1)) (es (t + 1)) = Y q₀ (t + 1) := V_ext (hYt _).symm (hYf _).symm
      rw [h3]; linarith
    · rw [if_neg (by omega)]
      refine htail _ _ (om_mem hK0 _) (norm_om_pow K _).le (cone_near hK (z := z') ?_) (haway t h)
      have := htube t h
      linarith
  have hhb : ∀ t, hb g β γ y₀ y₁ t = y t := hb_eq_fr hfield
  -- a rotating orbit does not converge
  have hz1 : 1 ≤ ‖z'‖ := by
    have := big_of_marg hK hm0 hmarg'; linarith
  have hlim' := (hlim.eventually (gt_mem_nhds (show 0 < ‖om K - 1‖ / 8 by linarith)))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hlim'
  set t := max t₀ N + 1 with ht
  have ht1 := ht₀ t (by have := le_max_left t₀ N; omega)
  have ht2 := ht₀ (t + 1) (by have := le_max_left t₀ N; omega)
  simp only [hhb] at ht1 ht2
  have s1 := (hcoord (y t - v) true).trans ht1.le
  have s2 := (hcoord (y (t + 1) - v) true).trans ht2.le
  have s3 := htube (max t₀ N) (le_max_right _ _)
  have s4 := htube t (by have := le_max_right t₀ N; omega)
  rw [← ht] at s3
  have key : z' * om K ^ t * (om K - 1) = ((y (t + 1) - v) true - (y t - v) true)
      - (y (t + 1) true - z' * om K ^ (t + 1)) + (y t true - z' * om K ^ t) := by
    show _ = ((y (t + 1) true - v true) - (y t true - v true)) - _ + _
    ring
  have hn : ‖om K - 1‖ ≤ ‖z' * om K ^ t * (om K - 1)‖ := by
    rw [norm_mul, norm_mul, norm_om_pow, mul_one]
    nlinarith
  rw [key] at hn
  have n1 := norm_add_le (((y (t + 1) - v) true - (y t - v) true) - (y (t + 1) true - z' * om K ^ (t + 1)))
    (y t true - z' * om K ^ t)
  have n2 := norm_sub_le ((y (t + 1) - v) true - (y t - v) true) (y (t + 1) true - z' * om K ^ (t + 1))
  have n3 := norm_sub_le ((y (t + 1) - v) true) ((y t - v) true)
  linarith

end Tuning
