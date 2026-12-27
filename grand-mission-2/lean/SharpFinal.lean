import SharpPiece
import Sum

/-! The sharp constant: one function, one start at rest, no setting of heavy ball better than `1 - 8 μ`. -/

namespace Tuning
open InnerProductSpace Filter Topology

lemma hb_coord (l β γ : ℝ) (y₀ y₁ : V) (i : Bool) (t : ℕ) :
    hb (fun x : V => l • x) β γ y₀ y₁ t i = hb (fun x : ℂ => l • x) β γ (y₀ i) (y₁ i) t := by
  have : ∀ t, hb (fun x : V => l • x) β γ y₀ y₁ t i = hb (fun x : ℂ => l • x) β γ (y₀ i) (y₁ i) t ∧
      hb (fun x : V => l • x) β γ y₀ y₁ (t + 1) i = hb (fun x : ℂ => l • x) β γ (y₀ i) (y₁ i) (t + 1) := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show hb (fun x : V => l • x) β γ y₀ y₁ (n + 2) i = hb (fun x : ℂ => l • x) β γ (y₀ i) (y₁ i) (n + 2)
      simp only [hb, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
      rw [ih.1, ih.2]
  exact (this t).1

/-- A slower geometric rate wins against any constant. -/
lemma exists_beat {q ρ c : ℝ} (hq0 : 0 < q) (hq : q < ρ) (hc : 0 < c) (C : ℝ) : ∃ t : ℕ, 1 ≤ t ∧ C * q ^ t < c * ρ ^ t := by
  have hρ : 0 < ρ := hq0.trans hq
  have h1 : Tendsto (fun t : ℕ => C * (q / ρ) ^ t) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hρ).2 hq)).const_mul C
    rwa [mul_zero] at this
  obtain ⟨t, ht1, ht⟩ := ((eventually_ge_atTop 1).and (h1.eventually (gt_mem_nhds hc))).exists
  refine ⟨t, ht1, ?_⟩
  have h2 := mul_lt_mul_of_pos_right ht (pow_pos hρ t)
  calc C * q ^ t = C * (q / ρ) ^ t * ρ ^ t := by rw [div_pow]; field_simp
    _ < _ := h2

/-- **Sharp constant, any scale.** One `μ`-strongly convex, `1`-smooth function with minimiser `0` and one ball of starts,
such that for **every** momentum `β` and step `γ` the iterates are not `O(q^t)` for any `q < 1 - 8 μ`. -/
theorem sharp_constant_aux {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) :
    ∃ (ι : Type) (_ : Fintype ι) (f : PiLp 2 (fun _ : ι => V) → ℝ)
      (g : PiLp 2 (fun _ : ι => V) → PiLp 2 (fun _ : ι => V)) (a : PiLp 2 (fun _ : ι => V)) (δ : ℝ),
      IsClass μ 1 f g ∧ g 0 = 0 ∧ 1 ≤ ‖a‖ ∧ 0 < δ ∧
        ∀ x₀ x₁, ‖x₀ - a‖ < δ → ‖x₁ - a‖ < δ →
        ∀ β γ C q : ℝ, 0 < q → q < 1 - 8 * μ → ∃ t, C * q ^ t < ‖hb g β γ x₀ x₁ t‖ := by
  classical
  have hdata : ∀ p : ℝ × ℝ, ∃ (f : V → ℝ) (g : V → V) (a : V) (δ ρ c : ℝ), IsClass μ 1 f g ∧ g 0 = 0 ∧ 0 < δ ∧
      1 - 8 * μ < ρ ∧ 0 < c ∧ (p ∈ region8 μ →
      ∀ p' : ℝ × ℝ, dist p' p < δ → p' ∈ region8 μ → ∀ y₀ y₁ : V, ‖y₀ - a‖ < δ → ‖y₁ - a‖ < δ →
      ∀ t, 1 ≤ t → c * ρ ^ t ≤ ‖hb g p'.1 p'.2 y₀ y₁ t‖) := by
    intro p
    by_cases hp : p ∈ region8 μ
    · obtain ⟨f, g, a, δ, ρ, c, h2, h3, h4, h5, h6, h7⟩ := local8 h0 h1 hp
      exact ⟨f, g, a, δ, ρ, c, h2, h3, h4, h5, h6, fun _ => h7⟩
    · exact ⟨_, _, 0, 1, 1, 1, isClass_quad (le_refl μ) (by linarith), by simp, one_pos, by linarith, one_pos,
        fun h => absurd h hp⟩
  choose fp gp ap δp ρp cp hcl hg0 hδp hρp hcp hfail using hdata
  obtain ⟨S, hS, hcov⟩ := (region8_compact h0 h1).elim_nhds_subcover (fun p => Metric.ball p (δp p))
    (fun p _ => Metric.ball_mem_nhds p (hδp p))
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ μ ∧ ∀ p ∈ S, δ ≤ δp p := by
    clear hcov hS
    induction S using Finset.induction_on with
    | empty => exact ⟨μ, h0, le_refl _, by simp⟩
    | insert p S _ ih =>
      obtain ⟨δ, h2, h3, h4⟩ := ih
      refine ⟨min δ (δp p), lt_min h2 (hδp p), (min_le_left _ _).trans h3, ?_⟩
      intro p' hp'
      rcases Finset.mem_insert.1 hp' with rfl | h
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h4 p' h)
  let gi : Bool ⊕ {p // p ∈ S} → V → V := fun i => match i with
    | Sum.inl false => fun x => μ • x
    | Sum.inl true => fun x => (1 : ℝ) • x
    | Sum.inr p => gp p.1
  let fi : Bool ⊕ {p // p ∈ S} → V → ℝ := fun i => match i with
    | Sum.inl false => fun x => μ / 2 * ‖x‖ ^ 2
    | Sum.inl true => fun x => 1 / 2 * ‖x‖ ^ 2
    | Sum.inr p => fp p.1
  have hclass : ∀ i, IsClass μ 1 (fi i) (gi i) := by
    rintro ((_ | _) | p)
    · exact isClass_quad (le_refl μ) (by linarith)
    · exact isClass_quad (by linarith) (le_refl 1)
    · exact hcl p.1
  have hgi0 : ∀ i, gi i 0 = 0 := by
    rintro ((_ | _) | p)
    · exact smul_zero μ
    · exact smul_zero (1 : ℝ)
    · exact hg0 p.1
  have hclass' := isClass_dsum hclass
  let a : PiLp 2 (fun _ : Bool ⊕ {p // p ∈ S} => V) := (WithLp.equiv 2 _).symm (fun i => match i with
    | Sum.inl _ => mk 1 0
    | Sum.inr p => ap p.1)
  have ha1 : 1 ≤ ‖a‖ := by
    have h2 := PiLp.norm_apply_le a (Sum.inl true)
    have h3 := PiLp.norm_apply_le (a (Sum.inl true)) true
    have h4 : (a (Sum.inl true)) true = (1 : ℂ) := rfl
    rw [h4, norm_one] at h3
    exact h3.trans h2
  refine ⟨Bool ⊕ {p // p ∈ S}, inferInstance, _, dsum gi, a, δ, hclass', ?_, ha1, hδ0, ?_⟩
  · ext i : 1
    exact hgi0 i
  intro x₀ x₁ hx₀ hx₁ β γ C q hq0 hq
  have hc0 : ∀ i, ‖x₀ i - a i‖ < δ := fun i => lt_of_le_of_lt (PiLp.norm_apply_le (x₀ - a) i) hx₀
  have hc1 : ∀ i, ‖x₁ i - a i‖ < δ := fun i => lt_of_le_of_lt (PiLp.norm_apply_le (x₁ - a) i) hx₁
  have hlift : ∀ i t, ‖hb (gi i) β γ (x₀ i) (x₁ i) t‖ ≤ ‖hb (dsum gi) β γ x₀ x₁ t‖ := by
    intro i t
    rw [← hb_dsum]; exact PiLp.norm_apply_le (hb (dsum gi) β γ x₀ x₁ t) i
  by_cases hr : (β, γ) ∈ region8 μ
  · obtain ⟨p, hpS, hpU⟩ := Set.mem_iUnion₂.1 (hcov hr)
    obtain ⟨t, ht1, ht⟩ := exists_beat hq0 (hq.trans (hρp p)) (hcp p) C
    exact ⟨t, ht.trans_le ((hfail p (hS p hpS) (β, γ) hpU hr (x₀ (Sum.inr ⟨p, hpS⟩)) (x₁ (Sum.inr ⟨p, hpS⟩))
      (lt_of_lt_of_le (hc0 (Sum.inr ⟨p, hpS⟩)) (hδ p hpS)) (lt_of_lt_of_le (hc1 (Sum.inr ⟨p, hpS⟩)) (hδ p hpS)) t ht1).trans
      (hlift (Sum.inr ⟨p, hpS⟩) t))⟩
  · have hs : ∀ c : Bool, (1 - 8 * μ) * ‖x₀ (Sum.inl c) true‖ ≤ ‖x₁ (Sum.inl c) true‖ ∧
        x₁ (Sum.inl c) true ≠ 0 := by
      intro c
      have h5 : ‖x₀ (Sum.inl c) true - 1‖ < δ :=
        lt_of_le_of_lt (PiLp.norm_apply_le (x₀ (Sum.inl c) - mk 1 0) true) (hc0 (Sum.inl c))
      have h6 : ‖x₁ (Sum.inl c) true - 1‖ < δ :=
        lt_of_le_of_lt (PiLp.norm_apply_le (x₁ (Sum.inl c) - mk 1 0) true) (hc1 (Sum.inl c))
      have h7 := norm_sub_norm_le (1 : ℂ) (x₁ (Sum.inl c) true)
      rw [norm_sub_rev, norm_one] at h7
      have h8 := norm_sub_norm_le (x₀ (Sum.inl c) true) (1 : ℂ)
      rw [norm_one] at h8
      have h9 : 0 < ‖x₁ (Sum.inl c) true‖ := by linarith
      refine ⟨?_, norm_pos_iff.1 h9⟩
      have h10 : (1 - 8 * μ) * ‖x₀ (Sum.inl c) true‖ ≤ (1 - 8 * μ) * (1 + δ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h11 : 0 ≤ μ * δ := by positivity
      linarith
    have hquad : ∀ (c : Bool) (l : ℝ), gi (Sum.inl c) = (fun x : V => l • x) → ∀ t,
        ‖hb (fun x : ℂ => l • x) β γ (x₀ (Sum.inl c) true) (x₁ (Sum.inl c) true) t‖
          ≤ ‖hb (dsum gi) β γ x₀ x₁ t‖ := by
      intro c l hgl t
      have h2 := hlift (Sum.inl c) t
      rw [hgl] at h2
      rw [← hb_coord]
      exact (PiLp.norm_apply_le _ true).trans h2
    rcases outside_region8 h0 h1 hq0 hq hr (k := 1 - 8 * μ) hq (hs false).1 (hs false).2 (hs true).1 (hs true).2 C with
      ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t, ht.trans_le (hquad false μ rfl t)⟩
    · exact ⟨t, ht.trans_le (hquad true 1 rfl t)⟩

/-- **The constant 8, for one fixed function and one fixed start at rest.**
For every `0 < μ ≤ 1/1000` there are a finite-dimensional Euclidean space, a `μ`-strongly convex, `1`-smooth function `f` on it
with gradient `g` and minimiser `0`, a point `a` at distance exactly `1` from the minimiser and a ball around it, such that for
all `x₀, x₁` in the ball (in particular from rest, `x₀ = x₁ = a`) and for **every** real momentum `β` and step `γ`
the heavy-ball iterates are not `O(q^t)` for any `q < 1 - 8 μ`. -/
theorem sharp_constant {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) :
    ∃ (ι : Type) (_ : Fintype ι) (f : PiLp 2 (fun _ : ι => V) → ℝ)
      (g : PiLp 2 (fun _ : ι => V) → PiLp 2 (fun _ : ι => V)) (a : PiLp 2 (fun _ : ι => V)) (δ : ℝ),
      (∀ x, HasGradientAt f (g x) x) ∧ (∀ x y, ‖g x - g y‖ ≤ ‖x - y‖) ∧ IsClass μ 1 f g ∧ g 0 = 0 ∧ ‖a‖ = 1 ∧ 0 < δ ∧
        ∀ x₀ x₁, ‖x₀ - a‖ < δ → ‖x₁ - a‖ < δ →
        ∀ β γ C q : ℝ, 0 < q → q < 1 - 8 * μ → ∃ t, C * q ^ t < ‖hb g β γ x₀ x₁ t‖ := by
  obtain ⟨ι, hι, f, g, a, δ, hc, hg, ha, hδ, h⟩ := sharp_constant_aux h0 h1
  have ha0 : 0 < ‖a‖ := by linarith
  have hw0 : 0 < ‖a‖⁻¹ := inv_pos.2 ha0
  have hc' := isClass_scale hw0 hc
  refine ⟨ι, hι, _, _, ‖a‖⁻¹ • a, ‖a‖⁻¹ * δ, fun x => hc'.hasGradientAt h0.le zero_le_one x,
    fun x y => by simpa using hc'.lipschitz h0.le one_pos x y, hc', by simp [hg], ?_, by positivity, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hw0.le, inv_mul_cancel₀ ha0.ne']
  intro x₀ x₁ hx₀ hx₁ β γ C q hq0 hq
  have key : ∀ x : PiLp 2 (fun _ : ι => V), ‖x - ‖a‖⁻¹ • a‖ < ‖a‖⁻¹ * δ → ‖‖a‖ • x - a‖ < δ := by
    intro x hx
    have e : ‖a‖ • x - a = ‖a‖ • (x - ‖a‖⁻¹ • a) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ha0.ne', one_smul]
    rw [e, norm_smul, norm_norm]
    calc ‖a‖ * ‖x - ‖a‖⁻¹ • a‖ < ‖a‖ * (‖a‖⁻¹ * δ) := mul_lt_mul_of_pos_left hx ha0
      _ = δ := by rw [← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul]
  obtain ⟨t, ht⟩ := h _ _ (key x₀ hx₀) (key x₁ hx₁) β γ (‖a‖ * C) q hq0 hq
  refine ⟨t, ?_⟩
  have e : ∀ x : PiLp 2 (fun _ : ι => V), x = ‖a‖⁻¹ • (‖a‖ • x) := fun x => by
    rw [smul_smul, inv_mul_cancel₀ ha0.ne', one_smul]
  rw [e x₀, e x₁, hb_scale hw0.ne', norm_smul, Real.norm_of_nonneg hw0.le]
  calc C * q ^ t = ‖a‖⁻¹ * (‖a‖ * C * q ^ t) := by
        rw [mul_assoc, ← mul_assoc ‖a‖⁻¹, inv_mul_cancel₀ ha0.ne', one_mul]
    _ < _ := mul_lt_mul_of_pos_left ht hw0

end Tuning

#print axioms Tuning.sharp_constant
