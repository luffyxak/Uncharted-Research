import RestLocal
import Sum
import HeavyBall

/-! Main theorem, start at rest: one function defeats heavy ball at every setting of its two parameters, from `x₀ = x₁`. -/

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

/-- **One function defeats every tuning of heavy ball, started at rest.**
For every `0 < μ ≤ 1/1000` there are a finite-dimensional Euclidean space, a `μ`-strongly convex, `1`-smooth function `f`
on it with gradient `g` and minimiser `xs`, and a point `a` with a ball around it, such that for all `x₀, x₁` in the ball
(in particular for every start at rest `x₀ = x₁`) and **every** real step `γ` and momentum `β`,
the heavy-ball iterates do not approach `xs` like `O(q^t)` for any `q < 1 - 18 μ`. -/
theorem one_function_defeats_every_tuning_from_rest {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) :
    ∃ (ι : Type) (_ : Fintype ι) (f : PiLp 2 (fun _ : ι => V) → ℝ)
      (g : PiLp 2 (fun _ : ι => V) → PiLp 2 (fun _ : ι => V)) (xs a : PiLp 2 (fun _ : ι => V)) (δ : ℝ),
      (∀ x, HasGradientAt f (g x) x) ∧ (∀ x y, ‖g x - g y‖ ≤ ‖x - y‖) ∧ IsClass μ 1 f g ∧ g xs = 0 ∧ 0 < δ ∧
        ∀ x₀ x₁, ‖x₀ - a‖ < δ → ‖x₁ - a‖ < δ →
        ∀ β γ C q : ℝ, 0 < q → q < 1 - 18 * μ → ∃ t, C * q ^ t < ‖hb g β γ x₀ x₁ t - xs‖ := by
  classical
  have hdata : ∀ p : ℝ × ℝ, ∃ (f : V → ℝ) (g : V → V) (a : V) (δ : ℝ), IsClass μ 1 f g ∧ 0 < δ ∧ (p ∈ region μ →
      ∀ p' : ℝ × ℝ, dist p' p < δ → p' ∈ region μ → ∀ y₀ y₁ : V, ‖y₀ - a‖ < δ → ‖y₁ - a‖ < δ →
      ∀ v : V, ¬ Tendsto (fun t => ‖hb g p'.1 p'.2 y₀ y₁ t - v‖) atTop (𝓝 0)) := by
    intro p
    by_cases hp : p ∈ region μ
    · obtain ⟨f, g, a, δ, h2, h3, h4⟩ := local_rest h0 h1 hp
      exact ⟨f, g, a, δ, h2, h3, fun _ => h4⟩
    · exact ⟨_, _, 0, 1, isClass_quad (le_refl μ) (by linarith), one_pos, fun h => absurd h hp⟩
  choose fp gp ap δp hcl hδp hfail using hdata
  obtain ⟨S, hS, hcov⟩ := (region_compact h0).elim_nhds_subcover (fun p => Metric.ball p (δp p))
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
  have hclass' := isClass_dsum hclass
  haveI : ProperSpace (PiLp 2 (fun _ : Bool ⊕ {p // p ∈ S} => V)) := FiniteDimensional.proper_real _
  obtain ⟨xs, hxs⟩ := hclass'.exists_zero h0 zero_le_one
  have hxsi : ∀ c : Bool, xs (Sum.inl c) = 0 := by
    intro c
    have h2 : gi (Sum.inl c) (xs (Sum.inl c)) = 0 := by
      have := congrArg (fun w : PiLp 2 (fun _ : Bool ⊕ {p // p ∈ S} => V) => w (Sum.inl c)) hxs
      exact this
    cases c
    · exact (smul_eq_zero.1 (show μ • xs (Sum.inl false) = 0 from h2)).resolve_left h0.ne'
    · exact (smul_eq_zero.1 (show (1 : ℝ) • xs (Sum.inl true) = 0 from h2)).resolve_left one_ne_zero
  let a : PiLp 2 (fun _ : Bool ⊕ {p // p ∈ S} => V) := (WithLp.equiv 2 _).symm (fun i => match i with
    | Sum.inl _ => mk 1 0
    | Sum.inr p => ap p.1)
  refine ⟨Bool ⊕ {p // p ∈ S}, inferInstance, fun x => ∑ i, fi i (x i), dsum gi, xs, a, δ,
    fun x => hclass'.hasGradientAt h0.le zero_le_one x,
    fun x y => by simpa using hclass'.lipschitz h0.le one_pos x y, hclass', hxs, hδ0, ?_⟩
  intro x₀ x₁ hx₀ hx₁ β γ C q hq0 hq
  have hc0 : ∀ i, ‖x₀ i - a i‖ < δ := fun i => lt_of_le_of_lt (PiLp.norm_apply_le (x₀ - a) i) hx₀
  have hc1 : ∀ i, ‖x₁ i - a i‖ < δ := fun i => lt_of_le_of_lt (PiLp.norm_apply_le (x₁ - a) i) hx₁
  have hlift : ∀ i t, ‖hb (gi i) β γ (x₀ i) (x₁ i) t - xs i‖ ≤ ‖hb (dsum gi) β γ x₀ x₁ t - xs‖ := by
    intro i t
    rw [← hb_dsum]; exact PiLp.norm_apply_le (hb (dsum gi) β γ x₀ x₁ t - xs) i
  by_cases hr : (β, γ) ∈ region μ
  · obtain ⟨p, hpS, hpU⟩ := Set.mem_iUnion₂.1 (hcov hr)
    by_contra hcon
    push_neg at hcon
    refine hfail p (hS p hpS) (β, γ) hpU hr (x₀ (Sum.inr ⟨p, hpS⟩)) (x₁ (Sum.inr ⟨p, hpS⟩))
      (lt_of_lt_of_le (hc0 (Sum.inr ⟨p, hpS⟩)) (hδ p hpS)) (lt_of_lt_of_le (hc1 (Sum.inr ⟨p, hpS⟩)) (hδ p hpS))
      (xs (Sum.inr ⟨p, hpS⟩)) ?_
    have hlim : Tendsto (fun t : ℕ => C * q ^ t) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le (by linarith : q < 1)).const_mul C
      rwa [mul_zero] at this
    exact squeeze_zero (fun _ => norm_nonneg _) (fun t => (hlift (Sum.inr ⟨p, hpS⟩) t).trans (hcon t)) hlim
  · have hs : ∀ c : Bool, (1 - 18 * μ) * ‖x₀ (Sum.inl c) true‖ ≤ ‖x₁ (Sum.inl c) true‖ ∧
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
      have h10 : (1 - 18 * μ) * ‖x₀ (Sum.inl c) true‖ ≤ (1 - 18 * μ) * (1 + δ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h11 : 0 ≤ μ * δ := by positivity
      linarith
    have hquad : ∀ (c : Bool) (l : ℝ), gi (Sum.inl c) = (fun x : V => l • x) → ∀ t,
        ‖hb (fun x : ℂ => l • x) β γ (x₀ (Sum.inl c) true) (x₁ (Sum.inl c) true) t‖
          ≤ ‖hb (dsum gi) β γ x₀ x₁ t - xs‖ := by
      intro c l hgl t
      have h2 := hlift (Sum.inl c) t
      rw [hxsi c, sub_zero, hgl] at h2
      rw [← hb_coord]
      exact (PiLp.norm_apply_le _ true).trans h2
    rcases outside_region h0 h1 hq0 hq hr (k := 1 - 18 * μ) hq (hs false).1 (hs false).2 (hs true).1 (hs true).2 C with
      ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t, ht.trans_le (hquad false μ rfl t)⟩
    · exact ⟨t, ht.trans_le (hquad true 1 rfl t)⟩

end Tuning

#print axioms Tuning.one_function_defeats_every_tuning_from_rest
