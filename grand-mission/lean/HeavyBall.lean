import Cycle
import Sum

/-! Main theorem: one function defeats heavy ball at every setting of its two parameters. -/

namespace Tuning
open InnerProductSpace Filter Topology


lemma region_compact {μ : ℝ} (h0 : 0 < μ) : IsCompact (region μ) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := ((1 : ℝ), (4 : ℝ))))
  · have c1 : IsClosed {p : ℝ × ℝ | 35.67 * μ ≤ 1 - p.1} := isClosed_le (by fun_prop) (by fun_prop)
    have c2 : IsClosed {p : ℝ × ℝ | 8.9 * (1 - p.1) ≤ p.2} := isClosed_le (by fun_prop) (by fun_prop)
    have c3 : IsClosed {p : ℝ × ℝ | p.2 ≤ 2 * (1 + p.1)} := isClosed_le (by fun_prop) (by fun_prop)
    exact c1.inter (c2.inter c3)
  · rintro ⟨β, γ⟩ ⟨e1, e2, e3⟩
    simp only at e1 e2 e3
    exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩

/-- **One function defeats every tuning of heavy ball.**
For every `0 < μ ≤ 1/1000` there are a finite-dimensional Euclidean space, a `μ`-strongly convex, `1`-smooth function `f`
on it with gradient `g` and minimiser `0`, and a ball of starting pairs, such that for every start in the ball and
**every** real step `γ` and momentum `β`, the heavy-ball iterates are not `O(q^t)` for any `q < 1 - 18 μ`. -/
theorem one_function_defeats_every_tuning {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) :
    ∃ (ι : Type) (_ : Fintype ι) (f : PiLp 2 (fun _ : ι => ℂ) → ℝ)
      (g : PiLp 2 (fun _ : ι => ℂ) → PiLp 2 (fun _ : ι => ℂ)),
      (∀ x, HasGradientAt f (g x) x) ∧ (∀ x y, ‖g x - g y‖ ≤ ‖x - y‖) ∧ IsClass μ 1 f g ∧ g 0 = 0 ∧
      ∃ a b : PiLp 2 (fun _ : ι => ℂ), ∃ δ : ℝ, 0 < δ ∧
        ∀ x₀ x₁, ‖x₀ - a‖ < δ → ‖x₁ - b‖ < δ →
        ∀ β γ C q : ℝ, 0 < q → q < 1 - 18 * μ → ∃ t, C * q ^ t < ‖hb g β γ x₀ x₁ t‖ := by
  classical
  have hdata : ∀ p : ℝ × ℝ, ∃ K : ℕ, ∃ z : ℂ, ∃ ε : ℝ, 0 < ε ∧ 2 ≤ K ∧ (p ∈ region μ →
      ∀ᶠ p' in 𝓝 p, p' ∈ region μ →
      ∀ P : ℂ → ℂ, (∀ x, P x ∈ poly K) → (∀ x, ∀ w ∈ poly K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) →
      ∀ x₀ x₁ : ℂ, ‖x₀ - z‖ < ε → ‖x₁ - z * om K‖ < ε →
      ∀ t, 1 ≤ ‖hb (fun x => μ • x + (1 - μ) • P x) p'.1 p'.2 x₀ x₁ t‖) := by
    intro p
    by_cases hp : p ∈ region μ
    · obtain ⟨K, z, ε, h2, h3, h4⟩ := local_failure h0 h1 hp
      exact ⟨K, z, ε, h2, h3, fun _ => h4⟩
    · exact ⟨2, 0, 1, one_pos, le_refl _, fun h => absurd h hp⟩
  choose K z ε hε hK hev using hdata
  have hPex : ∀ p, ∃ P : ℂ → ℂ, (∀ x, P x ∈ poly (K p)) ∧
      ∀ x, ∀ w ∈ poly (K p), ⟪x - P x, w - P x⟫_ℝ ≤ 0 := fun p => exists_P (by have := hK p; omega)
  choose P hP hPv using hPex
  -- finite subcover
  obtain ⟨S, hS, hcov⟩ := (region_compact h0).elim_nhds_subcover
    (fun p => if h : p ∈ region μ then {p' | p' ∈ region μ → ∀ x₀ x₁ : ℂ, ‖x₀ - z p‖ < ε p →
      ‖x₁ - z p * om (K p)‖ < ε p →
      ∀ t, 1 ≤ ‖hb (fun x => μ • x + (1 - μ) • P p x) p'.1 p'.2 x₀ x₁ t‖} else Set.univ) (by
      intro p hp
      beta_reduce
      rw [dif_pos hp]
      filter_upwards [hev p hp] with p' hp' hr
      exact hp' hr (P p) (hP p) (hPv p))
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ p ∈ S, δ ≤ ε p := by
    clear hcov hS
    induction S using Finset.induction_on with
    | empty => exact ⟨1 / 4, by norm_num, le_refl _, by simp⟩
    | insert p S _ ih =>
      obtain ⟨δ, h2, h3, h4⟩ := ih
      refine ⟨min δ (ε p), lt_min h2 (hε p), (min_le_left _ _).trans h3, ?_⟩
      intro p' hp'
      rcases Finset.mem_insert.1 hp' with rfl | h
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h4 p' h)
  let gi : Bool ⊕ {p // p ∈ S} → ℂ → ℂ := fun i => match i with
    | Sum.inl false => fun x => μ • x
    | Sum.inl true => fun x => (1 : ℝ) • x
    | Sum.inr p => fun x => μ • x + (1 - μ) • P p.1 x
  let fi : Bool ⊕ {p // p ∈ S} → ℂ → ℝ := fun i => match i with
    | Sum.inl false => fun x => μ / 2 * ‖x‖ ^ 2
    | Sum.inl true => fun x => 1 / 2 * ‖x‖ ^ 2
    | Sum.inr p => fun x => μ / 2 * ‖x‖ ^ 2 + (1 - μ) * (⟪x, P p.1 x⟫_ℝ - ‖P p.1 x‖ ^ 2 / 2)
  have hclass : ∀ i, IsClass μ 1 (fi i) (gi i) := by
    rintro ((_ | _) | p)
    · exact isClass_quad (le_refl μ) (by linarith)
    · exact isClass_quad (by linarith) (le_refl 1)
    · exact isClass_proj (hP p.1) (hPv p.1) h0.le (by linarith)
  have hclass' := isClass_dsum hclass
  have hPz : ∀ p, P p 0 = 0 := by
    intro p
    have hzero : (0 : ℂ) ∈ poly (K p) := by
      -- the centre is the average of the vertices
      have hK0 : K p ≠ 0 := by have := hK p; omega
      have hKpos : (0 : ℝ) < K p := by exact_mod_cast Nat.pos_of_ne_zero hK0
      have hsum : ∑ k ∈ Finset.range (K p), om (K p) ^ k = 0 := by
        have h1 : om (K p) ≠ 1 := om_ne_one (hK p)
        have h2 := geom_sum_mul (om (K p)) (K p)
        rw [om_pow_self hK0, sub_self] at h2
        exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 h1)
      have := (convex_convexHull ℝ ((fun k : ℕ => om (K p) ^ k) '' (Finset.range (K p) : Set ℕ))).sum_mem
        (t := Finset.range (K p)) (w := fun _ => (1 / (K p) : ℝ)) (z := fun k => om (K p) ^ k)
        (fun _ _ => by positivity) (by simp; field_simp) (fun k _ => om_mem hK0 k)
      rw [← Finset.smul_sum, hsum, smul_zero] at this
      exact this
    apply proj_unique (hP p 0) (hPv p 0) hzero
    intro w _; simp
  refine ⟨Bool ⊕ {p // p ∈ S}, inferInstance, fun x => ∑ i, fi i (x i), dsum gi,
    fun x => hclass'.hasGradientAt h0.le zero_le_one x,
    fun x y => by simpa using hclass'.lipschitz h0.le one_pos x y, hclass', ?_, ?_⟩
  · ext i
    rw [dsum_apply]
    rcases i with (_ | _) | p
    · simp [gi]
    · simp [gi]
    · simp [gi, hPz]
  let a : PiLp 2 (fun _ : Bool ⊕ {p // p ∈ S} => ℂ) := (WithLp.equiv 2 _).symm (fun i => match i with
    | Sum.inl _ => 0
    | Sum.inr p => z p.1)
  let b : PiLp 2 (fun _ : Bool ⊕ {p // p ∈ S} => ℂ) := (WithLp.equiv 2 _).symm (fun i => match i with
    | Sum.inl _ => 1
    | Sum.inr p => z p.1 * om (K p.1))
  refine ⟨a, b, δ, hδ0, ?_⟩
  intro x₀ x₁ hx₀ hx₁ β γ C q hq0 hq
  have hc0 : ∀ i, ‖x₀ i - a i‖ < δ := fun i => lt_of_le_of_lt (PiLp.norm_apply_le (x₀ - a) i) hx₀
  have hc1 : ∀ i, ‖x₁ i - b i‖ < δ := fun i => lt_of_le_of_lt (PiLp.norm_apply_le (x₁ - b) i) hx₁
  have hlift : ∀ i t, ‖hb (gi i) β γ (x₀ i) (x₁ i) t‖ ≤ ‖hb (dsum gi) β γ x₀ x₁ t‖ := by
    intro i t
    rw [← hb_dsum]; exact PiLp.norm_apply_le _ i
  by_cases hr : (β, γ) ∈ region μ
  · obtain ⟨p, hpS, hpU⟩ := Set.mem_iUnion₂.1 (hcov hr)
    rw [dif_pos (hS p hpS)] at hpU
    have h5 := hpU hr (x₀ (Sum.inr ⟨p, hpS⟩)) (x₁ (Sum.inr ⟨p, hpS⟩))
      (lt_of_lt_of_le (hc0 _) (hδ p hpS)) (lt_of_lt_of_le (hc1 _) (hδ p hpS))
    obtain ⟨t, ht⟩ := not_geo (a := 1) (c := C) (ρ := 1) one_pos hq0 (by linarith : q < 1)
    refine ⟨t, ?_⟩
    rw [one_pow, one_mul] at ht
    exact ht.trans_le ((h5 t).trans (hlift (Sum.inr ⟨p, hpS⟩) t))
  · have hs : ∀ c : Bool, 3 * ‖x₀ (Sum.inl c)‖ ≤ ‖x₁ (Sum.inl c)‖ ∧ x₁ (Sum.inl c) ≠ 0 := by
      intro c
      have h5 : ‖x₀ (Sum.inl c) - 0‖ < δ := hc0 (Sum.inl c)
      have h6 : ‖x₁ (Sum.inl c) - 1‖ < δ := hc1 (Sum.inl c)
      rw [sub_zero] at h5
      have h7 := norm_sub_norm_le (1 : ℂ) (x₁ (Sum.inl c))
      rw [norm_sub_rev, norm_one] at h7
      have h8 : 0 < ‖x₁ (Sum.inl c)‖ := by linarith
      exact ⟨by linarith, norm_pos_iff.1 h8⟩
    rcases outside_region h0 h1 hq0 hq hr (k := 3) (by linarith) (hs false).1 (hs false).2 (hs true).1 (hs true).2 C with
      ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t, ht.trans_le (hlift (Sum.inl false) t)⟩
    · exact ⟨t, ht.trans_le (hlift (Sum.inl true) t)⟩

end Tuning

#print axioms Tuning.one_function_defeats_every_tuning
