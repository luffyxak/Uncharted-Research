import AllCases
import DecayPiece
import Sum

/-! A lower bound at every iteration count, for one function, one start at rest, and all settings. -/

namespace Tuning
open InnerProductSpace

set_option maxHeartbeats 1000000 in
/-- **Every tuning of heavy ball is slow at every iteration count, on one function and from one start at rest.**
For every `0 < μ ≤ 1/1000` (so `κ = 1/μ ≥ 1000`) there are a finite-dimensional Euclidean space, a `μ`-strongly convex,
`1`-smooth function `f` with gradient `g` and minimiser `0`, and a point `a` with `‖a - 0‖ = 1`, such that for **all** real
momentum `β` and step `γ` and **every** `t`, the larger of `‖x_t‖`, `‖x_{t+1}‖` is at least `κ^(-22) (1 - 10/κ)^t`,
where `x` is heavy ball from `x₀ = x₁ = a`. -/
theorem all_time_obstruction {μ : ℝ} (h0 : 0 < μ) (hμ : μ ≤ 1 / 1000) :
    ∃ (ι : Type) (_ : Fintype ι) (f : PiLp 2 (fun _ : ι => V) → ℝ)
      (g : PiLp 2 (fun _ : ι => V) → PiLp 2 (fun _ : ι => V)) (a : PiLp 2 (fun _ : ι => V)),
      (∀ x, HasGradientAt f (g x) x) ∧ (∀ x y, ‖g x - g y‖ ≤ ‖x - y‖) ∧ IsClass μ 1 f g ∧ g 0 = 0 ∧ ‖a‖ = 1 ∧
        ∀ β γ : ℝ, ∀ t : ℕ, μ ^ 22 * (1 - 10 * μ) ^ t ≤ max ‖hb g β γ a a t‖ ‖hb g β γ a a (t + 1)‖ := by
  classical
  -- one piece per setting
  have hdata : ∀ p : ℝ × ℝ, ∃ (f : V → ℝ) (g : V → V) (a : V), IsClass μ 1 f g ∧ g 0 = 0 ∧ ‖a‖ = 1 ∧ (p ∈ region9 μ →
      ∀ p' : ℝ × ℝ, |p'.1 - p.1| ≤ μ ^ 14 → |p'.2 - p.2| ≤ μ ^ 14 → p' ∈ region9 μ → ∀ t, 1 ≤ t →
        μ ^ 7 * (1 - 8 * μ) ^ t ≤ ‖hb g p'.1 p'.2 a a t‖) := by
    intro p
    by_cases hp : p ∈ region9 μ
    · obtain ⟨f, g, a, h2, h3, h4, h5⟩ := decay_piece h0 hμ hp
      exact ⟨f, g, a, h2, h3, h4, fun _ => h5⟩
    · exact ⟨_, _, mk 1 0, isClass_quad (le_refl μ) (by linarith), by simp, by
        have h1 := norm_mk_le 1 0
        have h2 := PiLp.norm_apply_le (mk 1 0) true
        rw [mk_true] at h2
        simp at h1 h2
        linarith, fun h => absurd h hp⟩
  choose fp gp ap hcl hg0 ha1 hgrow using hdata
  -- the grid
  set δ : ℝ := μ ^ 14 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈5 / δ⌉₊ := ⟨_, rfl⟩
  have hn1 : 5 / δ ≤ n := by rw [hn]; exact Nat.le_ceil _
  have hn2 : (n : ℝ) < 5 / δ + 1 := by rw [hn]; exact Nat.ceil_lt_add_one (by positivity)
  have hcell : ∀ c : Fin (n + 1) × Fin (n + 1), ∃ p : ℝ × ℝ, ∀ p' : ℝ × ℝ, p' ∈ region9 μ →
      ⌊p'.1 / δ⌋₊ = (c.1 : ℕ) → ⌊p'.2 / δ⌋₊ = (c.2 : ℕ) →
      p ∈ region9 μ ∧ ⌊p.1 / δ⌋₊ = (c.1 : ℕ) ∧ ⌊p.2 / δ⌋₊ = (c.2 : ℕ) := by
    intro c
    by_cases h : ∃ p : ℝ × ℝ, p ∈ region9 μ ∧ ⌊p.1 / δ⌋₊ = (c.1 : ℕ) ∧ ⌊p.2 / δ⌋₊ = (c.2 : ℕ)
    · obtain ⟨p, hp⟩ := h
      exact ⟨p, fun _ _ _ _ => hp⟩
    · exact ⟨0, fun p' h1 h2 h3 => absurd ⟨p', h1, h2, h3⟩ h⟩
  choose rep hrep using hcell
  have hclose : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → ⌊x / δ⌋₊ = ⌊y / δ⌋₊ → |x - y| ≤ δ := by
    intro x y hx hy h
    have a1 := Nat.floor_le (div_nonneg hx hδ0.le)
    have a2 := Nat.floor_le (div_nonneg hy hδ0.le)
    have a3 := Nat.lt_floor_add_one (x / δ)
    have a4 := Nat.lt_floor_add_one (y / δ)
    rw [h] at a1 a3
    rw [le_div_iff₀ hδ0] at a1 a2
    rw [div_lt_iff₀ hδ0] at a3 a4
    rw [abs_le]; constructor <;> linarith
  -- weights
  set w : ℝ := 1 / (2 * (n + 1)) with hw
  have hw0 : 0 < w := by positivity
  have hw1 : δ / 12 ≤ w := by
    rw [hw, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 : δ * n ≤ 5 + δ := by
      have := mul_le_mul_of_nonneg_left hn2.le hδ0.le
      have e : δ * (5 / δ + 1) = 5 + δ := by field_simp
      linarith
    have h2 : δ ≤ 1 / 1000 := by
      calc δ = μ ^ 13 * μ := by rw [hδ]; ring
        _ ≤ 1 * μ := mul_le_mul_of_nonneg_right (pow_le_one₀ h0.le (by linarith)) h0.le
        _ ≤ _ := by linarith
    linarith
  clear_value δ w
  let e₀ : V := mk 1 0
  have he₀ : ‖e₀‖ = 1 := by
    have h1 := norm_mk_le 1 0
    have h2 := PiLp.norm_apply_le (mk 1 0) true
    rw [mk_true] at h2
    simp at h1 h2
    exact le_antisymm h1 h2
  let lam : Fin 3 → ℝ := ![μ, 16 * μ, 1]
  have hlam : ∀ i, μ ≤ lam i ∧ lam i ≤ 1 := by
    intro i
    fin_cases i
    · exact ⟨le_refl μ, by show μ ≤ 1; linarith⟩
    · exact ⟨by show μ ≤ 16 * μ; linarith, by show 16 * μ ≤ 1; linarith⟩
    · exact ⟨by show μ ≤ 1; linarith, le_refl 1⟩
  let I := Fin 3 ⊕ (Fin (n + 1) × Fin (n + 1))
  let gi : I → V → V := fun i => match i with
    | Sum.inl i => fun x => lam i • x
    | Sum.inr c => fun x => w • gp (rep c) (w⁻¹ • x)
  let fi : I → V → ℝ := fun i => match i with
    | Sum.inl i => fun x => lam i / 2 * ‖x‖ ^ 2
    | Sum.inr c => fun x => w ^ 2 * fp (rep c) (w⁻¹ • x)
  have hclass : ∀ i, IsClass μ 1 (fi i) (gi i) := by
    rintro (i | c)
    · exact isClass_quad (hlam i).1 (hlam i).2
    · exact isClass_scale hw0 (hcl (rep c))
  have hclass' := isClass_dsum hclass
  let a : PiLp 2 (fun _ : I => V) := (WithLp.equiv 2 _).symm (fun i => match i with
    | Sum.inl _ => (1 / 2 : ℝ) • e₀
    | Sum.inr c => w • ap (rep c))
  have hal : ∀ i : Fin 3, a (Sum.inl i) = (1 / 2 : ℝ) • e₀ := fun _ => rfl
  have har : ∀ c, a (Sum.inr c) = w • ap (rep c) := fun _ => rfl
  refine ⟨I, inferInstance, fun x => ∑ i, fi i (x i), dsum gi, a,
    fun x => hclass'.hasGradientAt h0.le zero_le_one x,
    fun x y => by simpa using hclass'.lipschitz h0.le one_pos x y, hclass', ?_, ?_, ?_⟩
  · ext i : 1
    rw [dsum_apply]
    rcases i with i | c
    · show lam i • ((0 : PiLp 2 (fun _ : I => V)) (Sum.inl i)) = 0
      rw [PiLp.zero_apply, smul_zero]
    · show w • gp (rep c) (w⁻¹ • ((0 : PiLp 2 (fun _ : I => V)) (Sum.inr c))) = 0
      rw [PiLp.zero_apply, smul_zero, hg0, smul_zero]
  · have h1 : ‖a‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
      simp only [hal, har, norm_smul, he₀, ha1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_prod, Real.norm_of_nonneg hw0.le]
      rw [hw]
      norm_num
      field_simp
      ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) two_ne_zero).1 h1
  intro β γ t
  have hlift : ∀ i t, ‖hb (gi i) β γ (a i) (a i) t‖ ≤ ‖hb (dsum gi) β γ a a t‖ := by
    intro i t
    rw [← hb_dsum]; exact PiLp.norm_apply_le _ i
  have hrate0 : 0 ≤ (1 - 10 * μ) ^ t := pow_nonneg (by linarith) t
  have hμ22 : μ ^ 22 ≤ 1 / 2 * μ ^ 2 := by
    calc μ ^ 22 = μ ^ 20 * μ ^ 2 := by ring
      _ ≤ 1 / 2 * μ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg μ)
        calc μ ^ 20 ≤ μ := pow_le_of_le_one h0.le (by linarith) (by norm_num)
          _ ≤ 1 / 2 := by linarith
  have hquad : ∀ i : Fin 3, ∀ s, (s = t ∨ s = t + 1) → μ ^ 2 * (1 - 10 * μ) ^ t ≤ |q β (γ * lam i) s| →
      μ ^ 22 * (1 - 10 * μ) ^ t ≤ max ‖hb (dsum gi) β γ a a t‖ ‖hb (dsum gi) β γ a a (t + 1)‖ := by
    intro i s hs hi
    have h1 : μ ^ 22 * (1 - 10 * μ) ^ t ≤ ‖hb (dsum gi) β γ a a s‖ := by
      refine le_trans ?_ (hlift (Sum.inl i) s)
      have e : hb (gi (Sum.inl i)) β γ (a (Sum.inl i)) (a (Sum.inl i)) s = q β (γ * lam i) s • ((1 / 2 : ℝ) • e₀) := by
        rw [hal]; exact hb_quad (lam i) β γ _ s
      rw [e, norm_smul, norm_smul, he₀, Real.norm_eq_abs, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have := mul_le_mul_of_nonneg_right hμ22 hrate0
      linarith
    rcases hs with rfl | rfl
    · exact h1.trans (le_max_left _ _)
    · exact h1.trans (le_max_right _ _)
  rcases all_cases h0 hμ β γ t with ⟨s, hs, h | h | h⟩ | hR
  · exact hquad 0 s hs h
  · exact hquad 1 s hs h
  · exact hquad 2 s hs h
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · refine hquad 0 0 (Or.inl rfl) ?_
    simp only [q, pow_zero, mul_one, abs_one]
    exact pow_le_one₀ h0.le (by linarith)
  -- the resonant region
  refine le_trans ?_ (le_max_left _ _)
  have hR8 := region8_facts h0 hμ (region9_sub h0 hμ hR)
  have hR9 := id hR
  obtain ⟨e1, e2, e3, e4⟩ := hR9
  simp only at e1 e2 e3 e4
  have hγ0 : 0 < γ := hR8.1
  have hβ1 : β ≤ 1 := e2.trans (pow_le_one₀ (by linarith) (by linarith))
  have hfl : ∀ x : ℝ, 0 ≤ x → x ≤ 5 → ⌊x / δ⌋₊ < n + 1 := by
    intro x hx hx5
    have h1 : x / δ ≤ 5 / δ := div_le_div_of_nonneg_right hx5 hδ0.le
    have h2 := Nat.floor_le_floor (h1.trans hn1)
    rw [Nat.floor_natCast] at h2
    omega
  let c : Fin (n + 1) × Fin (n + 1) := (⟨⌊β / δ⌋₊, hfl β e1 (by linarith)⟩, ⟨⌊γ / δ⌋₊, hfl γ hγ0.le (by linarith)⟩)
  obtain ⟨hp, hp1, hp2⟩ := hrep c (β, γ) hR rfl rfl
  have hp8 := region8_facts h0 hμ (region9_sub h0 hμ hp)
  have hcβ : |β - (rep c).1| ≤ δ := hclose e1 hp.1 hp1.symm
  have hcγ : |γ - (rep c).2| ≤ δ := hclose hγ0.le hp8.1.le hp2.symm
  have hg := hgrow (rep c) hp (β, γ) hcβ hcγ hR t ht1
  refine le_trans ?_ (hlift (Sum.inr c) t)
  have e : hb (gi (Sum.inr c)) β γ (a (Sum.inr c)) (a (Sum.inr c)) t = w • hb (gp (rep c)) β γ (ap (rep c)) (ap (rep c)) t := by
    rw [har]; exact hb_scale hw0.ne' _ β γ _ _ t
  rw [e, norm_smul, Real.norm_of_nonneg hw0.le]
  have h1 : δ / 12 * (μ ^ 7 * (1 - 8 * μ) ^ t) ≤ w * ‖hb (gp (rep c)) β γ (ap (rep c)) (ap (rep c)) t‖ :=
    mul_le_mul hw1 hg (mul_nonneg (by positivity) (pow_nonneg (by linarith) t)) hw0.le
  refine le_trans ?_ h1
  have h2 : (1 - 10 * μ) ^ t ≤ (1 - 8 * μ) ^ t := pow_le_pow_left₀ (by linarith) (by linarith) t
  have h3 : μ ^ 22 ≤ δ / 12 * μ ^ 7 := by
    have h4 : 0 < μ ^ 21 := by positivity
    have h5 := mul_le_mul_of_nonneg_right (by linarith : μ ≤ 1 / 12) h4.le
    rw [hδ]
    calc μ ^ 22 = μ * μ ^ 21 := by ring
      _ ≤ _ := h5
      _ = _ := by ring
  calc μ ^ 22 * (1 - 10 * μ) ^ t ≤ δ / 12 * μ ^ 7 * (1 - 8 * μ) ^ t := mul_le_mul h3 h2 hrate0 (by positivity)
    _ = _ := by ring

end Tuning

#print axioms Tuning.all_time_obstruction
