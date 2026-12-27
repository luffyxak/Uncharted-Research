import Cases
import SpiralPiece
import Sum

/-! Main theorem: a finite-time obstruction for heavy ball that holds for one function, one start at rest, and all settings. -/

namespace Tuning
open InnerProductSpace

lemma friction_small {γ μ x : ℝ} (hγ : 0 < γ) (h : 393216 * μ ≤ γ) (hx : x ^ 2 ≤ 96 * γ * μ) : x ≤ γ / 64 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have := mul_le_mul_of_nonneg_left h hγ.le
  linarith

set_option maxHeartbeats 1000000 in
/-- **Every tuning of heavy ball is slow in finite time, on one function and from one start at rest.**
For every `0 < μ ≤ 1/1000` (so `κ = 1/μ ≥ 1000`) there are a finite-dimensional Euclidean space, a `μ`-strongly convex,
`1`-smooth function `f` with gradient `g` and minimiser `0`, and a point `a` with `‖a - 0‖ = 1`, such that for **all** real
momentum `β` and step `γ`, **every** heavy-ball iterate `x_t` from `x₀ = x₁ = a` with `t ≤ κ / (50000 log κ)` satisfies `‖x_t‖ ≥ 1/8`. -/
theorem finite_time_obstruction {μ : ℝ} (h0 : 0 < μ) (hμ : μ ≤ 1 / 1000) :
    ∃ (ι : Type) (_ : Fintype ι) (f : PiLp 2 (fun _ : ι => V) → ℝ)
      (g : PiLp 2 (fun _ : ι => V) → PiLp 2 (fun _ : ι => V)) (a : PiLp 2 (fun _ : ι => V)),
      (∀ x, HasGradientAt f (g x) x) ∧ (∀ x y, ‖g x - g y‖ ≤ ‖x - y‖) ∧ IsClass μ 1 f g ∧ g 0 = 0 ∧ ‖a‖ = 1 ∧
        ∀ β γ : ℝ, ∀ t : ℕ, (t : ℝ) ≤ 1 / (50000 * μ * Real.log (1 / μ)) → 1 / 8 ≤ ‖hb g β γ a a t‖ := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (1 / μ) := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]
    have h1 : 1000 ≤ 1 / μ := by rw [le_div_iff₀ h0]; linarith
    linarith [Real.exp_one_lt_d9]
  obtain ⟨H, hH⟩ : ∃ H : ℕ, 1 / (50000 * μ * L) ≤ H := exists_nat_ge _
  -- one piece per setting
  have hdata : ∀ p : ℝ × ℝ, ∃ (f : V → ℝ) (g : V → V) (a : V), IsClass μ 1 f g ∧ g 0 = 0 ∧ ‖a‖ = 1 ∧ (Reso μ L p →
      ∀ β γ : ℝ, |β - p.1| ≤ μ ^ 7 → |γ - p.2| ≤ μ ^ 7 → ∀ t, 1 ≤ t → t ≤ H →
        μ ^ 4 * (1 + p.2 / 32) ^ t ≤ ‖hb g β γ a a t‖) := by
    intro p
    by_cases hp : Reso μ L p
    · obtain ⟨β₀, γ₀⟩ := p
      obtain ⟨e1, e2, e3, e4⟩ := hp
      simp only at e1 e2 e3 e4
      have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
      have hLμ : 1 * μ ≤ L ^ 2 * μ := mul_le_mul_of_nonneg_right hL2 h0.le
      have hγ0 : 0 < γ₀ := by linarith
      have hβ2 : β₀ ≤ 1 + γ₀ / 64 := by
        rcases e4 with h | h
        · linarith
        · linarith [friction_small hγ0 (by linarith) h]
      obtain ⟨f, g, a, h2, h3, h4, h5⟩ := spiral_piece (μ := μ) (β₀ := β₀) (γ₀ := γ₀) (L := L) h0 hμ hL hL1
        (by linarith) (by linarith) (by linarith) e3 hβ2 e4 H
      exact ⟨f, g, a, h2, h3, h4, fun _ => h5⟩
    · exact ⟨_, _, mk 1 0, isClass_quad (le_refl μ) (by linarith), by simp, by
        have h1 := norm_mk_le 1 0
        have h2 := PiLp.norm_apply_le (mk 1 0) true
        rw [mk_true] at h2
        simp at h1 h2
        linarith, fun h => absurd h hp⟩
  choose fp gp ap hcl hg0 ha1 hgrow using hdata
  -- the grid
  set δ : ℝ := μ ^ 7 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈5 / δ⌉₊ := ⟨_, rfl⟩
  have hn1 : 5 / δ ≤ n := by rw [hn]; exact Nat.le_ceil _
  have hn2 : (n : ℝ) < 5 / δ + 1 := by rw [hn]; exact Nat.ceil_lt_add_one (by positivity)
  have hcell : ∀ c : Fin (n + 1) × Fin (n + 1), ∃ p : ℝ × ℝ, ∀ p' : ℝ × ℝ, Reso μ L p' →
      ⌊p'.1 / δ⌋₊ = (c.1 : ℕ) → ⌊p'.2 / δ⌋₊ = (c.2 : ℕ) →
      Reso μ L p ∧ ⌊p.1 / δ⌋₊ = (c.1 : ℕ) ∧ ⌊p.2 / δ⌋₊ = (c.2 : ℕ) := by
    intro c
    by_cases h : ∃ p : ℝ × ℝ, Reso μ L p ∧ ⌊p.1 / δ⌋₊ = (c.1 : ℕ) ∧ ⌊p.2 / δ⌋₊ = (c.2 : ℕ)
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
      calc δ = μ ^ 6 * μ := by rw [hδ]; ring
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
  intro β γ t ht
  rw [← hL] at ht
  have hlift : ∀ i, ‖hb (gi i) β γ (a i) (a i) t‖ ≤ ‖hb (dsum gi) β γ a a t‖ := by
    intro i
    rw [← hb_dsum]; exact PiLp.norm_apply_le _ i
  have hquad : ∀ i : Fin 3, 1 / 4 ≤ |q β (γ * lam i) t| → 1 / 8 ≤ ‖hb (dsum gi) β γ a a t‖ := by
    intro i hi
    refine le_trans ?_ (hlift (Sum.inl i))
    have e : hb (gi (Sum.inl i)) β γ (a (Sum.inl i)) (a (Sum.inl i)) t = q β (γ * lam i) t • ((1 / 2 : ℝ) • e₀) := by
      rw [hal]; exact hb_quad (lam i) β γ _ t
    rw [e, norm_smul, norm_smul, he₀, Real.norm_eq_abs, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · exact hquad 0 (by simp [q]; norm_num)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast htpos
  have hden : 0 < 50000 * μ * L := by positivity
  have ht' : t * (50000 * μ * L) ≤ 1 := by rwa [le_div_iff₀ hden] at ht
  have hμ2 : μ ≤ 1 / 50000 := by
    have a1 := mul_le_mul_of_nonneg_left hL1 (by linarith : 0 ≤ 50000 * μ)
    have a2 := mul_le_mul_of_nonneg_right ht1 hden.le
    linarith
  rcases setting_cases h0 hμ2 hL1 β γ ht' with h | h | h | ⟨hR, htγ⟩
  · exact hquad 0 h
  · exact hquad 1 h
  · exact hquad 2 h
  -- the resonant region
  obtain ⟨e1, e2, e3, e4⟩ := id hR
  simp only at e1 e2 e3 e4
  have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) e1
  have hγ42 : γ ≤ 4.2 ∧ β ≤ 2 ∧ 0 ≤ β := by
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have hLμ : 1 * μ ≤ L ^ 2 * μ := mul_le_mul_of_nonneg_right hL2 h0.le
    have hβ2 : β ≤ 1 + γ / 64 := by
      rcases e4 with h | h
      · linarith
      · linarith [friction_small hγ0 (by linarith) h]
    refine ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨hγ1, hβ2, hβ0⟩ := hγ42
  have hfl : ∀ x : ℝ, 0 ≤ x → x ≤ 5 → ⌊x / δ⌋₊ < n + 1 := by
    intro x hx hx5
    have h1 : x / δ ≤ 5 / δ := div_le_div_of_nonneg_right hx5 hδ0.le
    have h2 := Nat.floor_le_floor (h1.trans hn1)
    rw [Nat.floor_natCast] at h2
    omega
  let c : Fin (n + 1) × Fin (n + 1) := (⟨⌊β / δ⌋₊, hfl β hβ0 (by linarith)⟩, ⟨⌊γ / δ⌋₊, hfl γ hγ0.le (by linarith)⟩)
  obtain ⟨hp, hp1, hp2⟩ := hrep c (β, γ) hR rfl rfl
  obtain ⟨d1, d2, d3, d4⟩ := id hp
  have hp20 : 0 < (rep c).2 := lt_of_lt_of_le (by positivity) d1
  have hp242 : (rep c).2 ≤ 4.2 ∧ 0 ≤ (rep c).1 := by
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have hLμ : 1 * μ ≤ L ^ 2 * μ := mul_le_mul_of_nonneg_right hL2 h0.le
    have hβ2 : (rep c).1 ≤ 1 + (rep c).2 / 64 := by
      rcases d4 with h | h
      · linarith
      · linarith [friction_small hp20 (by linarith) h]
    exact ⟨by linarith, by linarith⟩
  have hcβ : |β - (rep c).1| ≤ δ := hclose hβ0 hp242.2 hp1.symm
  have hcγ : |γ - (rep c).2| ≤ δ := hclose hγ0.le hp20.le hp2.symm
  have htH : t ≤ H := by exact_mod_cast ht.trans hH
  have hg := hgrow (rep c) hp β γ hcβ hcγ t htpos htH
  refine le_trans ?_ (hlift (Sum.inr c))
  have e : hb (gi (Sum.inr c)) β γ (a (Sum.inr c)) (a (Sum.inr c)) t = w • hb (gp (rep c)) β γ (ap (rep c)) (ap (rep c)) t := by
    rw [har]; exact hb_scale hw0.ne' _ β γ _ _ t
  rw [e, norm_smul, Real.norm_of_nonneg hw0.le]
  -- the growth beats the weight
  have hexp : 1 / μ ^ 12 ≤ (1 + (rep c).2 / 32) ^ t := by
    refine le_trans ?_ (pow_ge_exp hp20 hp242.1 t)
    have h1 : 1 / μ ^ 12 = Real.exp (12 * L) := by
      rw [hL, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity), one_div_pow]
    rw [h1, Real.exp_le_exp]
    have h2 := (abs_le.1 hcγ).2
    have h3 : t * δ ≤ 1 := by
      have h4 : t * μ ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hL1 (by positivity : 0 ≤ t * μ)
        linarith
      have h5 : δ ≤ μ := by
        calc δ = μ ^ 6 * μ := by rw [hδ]; ring
          _ ≤ 1 * μ := mul_le_mul_of_nonneg_right (pow_le_one₀ h0.le (by linarith)) h0.le
          _ = μ := one_mul μ
      linarith [mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ t)]
    have h6 : t * (γ - δ) ≤ t * (rep c).2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h1 : δ / 12 * (μ ^ 4 * (1 / μ ^ 12)) ≤ w * ‖hb (gp (rep c)) β γ (ap (rep c)) (ap (rep c)) t‖ :=
    mul_le_mul hw1 ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans hg) (by positivity) hw0.le
  refine le_trans ?_ h1
  have h2 : δ / 12 * (μ ^ 4 * (1 / μ ^ 12)) = 1 / (12 * μ) := by rw [hδ]; field_simp; ring
  rw [h2, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

end Tuning

#print axioms Tuning.finite_time_obstruction
