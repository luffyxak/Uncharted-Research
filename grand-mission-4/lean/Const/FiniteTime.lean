import Const.Cases
import Const.SpiralPiece
import Nes

/-! Constant accuracy. The Mission II construction with the quadratics re-weighted, so that the statement is about the objective gap:
one function, one start at rest, and every setting still has at least `1/64` of the starting gap at EVERY step up to `κ / (50000 log κ)`. -/

namespace Tuning.Const
open InnerProductSpace

lemma friction_small {γ μ x : ℝ} (hγ : 0 < γ) (h : 393216 * μ ≤ γ) (hx : x ^ 2 ≤ 96 * γ * μ) : x ≤ γ / 64 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have := mul_le_mul_of_nonneg_left h hγ.le
  linarith

set_option maxHeartbeats 1000000 in
/-- **Constant accuracy.** For every `0 < μ ≤ 1/1000` there are a finite sum of four-dimensional pieces, a function of the class and one start `a` at rest such that
for ALL real `β, γ` and EVERY single `t ≤ κ / (50000 log κ)` the gap is at least `1/64` of the starting gap, while Nesterov's method is below
`2 (1-√μ)^t` times the starting gap after `t` steps. (`hb … t` here has the start at `t = 0` and `t = 1`.) -/
theorem constant_accuracy {μ : ℝ} (h0 : 0 < μ) (hμ : μ ≤ 1 / 1000) :
    ∃ (ι : Type) (_ : Fintype ι) (f : PiLp 2 (fun _ : ι => V) → ℝ)
      (g : PiLp 2 (fun _ : ι => V) → PiLp 2 (fun _ : ι => V)) (a : PiLp 2 (fun _ : ι => V)),
      IsClass μ 1 f g ∧ f 0 = 0 ∧ g 0 = 0 ∧ (∀ x, 0 ≤ f x) ∧ 0 < f a ∧
        (∀ β γ : ℝ, ∀ t : ℕ, (t : ℝ) ≤ 1 / (50000 * μ * Real.log (1 / μ)) → 1 / 64 * f a ≤ f (hb g β γ a a t)) ∧
        ∀ t : ℕ, f (nes g ((1 - √μ) / (1 + √μ)) a t) ≤ 2 * (1 - √μ) ^ t * f a := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (1 / μ) := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]
    have h1 : 1000 ≤ 1 / μ := by rw [le_div_iff₀ h0]; linarith
    linarith [Real.exp_one_lt_d9]
  obtain ⟨H, hH⟩ : ∃ H : ℕ, 1 / (50000 * μ * L) ≤ H := exists_nat_ge _
  -- one piece per setting
  have hdata : ∀ p : ℝ × ℝ, ∃ (f : V → ℝ) (g : V → V) (a : V), IsClass μ 1 f g ∧ f 0 = 0 ∧ g 0 = 0 ∧ ‖a‖ = 1 ∧ (Reso μ L p →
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
      refine ⟨fun x => f x - f 0, g, a, ⟨fun x y => ?_, fun x y => ?_⟩, sub_self _, h3, h4, fun _ => h5⟩
      · have := h2.lower x y; linarith
      · have := h2.upper x y; linarith
    · exact ⟨_, _, mk 1 0, isClass_quad (le_refl μ) (by linarith), by simp, by simp, by
        have h1 := norm_mk_le 1 0
        have h2 := PiLp.norm_apply_le (mk 1 0) true
        rw [mk_true] at h2
        simp at h1 h2
        linarith, fun h => absurd h hp⟩
  choose fp gp ap hcl hf0 hg0 ha1 hgrow using hdata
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
    | Sum.inl i => √(1 / lam i) • e₀
    | Sum.inr c => w • ap (rep c))
  have hal : ∀ i : Fin 3, a (Sum.inl i) = √(1 / lam i) • e₀ := fun _ => rfl
  have har : ∀ c, a (Sum.inr c) = w • ap (rep c) := fun _ => rfl
  set F : PiLp 2 (fun _ : I => V) → ℝ := fun x => ∑ i, fi i (x i) with hF
  have fi0 : ∀ i, fi i 0 = 0 := by
    rintro (i | c)
    · show lam i / 2 * ‖(0 : V)‖ ^ 2 = 0; simp
    · show w ^ 2 * fp (rep c) (w⁻¹ • (0 : V)) = 0; rw [smul_zero, hf0, mul_zero]
  have gi0 : ∀ i, gi i 0 = 0 := by
    rintro (i | c)
    · show lam i • (0 : V) = 0; simp
    · show w • gp (rep c) (w⁻¹ • (0 : V)) = 0; rw [smul_zero, hg0, smul_zero]
  have F0 : F 0 = 0 := Finset.sum_eq_zero fun i _ => fi0 i
  have G0 : dsum gi 0 = 0 := by ext i : 1; exact gi0 i
  have low : ∀ i x, μ / 2 * ‖x‖ ^ 2 ≤ fi i x := by
    intro i x
    have := (hclass i).lower 0 x
    rwa [fi0, gi0, inner_zero_left, sub_zero, sub_zero, sub_zero] at this
  have fpos : ∀ i x, 0 ≤ fi i x := fun i x => le_trans (by positivity) (low i x)
  have hge : ∀ x i, fi i (x i) ≤ F x := fun x i => Finset.single_le_sum (f := fun i => fi i (x i)) (fun j _ => fpos j _) (Finset.mem_univ i)
  have qv : ∀ (i : Fin 3) (c : ℝ), fi (Sum.inl i) (c • a (Sum.inl i)) = c ^ 2 / 2 := by
    intro i c
    have hl : 0 < lam i := lt_of_lt_of_le h0 (hlam i).1
    show lam i / 2 * ‖c • a (Sum.inl i)‖ ^ 2 = _
    rw [hal, norm_smul, norm_smul, he₀, mul_one, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (by positivity)]
    field_simp; ring
  have qa0 : ∀ i : Fin 3, fi (Sum.inl i) (a (Sum.inl i)) = 1 / 2 := fun i => by have := qv i 1; rw [one_smul] at this; rw [this]; norm_num
  have Fa : F a ≤ 2 := by
    have h1 : ∀ c, fi (Sum.inr c) (a (Sum.inr c)) ≤ w ^ 2 / 2 := by
      intro c
      have := (hclass (Sum.inr c)).upper 0 (a (Sum.inr c))
      have e0 := fi0 (Sum.inr c)
      have e1 := gi0 (Sum.inr c)
      have e2 : ‖a (Sum.inr c) - 0‖ = w := by rw [sub_zero, har, norm_smul, ha1, Real.norm_of_nonneg hw0.le, mul_one]
      rw [e2, e1, inner_zero_left, e0] at this
      linarith
    have h2 : F a = ∑ i : Fin 3, fi (Sum.inl i) (a (Sum.inl i)) + ∑ c, fi (Sum.inr c) (a (Sum.inr c)) := Fintype.sum_sum_type _
    rw [h2]
    simp only [qa0]
    have h3 := Finset.sum_le_sum (s := Finset.univ) fun c (_ : c ∈ Finset.univ) => h1 c
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at h3
    have h4 : ((((n + 1) * (n + 1) : ℕ)) : ℝ) * (w ^ 2 / 2) = 1 / 8 := by rw [hw]; push_cast; field_simp; ring
    rw [h4] at h3
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num; linarith
  have Fpos : 0 < F a := lt_of_lt_of_le (by rw [qa0 0]; norm_num) (hge a (Sum.inl 0))
  refine ⟨I, inferInstance, F, dsum gi, a, hclass', F0, G0, fun x => Finset.sum_nonneg fun i _ => fpos i _, Fpos, ?_, ?_⟩
  swap
  · intro t
    have hs := Real.sq_sqrt h0.le
    have h1 := nes_rate (Real.sqrt_pos.2 h0) (Real.sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow]; linarith⟩) hs hclass' F0 a t
    have h2 := hclass'.lower 0 a
    have h2' : μ / 2 * ‖a‖ ^ 2 ≤ F a := by
      have h5 : F a - F 0 - ⟪dsum gi 0, a - 0⟫_ℝ = F a := by rw [F0, G0, inner_zero_left, sub_zero, sub_zero]
      rw [← h5]; rw [sub_zero] at h2 ⊢; exact h2
    refine h1.trans ?_
    have h3 : 0 ≤ (1 - √μ) ^ t := pow_nonneg (by linarith [(Real.sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow]; linarith⟩ : √μ ≤ 1)]) t
    have := mul_le_mul_of_nonneg_left (by linarith : F a + μ / 2 * ‖a‖ ^ 2 ≤ 2 * F a) h3
    linarith
  intro β γ t ht
  rw [← hL] at ht
  have goal2 : ∀ i, 1 / 32 ≤ fi i (hb (gi i) β γ (a i) (a i) t) → 1 / 64 * F a ≤ F (hb (dsum gi) β γ a a t) := by
    intro i hi
    have := hge (hb (dsum gi) β γ a a t) i
    rw [hb_dsum] at this
    linarith
  have hquad : ∀ i : Fin 3, 1 / 4 ≤ |q β (γ * lam i) t| → 1 / 64 * F a ≤ F (hb (dsum gi) β γ a a t) := by
    intro i hi
    apply goal2 (Sum.inl i)
    have e : hb (gi (Sum.inl i)) β γ (a (Sum.inl i)) (a (Sum.inl i)) t = q β (γ * lam i) t • a (Sum.inl i) := hb_quad (lam i) β γ _ t
    rw [e, qv, ← sq_abs]
    nlinarith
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
  apply goal2 (Sum.inr c)
  refine le_trans ?_ (low (Sum.inr c) _)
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
  have h2 : δ / 12 * (μ ^ 4 * (1 / μ ^ 12)) = 1 / (12 * μ) := by rw [hδ]; field_simp; ring
  rw [h2] at h1
  have h3 := pow_le_pow_left₀ (by positivity) h1 2
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ μ / 2)
  refine le_trans ?_ h4
  have h5 : μ / 2 * (1 / (12 * μ)) ^ 2 = 1 / (288 * μ) := by field_simp; ring
  rw [h5, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

end Tuning.Const
