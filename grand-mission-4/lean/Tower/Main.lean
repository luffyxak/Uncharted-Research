import Tower.Window
import Tower.Cases
import Scale
import Nes

/-! **Main theorem.** For every condition number `κ = 1/μ ≥ 10⁵` one function of `O(log κ)` variables and one start at rest
on which every real constant setting of heavy ball needs of order `κ log(1/ε)` steps, and Nesterov's method `√κ log(2/ε)`. -/

namespace Tuning
open InnerProductSpace

/-- a piece of the sum -/
structure PieceAt (μ : ℝ) (f : W3 → ℝ) (g : W3 → W3) (a : W3) : Prop where
  cls : IsClass μ 1 f g
  f0 : f 0 = 0
  g0 : g 0 = 0
  pos : ∀ x, 0 ≤ f x
  le1 : f a ≤ 1
  gt0 : 0 < f a

lemma quad_piece {μ l : ℝ} (h0 : 0 < μ) (h1 : μ ≤ l) (h2 : l ≤ 1) : ∃ f g a, PieceAt μ f g a ∧
    ∀ β γ n, f (hb g β γ a a n) = q β (γ * l) n ^ 2 := by
  have l0 : 0 < l := by linarith
  have key : ∀ c : ℝ, l / 2 * ‖c • (pt 0 (Real.sqrt (2 / l)))‖ ^ 2 = c ^ 2 := by
    intro c
    rw [normsq_W3]
    simp only [WithLp.smul_fst, WithLp.smul_snd, pt_fst, pt_snd, smul_zero, norm_zero, smul_eq_mul]
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
  refine ⟨fun x => l / 2 * ‖x‖ ^ 2, fun x => l • x, pt 0 (Real.sqrt (2 / l)), ⟨isClass_quad h1 h2, by simp, by simp, fun x => by positivity, ?_, ?_⟩, ?_⟩
  · have := key 1; rw [one_smul] at this; try simp only
    rw [this]; norm_num
  · have := key 1; rw [one_smul] at this; try simp only
    rw [this]; norm_num
  · intro β γ n
    simp only
    rw [hb_quad, key]

lemma tower_block {μ : ℝ} (h0 : 0 < μ) (hμ : μ ≤ 1 / 100000) {K : ℕ} (hK : 4 ≤ K) : ∃ f g a, PieceAt μ f g a ∧
    ∀ β γ : ℝ, 0 ≤ β → 399 * μ ≤ 1 - β → 100 * (1 - β) ≤ γ → 7 / 5 ≤ γ * (1 - μ) * RR K → γ * (1 - μ) * RR K ≤ 63 / 20 →
        ∀ t, 2 ≤ t → 100000000000 * μ ^ 5 ≤ f (hb g β γ a a (t + 1)) := by
  obtain ⟨f, g, x₀, hc, f0, g0, fp, xne, fs, hf⟩ := tower_piece h0 hμ hK
  have R1 := (RR_facts hK).2.2.1
  obtain ⟨R, hR⟩ : ∃ R, R = RR K := ⟨_, rfl⟩
  rw [← hR] at fs hf R1 ⊢
  have R0 : 0 < R := by linarith
  -- the start is not the minimiser
  have hx : 0 < f x₀ := by
    have := hc.lower 0 x₀
    rw [f0, g0, inner_zero_left, sub_zero, sub_zero, sub_zero] at this
    have h3 : 0 < ‖x₀‖ := norm_pos_iff.2 xne
    have h4 : 0 < μ / 2 * ‖x₀‖ ^ 2 := by positivity
    linarith
  set w : ℝ := Real.sqrt (μ / (21000 * R ^ 4)) with hw
  have hq0 : 0 < μ / (21000 * R ^ 4) := by positivity
  have w0 : 0 < w := Real.sqrt_pos.2 hq0
  have w2 : w ^ 2 = μ / (21000 * R ^ 4) := Real.sq_sqrt hq0.le
  refine ⟨fun x => w ^ 2 * f (w⁻¹ • x), fun x => w • g (w⁻¹ • x), w • x₀, ⟨isClass_scale w0 hc, by simp [f0], by simp [g0], fun x => mul_nonneg (sq_nonneg _) (fp _), ?_, ?_⟩, ?_⟩
  · try simp only
    rw [inv_smul_smul₀ w0.ne', w2]
    calc _ ≤ μ / (21000 * R ^ 4) * (21000 * R ^ 4 / μ) := mul_le_mul_of_nonneg_left fs hq0.le
      _ = 1 := by field_simp
  · try simp only
    rw [inv_smul_smul₀ w0.ne']; positivity
  · intro β γ h1 h2 h3 h4 h5 t ht
    simp only
    rw [hb_scale w0.ne', inv_smul_smul₀ w0.ne', w2]
    have h6 := hf β γ h1 h2 h3 h4 h5 t ht
    have hRμ : R * μ ≤ 1 / 12600 := by
      have k1 : 39900 * μ * (1 - μ) * R ≤ γ * (1 - μ) * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) R0.le
      have k2 : 39800 * (R * μ) ≤ 39900 * μ * (1 - μ) * R := by
        have : 39900 * μ * (1 - μ) * R = 39900 * (1 - μ) * (R * μ) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hR4 : (R * μ) ^ 4 ≤ (1 / 12600) ^ 4 := pow_le_pow_left₀ (by positivity) hRμ 4
    have h7 : 100000000000 * μ ^ 5 ≤ μ / (21000 * R ^ 4) * (1 / 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have e : 100000000000 * μ ^ 5 * (21000 * R ^ 4) = 100000000000 * 21000 * μ * (R * μ) ^ 4 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hR4 (by positivity : 0 ≤ 100000000000 * 21000 * μ)
      refine this.trans ?_
      nlinarith
    exact h7.trans (mul_le_mul_of_nonneg_left h6 hq0.le)

/-- number of three-dimensional pieces -/
def pieces (m : ℕ) : ℕ := 6 * m + 11

set_option maxHeartbeats 1000000 in
/-- **Main theorem, energy form.** `x (t+1)` below is the iterate after `t` steps; the start is `x₀` at rest. -/
theorem universal {μ : ℝ} (h0 : 0 < μ) (hμ : μ ≤ 1 / 100000) {m : ℕ} (hm : 1 ≤ 2 ^ m * μ) (hm2 : 2 ^ m * μ ≤ 2) :
    ∃ (f : PiLp 2 (fun _ : Fin (pieces m) => W3) → ℝ) (g : PiLp 2 (fun _ : Fin (pieces m) => W3) → PiLp 2 (fun _ : Fin (pieces m) => W3))
      (x₀ : PiLp 2 (fun _ : Fin (pieces m) => W3)),
      IsClass μ 1 f g ∧ f 0 = 0 ∧ g 0 = 0 ∧ (∀ x, 0 ≤ f x) ∧ 0 < f x₀ ∧
      (∀ (β γ : ℝ) (t : ℕ), ((t + 1 : ℕ) : ℝ) * μ ^ 2 ≤ 1 → μ ^ 6 * (1 - 200 * μ) ^ (2 * t) * f x₀ ≤ f (hb g β γ x₀ x₀ (t + 1))) ∧
      ∀ t : ℕ, f (nes g ((1 - √μ) / (1 + √μ)) x₀ t) ≤ 2 * (1 - √μ) ^ t * f x₀ := by
  have hp : ∀ i : Fin (pieces m), ∃ (f : W3 → ℝ) (g : W3 → W3) (a : W3), PieceAt μ f g a ∧
      ((i : ℕ) < 4 * m + 10 → ∀ β γ n, f (hb g β γ a a n) = q β (γ * curv μ i) n ^ 2) ∧
      (4 * m + 10 ≤ (i : ℕ) → ∀ β γ : ℝ, 0 ≤ β → 399 * μ ≤ 1 - β → 100 * (1 - β) ≤ γ → 7 / 5 ≤ γ * (1 - μ) * RR (Ks (i - (4 * m + 10))) →
        γ * (1 - μ) * RR (Ks (i - (4 * m + 10))) ≤ 63 / 20 → ∀ t, 2 ≤ t → 100000000000 * μ ^ 5 ≤ f (hb g β γ a a (t + 1))) := by
    intro i
    rcases lt_or_ge (i : ℕ) (4 * m + 10) with h | h
    · obtain ⟨f, g, a, h1, h2⟩ := quad_piece h0 (curv_mem h0 hμ i).1 (curv_mem h0 hμ i).2
      exact ⟨f, g, a, h1, fun _ => h2, fun hh => absurd hh (by omega)⟩
    · obtain ⟨f, g, a, h1, h2⟩ := tower_block h0 hμ (Ks_ge (i - (4 * m + 10)))
      exact ⟨f, g, a, h1, fun hh => absurd hh (by omega), fun _ => h2⟩
  choose f g a P hq hb' using hp
  set F : PiLp 2 (fun _ : Fin (pieces m) => W3) → ℝ := fun x => ∑ i, f i (x i) with hF
  set x₀ : PiLp 2 (fun _ : Fin (pieces m) => W3) := (WithLp.equiv 2 (Fin (pieces m) → W3)).symm a with hx₀
  have hx₀i : ∀ i, x₀ i = a i := fun _ => rfl
  have hcl : IsClass μ 1 F (dsum g) := isClass_dsum fun i => (P i).cls
  have F0 : F 0 = 0 := Finset.sum_eq_zero fun i _ => (P i).f0
  have G0 : dsum g 0 = 0 := by ext i; exact (P i).g0
  have hge : ∀ x i, f i (x i) ≤ F x := fun x i => Finset.single_le_sum (f := fun i => f i (x i)) (fun j _ => (P j).pos _) (Finset.mem_univ i)
  have hle : F x₀ ≤ pieces m := by
    calc F x₀ ≤ ∑ _i : Fin (pieces m), (1 : ℝ) := Finset.sum_le_sum fun i _ => (P i).le1
      _ = pieces m := by simp
  have zero_lt : 0 < pieces m := by unfold pieces; omega
  have hpos : 0 < F x₀ := lt_of_lt_of_le (P ⟨0, zero_lt⟩).gt0 (hge x₀ ⟨0, zero_lt⟩)
  -- the number of pieces is small against `κ`
  have hN : (pieces m : ℝ) * μ ≤ 1 := by
    have m8 : 8 ≤ m := by
      refine le_of_not_lt fun hh => ?_
      have h1 : (2 : ℝ) ^ m ≤ 2 ^ 7 := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 := mul_le_mul h1 hμ h0.le (by norm_num)
      norm_num at h2; linarith
    have h1 : ∀ n : ℕ, 8 ≤ n → 2 * (6 * n + 11) ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n _ ih => rw [pow_succ]; omega
    have h2 : 2 * (pieces m : ℝ) ≤ 2 ^ m := by unfold pieces; exact_mod_cast h1 m m8
    have := mul_le_mul_of_nonneg_right h2 h0.le
    linarith
  have hN0 : (0 : ℝ) < pieces m := by exact_mod_cast zero_lt
  have r0 : 0 < 1 - 200 * μ := by linarith
  refine ⟨F, dsum g, x₀, hcl, F0, G0, fun x => Finset.sum_nonneg fun i _ => (P i).pos _, hpos, ?_, ?_⟩
  · intro β γ t ht
    have P0 : 0 < (1 - 200 * μ) ^ (2 * t) := pow_pos r0 _
    have P1 : (1 - 200 * μ) ^ (2 * t) ≤ 1 := pow_le_one₀ r0.le (by linarith)
    have μ5 : 0 < μ ^ 5 := by positivity
    have lhs : μ ^ 6 * (1 - 200 * μ) ^ (2 * t) * F x₀ ≤ μ ^ 5 * (1 - 200 * μ) ^ (2 * t) := by
      have h1 : μ * F x₀ ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hle h0.le
        linarith
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ μ ^ 5 * (1 - 200 * μ) ^ (2 * t))
      linarith
    refine lhs.trans ?_
    have small : μ ^ 5 ≤ 1 / 32 := by
      have := pow_le_pow_left₀ h0.le hμ 5
      refine this.trans (by norm_num)
    have run : ∀ i n, hb (dsum g) β γ x₀ x₀ n i = hb (g i) β γ (a i) (a i) n := fun i n => hb_dsum g β γ x₀ x₀ i n
    have hJ : 18 * ((t : ℝ) + 1 / 2) ^ 2 ≤ 2 ^ (4 * m + 5) := by
      have h1 : (t : ℝ) + 1 ≤ (2 ^ m) ^ 2 := by
        have h2 : 1 ≤ (2 ^ m * μ) ^ 2 := one_le_pow₀ hm
        push_cast at ht
        have h3 : ((t : ℝ) + 1) * μ ^ 2 ≤ (2 ^ m) ^ 2 * μ ^ 2 := by rw [← mul_pow]; linarith
        exact le_of_mul_le_mul_right h3 (by positivity)
      have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have h4 : ((t : ℝ) + 1 / 2) ^ 2 ≤ ((2 ^ m) ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h5 : (2 : ℝ) ^ (4 * m + 5) = 32 * ((2 ^ m) ^ 2) ^ 2 := by rw [pow_add, ← pow_mul, ← pow_mul]; ring_nf
      rw [h5]
      have : 0 ≤ (((2 : ℝ) ^ m) ^ 2) ^ 2 := by positivity
      linarith
    rcases tower_cases h0 hμ β γ ht hJ with ⟨i, hi, h1⟩ | ⟨b0, b1, b2, b3⟩
    · have hi' : i < pieces m := by unfold pieces; omega
      refine le_trans ?_ (hge _ ⟨i, hi'⟩)
      rw [run, hq ⟨i, hi'⟩ (by simp only; omega)]
      refine le_trans ?_ h1
      exact mul_le_mul_of_nonneg_right small P0.le
    · rcases lt_or_ge t 2 with h2 | h2
      · refine le_trans ?_ (hge _ ⟨0, zero_lt⟩)
        rw [run, hq ⟨0, zero_lt⟩ (by simp only; omega)]
        have c0 : curv μ 0 = μ := by simp [curv]
        simp only [c0]
        have small2 : μ ^ 5 * (1 - 200 * μ) ^ (2 * t) ≤ 1 / 4 := by
          have := mul_le_mul small P1 P0.le (by norm_num)
          linarith
        refine small2.trans ?_
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · simp [q]; norm_num
        · rw [show 1 + 1 = 0 + 2 from rfl, q_two]; simp only [q]
          have : γ * μ ≤ 4 * μ := mul_le_mul_of_nonneg_right b3 h0.le
          have h3 : 1 / 2 ≤ (1 + β - γ * μ) * 1 - β * 1 := by linarith
          nlinarith
      · obtain ⟨j, hj, w1, w2⟩ := window h0 hμ (by linarith : 39900 * μ ≤ γ) b3 hm
        have hi' : 4 * m + 10 + j < pieces m := by unfold pieces; omega
        refine le_trans ?_ (hge _ ⟨4 * m + 10 + j, hi'⟩)
        rw [run]
        have e : 4 * m + 10 + j - (4 * m + 10) = j := by omega
        refine le_trans ?_ (hb' ⟨4 * m + 10 + j, hi'⟩ (by simp only; omega) β γ b0 b1 b2 (by simp only [e]; exact w1) (by simp only [e]; exact w2) t h2)
        have := mul_le_mul_of_nonneg_left P1 μ5.le
        linarith
  · intro t
    have hs := Real.sq_sqrt h0.le
    have h1 := nes_rate (Real.sqrt_pos.2 h0) (Real.sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow]; linarith⟩) hs hcl F0 x₀ t
    have h2 := hcl.lower 0 x₀
    rw [F0, G0, inner_zero_left, sub_zero, sub_zero, sub_zero] at h2
    refine h1.trans ?_
    have h3 : 0 ≤ (1 - √μ) ^ t := pow_nonneg (by linarith [(Real.sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow]; linarith⟩ : √μ ≤ 1)]) t
    have := mul_le_mul_of_nonneg_left (by linarith : F x₀ + μ / 2 * ‖x₀‖ ^ 2 ≤ 2 * F x₀) h3
    linarith

/-- the space has `3 (6 m + 11)` real dimensions, `m = ⌈log₂ κ⌉` -/
theorem universal_dim (m : ℕ) : Module.finrank ℝ (PiLp 2 (fun _ : Fin (pieces m) => W3)) = 18 * m + 33 := by
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (Fin (pieces m) → W3)), Module.finrank_pi_fintype]
  simp only [finrank_W3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pieces]; ring

end Tuning
