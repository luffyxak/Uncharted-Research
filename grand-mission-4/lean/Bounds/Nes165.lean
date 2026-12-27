import Bounds.BlocksN
import Main

/-! Nesterov's method on the Mission III function, after 165 steps instead of 180. The five quadratics are run exactly in `ℤ[√10]`. -/

namespace Tuning
open InnerProductSpace Cert

/-- Exact recursion, `c = 4000 l`, scale `999 · 4000` per step: `x_t · 3996000^t = a_t + b_t √10`. The pair holds steps `t` and `t+1`. -/
def zr (c : ℤ) : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 0), (999 * (4000 - c), 0))
  | t + 1 =>
    let p := zr c t
    let u := p.1
    let v := p.2
    -- (4000-c) [ (2000 - 20 √10) v - 3996000 (1001 - 20 √10) u ]
    (v, ((4000 - c) * ((2000 * v.1 - 200 * v.2) - 3996000 * (1001 * u.1 - 200 * u.2)), (4000 - c) * ((2000 * v.2 - 20 * v.1) - 3996000 * (1001 * u.2 - 20 * u.1))))

lemma zr_spec {α : ℝ} (hα : α = √10 / 100) (c : ℤ) (t : ℕ) :
    nes (fun x : ℝ => (c / 4000 : ℝ) * x) ((1 - α) / (1 + α)) 1 t * 3996000 ^ t = (zr c t).1.1 + (zr c t).1.2 * √10 ∧
      nes (fun x : ℝ => (c / 4000 : ℝ) * x) ((1 - α) / (1 + α)) 1 (t + 1) * 3996000 ^ (t + 1) = (zr c t).2.1 + (zr c t).2.2 * √10 := by
  have s2 : √10 * √10 = (10 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have s0 : 0 ≤ √(10 : ℝ) := Real.sqrt_nonneg _
  have hβ : (1 - α) / (1 + α) = (1001 - 20 * √10) / 999 := by
    rw [hα, div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (1 / 5 : ℝ) * s2
  rw [hβ]
  induction t with
  | zero => constructor <;> simp [zr, nes]; ring
  | succ t ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨h1, h2⟩ := ih
    simp only [zr, nes, smul_eq_mul]
    push_cast
    set u := nes (fun x : ℝ => (c / 4000 : ℝ) * x) ((1001 - 20 * √10) / 999) 1 t
    set v := nes (fun x : ℝ => (c / 4000 : ℝ) * x) ((1001 - 20 * √10) / 999) 1 (t + 1)
    rw [show v + (1001 - 20 * √10) / 999 * (v - u) - (c : ℝ) / 4000 * (v + (1001 - 20 * √10) / 999 * (v - u)) =
      (4000 - c) / 3996000 * ((2000 - 20 * √10) * v - (1001 - 20 * √10) * u) by ring]
    rw [show (4000 - (c : ℝ)) / 3996000 * ((2000 - 20 * √10) * v - (1001 - 20 * √10) * u) * 3996000 ^ (t + 1 + 1) =
      (4000 - c) * ((2000 - 20 * √10) * (v * 3996000 ^ (t + 1)) - 3996000 * (1001 - 20 * √10) * (u * 3996000 ^ t)) by ring]
    rw [h1, h2]
    linear_combination (4000 - (c : ℝ)) * (-20 * ((zr c t).2.2 : ℝ) + 3996000 * 20 * ((zr c t).1.2 : ℝ)) * s2

/-- rational enclosure of `√10` -/
lemma sqrt10 : (316227766016837933199 : ℝ) / 10 ^ 20 ≤ √10 ∧ √10 ≤ 316227766016837933200 / 10 ^ 20 := by
  constructor
  · apply Real.le_sqrt_of_sq_le; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

def zcheck (c : ℤ) (m : ℤ) : Bool :=
  let p := (zr c 165).1
  let a := p.1 * 10 ^ 20 + p.2 * 316227766016837933199
  let b := p.1 * 10 ^ 20 + p.2 * 316227766016837933200
  let M := m * 3996000 ^ 165
  decide (-M ≤ a * 10 ^ 6 ∧ -M ≤ b * 10 ^ 6 ∧ a * 10 ^ 6 ≤ M ∧ b * 10 ^ 6 ≤ M)

lemma z_bound {α : ℝ} (hα : α = √10 / 100) {c m : ℤ} (h : zcheck c m = true) :
    |nes (fun x : ℝ => (c / 4000 : ℝ) * x) ((1 - α) / (1 + α)) 1 165| ≤ m / 10 ^ 26 := by
  have h1 := (zr_spec hα c 165).1
  simp only [zcheck, decide_eq_true_eq] at h
  generalize zr c 165 = P at h h1
  obtain ⟨⟨A, B⟩, R⟩ := P
  simp only at h h1
  obtain ⟨k1, k2, k3, k4⟩ := h
  obtain ⟨s1, s2⟩ := sqrt10
  have k1' : -((m : ℝ) * 3996000 ^ 165) ≤ ((A : ℝ) * 10 ^ 20 + B * 316227766016837933199) * 10 ^ 6 := by exact_mod_cast k1
  have k2' : -((m : ℝ) * 3996000 ^ 165) ≤ ((A : ℝ) * 10 ^ 20 + B * 316227766016837933200) * 10 ^ 6 := by exact_mod_cast k2
  have k3' : ((A : ℝ) * 10 ^ 20 + B * 316227766016837933199) * 10 ^ 6 ≤ (m : ℝ) * 3996000 ^ 165 := by exact_mod_cast k3
  have k4' : ((A : ℝ) * 10 ^ 20 + B * 316227766016837933200) * 10 ^ 6 ≤ (m : ℝ) * 3996000 ^ 165 := by exact_mod_cast k4
  have hp : (0 : ℝ) < 3996000 ^ 165 := by positivity
  generalize hP : (3996000 : ℝ) ^ 165 = P at *
  set x := nes (fun x : ℝ => (c / 4000 : ℝ) * x) ((1 - α) / (1 + α)) 1 165
  set s := √(10 : ℝ)
  have t1 : (316227766016837933199 : ℝ) ≤ s * 10 ^ 20 := by linarith
  have t2 : s * 10 ^ 20 ≤ 316227766016837933200 := by linarith
  have key : |x * P * 10 ^ 26| ≤ m * P := by
    rw [h1, show ((A : ℝ) + B * s) * 10 ^ 26 = (A * 10 ^ 20 + B * (s * 10 ^ 20)) * 10 ^ 6 by ring, abs_le]
    rcases le_total 0 (B : ℝ) with hB | hB
    · have e1 := mul_le_mul_of_nonneg_left t1 hB
      have e2 := mul_le_mul_of_nonneg_left t2 hB
      constructor <;> linarith
    · have e1 := mul_le_mul_of_nonpos_left t1 hB
      have e2 := mul_le_mul_of_nonpos_left t2 hB
      constructor <;> linarith
  rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 26)] at key
  rw [le_div_iff₀ (by positivity)]
  have : |x| * 10 ^ 26 * P ≤ m * P := by linarith
  exact le_of_mul_le_mul_right this hp

lemma zc0 : zcheck 4 3097328253560382426506980 = true := by decide +kernel
lemma zc1 : zcheck 7 619183506454352010078825 = true := by decide +kernel
lemma zc2 : zcheck 10 477425673776167377279143 = true := by decide +kernel
lemma zc3 : zcheck 64 57716025131759991520816 = true := by decide +kernel
lemma zc4 : zcheck 4000 1 = true := by decide +kernel

/-- Nesterov on the quadratic part after 165 steps -/
lemma nes_part165 {α : ℝ} (hα : α = √10 / 100) :
    ∑ k : Fin 5, qf k (nes (qg k) ((1 - α) / (1 + α)) (qa k) 165) ≤ 549806 / 1000000 := by
  have : ∀ k, qf k (nes (qg k) ((1 - α) / (1 + α)) (qa k) 165) = wt k * nes (fun x : ℝ => lam k * x) ((1 - α) / (1 + α)) 1 165 ^ 2 := by
    intro k; unfold qg; rw [nes_quad, qf_smul]
  simp only [this, Fin.sum_univ_five]
  simp only [wt, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  have sq : ∀ (l : ℝ) (c m : ℤ), zcheck c m = true → l = c / 4000 → nes (fun x : ℝ => l * x) ((1 - α) / (1 + α)) 1 165 ^ 2 ≤ (m / 10 ^ 26 : ℝ) ^ 2 := by
    intro l c m h hl
    rw [hl, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (z_bound hα h) 2
  have t0 := sq (1 / 1000) 4 3097328253560382426506980 zc0 (by norm_num)
  have t1 := sq (7 / 4 / 1000) 7 619183506454352010078825 zc1 (by norm_num)
  have t2 := sq (5 / 2 / 1000) 10 477425673776167377279143 zc2 (by norm_num)
  have t3 := sq (16 / 1000) 64 57716025131759991520816 zc3 (by norm_num)
  have t4 := sq (1) 4000 1 zc4 (by norm_num)
  norm_num at t0 t1 t2 t3 t4 ⊢
  linarith

/-- **the assembly**, with the start distances of the blocks: gaps in thousandths; the blocks may use what the quadratics leave of 1000 -/
theorem combineN {m : ℕ} (s n : Fin m → ℝ) (L : Fin m → List Rect) (hp : ∀ j, PieceN 291 (s j) (n j) (L j)) (hs : ∑ j, s j ≤ 8519695 / 100000)
    (hn : ∑ j, n j ≤ 340054 / 100000)
    (hcov : ∀ β γ : ℝ, (∀ t < 291, 1 < QS β γ (t + 1)) ∨ ∃ j, ∃ r ∈ L j, Rect.Mem r β γ) :
    ∃ (F : PiLp 2 (fun _ : Fin 5 ⊕ Fin m => E9) → ℝ) (G : PiLp 2 (fun _ : Fin 5 ⊕ Fin m => E9) → PiLp 2 (fun _ : Fin 5 ⊕ Fin m => E9)) (x₀ : PiLp 2 (fun _ : Fin 5 ⊕ Fin m => E9)),
      IsClass (1 / 1000) 1 F G ∧ F 0 = 0 ∧ G 0 = 0 ∧ (∀ x, 0 ≤ F x) ∧ ‖x₀‖ = 1 ∧
      (∀ β γ : ℝ, ∀ t ≤ 290, F x₀ / 1000 < F (hb G β γ x₀ x₀ (t + 1))) ∧
      F (nes G ((1 - √(1 / 1000)) / (1 + √(1 / 1000))) x₀ 165) ≤ F x₀ / 1000 := by
  choose fb gb ab hb1 hb2 hb3 hb4 hb5 hb7 hb6 using hp
  set f : Fin 5 ⊕ Fin m → E9 → ℝ := Sum.elim qf fb with hf
  set g : Fin 5 ⊕ Fin m → E9 → E9 := Sum.elim qg gb with hg
  set a : PiLp 2 (fun _ : Fin 5 ⊕ Fin m => E9) := (WithLp.equiv 2 _).symm (Sum.elim qa ab) with ha
  have al : ∀ k, a (Sum.inl k) = qa k := fun _ => rfl
  have ar : ∀ j, a (Sum.inr j) = ab j := fun _ => rfl
  have cls : ∀ i, IsClass (1 / 1000) 1 (f i) (g i) := by
    rintro (k | j)
    · exact isClass_quad (lam_rng k).1 (lam_rng k).2
    · exact hb1 j
  set F := fun x : PiLp 2 (fun _ : Fin 5 ⊕ Fin m => E9) => ∑ i, f i (x i) with hF
  have cF : IsClass (1 / 1000) 1 F (dsum g) := isClass_dsum cls
  have hsum : ∀ x, F x = ∑ k : Fin 5, qf k (x (Sum.inl k)) + ∑ j, fb j (x (Sum.inr j)) := by
    intro x; simp only [hF, Fintype.sum_sum_type, hf, Sum.elim_inl, Sum.elim_inr]
  have qnn : ∀ k x, 0 ≤ qf k x := fun k x => by
    have := (lam_rng k).1
    unfold qf; exact mul_nonneg (by linarith) (sq_nonneg _)
  have F0 : F 0 = 0 := by rw [hsum]; simp [hb2, qf]
  have G0 : dsum g 0 = 0 := by
    ext1 i
    rw [dsum_apply]
    rcases i with k | j
    · simp [hg, qg]
    · simp [hg, hb3]
  have Fnn : ∀ x, 0 ≤ F x := fun x => by
    rw [hsum]; exact add_nonneg (Finset.sum_nonneg fun k _ => qnn k _) (Finset.sum_nonneg fun j _ => hb4 j _)
  set B := ∑ j, fb j (ab j) with hB
  have B0 : 0 ≤ B := Finset.sum_nonneg fun j _ => hb4 j _
  have B1 : B ≤ 8519695 / 100000 := (Finset.sum_le_sum fun j _ => hb5 j).trans hs
  have qs : ∑ k : Fin 5, qf k (qa k) = 907 + 1 / 20 := by
    have : ∀ k, qf k (qa k) = wt k := fun k => by have := qf_smul k 1; simpa using this
    simp only [this, Fin.sum_univ_five]
    simp only [wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  have Fa : F a = 907 + 1 / 20 + B := by rw [hsum, ← qs]; rfl
  have a0 : a ≠ 0 := by
    intro h; rw [h, F0] at Fa; linarith
  have na : 0 < ‖a‖ := norm_pos_iff.2 a0
  -- the lower bound for heavy ball
  have low : ∀ β γ : ℝ, ∀ t ≤ 290, F a / 1000 < F (hb (dsum g) β γ a a (t + 1)) := by
    intro β γ t ht
    have e : F (hb (dsum g) β γ a a (t + 1)) = QS β γ (t + 1) + ∑ j, fb j (hb (gb j) β γ (ab j) (ab j) (t + 1)) := by
      rw [hsum, ← QS_sum]
      simp only [hb_dsum]; rfl
    rw [e, Fa]
    rcases hcov β γ with h | ⟨j, hj⟩
    · have h1 := h t (by omega)
      have h2 : 0 ≤ ∑ j, fb j (hb (gb j) β γ (ab j) (ab j) (t + 1)) := Finset.sum_nonneg fun j _ => hb4 j _
      linarith
    · have h1 := hb6 j β γ hj t (by omega)
      have h2 : fb j (hb (gb j) β γ (ab j) (ab j) (t + 1)) ≤ ∑ j, fb j (hb (gb j) β γ (ab j) (ab j) (t + 1)) :=
        Finset.single_le_sum (f := fun j => fb j (hb (gb j) β γ (ab j) (ab j) (t + 1))) (fun j _ => hb4 j _) (Finset.mem_univ j)
      have h3 : 0 ≤ QS β γ (t + 1) := by rw [← QS_sum]; exact Finset.sum_nonneg fun k _ => qnn k _
      linarith
  -- the upper bound for Nesterov
  have up : F (nes (dsum g) ((1 - √(1 / 1000)) / (1 + √(1 / 1000))) a 165) ≤ F a / 1000 := by
    set α := √(1 / 1000 : ℝ) with hα
    have α0 : 0 < α := Real.sqrt_pos.2 (by norm_num)
    have α2 : α ^ 2 = 1 / 1000 := Real.sq_sqrt (by norm_num)
    have αl : 3162 / 100000 ≤ α := Real.le_sqrt_of_sq_le (by norm_num)
    have α1 : α ≤ 1 := by nlinarith
    have e : F (nes (dsum g) ((1 - α) / (1 + α)) a 165) = ∑ k : Fin 5, qf k (nes (qg k) ((1 - α) / (1 + α)) (qa k) 165) + ∑ j, fb j (nes (gb j) ((1 - α) / (1 + α)) (ab j) 165) := by
      rw [hsum]; simp only [nes_dsum]; rfl
    have hα3 : α = √10 / 100 := by
      rw [hα, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
      have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 10 by norm_num)
      linear_combination (-1 / 10000 : ℝ) * this
    have h1 := nes_part165 hα3
    have p1 : (1 - α) ^ 165 ≤ 49815 / 10000000 := by
      have := sqrt10.1
      calc (1 - α) ^ 165 ≤ (1 - 316227766 / 10000000000) ^ 165 := pow_le_pow_left₀ (by linarith) (by rw [hα3]; linarith) 165
        _ ≤ _ := by norm_num
    have h2 : ∑ j, fb j (nes (gb j) ((1 - α) / (1 + α)) (ab j) 165) ≤ ∑ j, 49815 / 10000000 * (fb j (ab j) + n j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h3 := nes_rate α0 α1 α2 (hb1 j) (hb2 j) (ab j) 165
      have h4 := hb7 j
      have h5 := hb4 j (ab j)
      calc _ ≤ _ := h3
        _ ≤ (1 - α) ^ 165 * (fb j (ab j) + n j) := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)
        _ ≤ 49815 / 10000000 * (fb j (ab j) + n j) := mul_le_mul_of_nonneg_right p1 (by linarith [show 0 ≤ 1 / 1000 / 2 * ‖ab j‖ ^ 2 by positivity])
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h2
    rw [e, Fa]; linarith
  -- normalise the start
  have w0 : 0 < ‖a‖⁻¹ := inv_pos.2 na
  have wn : ‖a‖⁻¹ ≠ 0 := w0.ne'
  have ev : ∀ x, ‖a‖⁻¹ ^ 2 * F (‖a‖⁻¹⁻¹ • (‖a‖⁻¹ • x)) = ‖a‖⁻¹ ^ 2 * F x := fun x => by rw [inv_smul_smul₀ wn]
  have nsc : ∀ (β : ℝ) (t : ℕ), nes (fun x => ‖a‖⁻¹ • dsum g (‖a‖⁻¹⁻¹ • x)) β (‖a‖⁻¹ • a) t = ‖a‖⁻¹ • nes (dsum g) β a t := by
    intro β t
    have : ∀ t, nes (fun x => ‖a‖⁻¹ • dsum g (‖a‖⁻¹⁻¹ • x)) β (‖a‖⁻¹ • a) t = ‖a‖⁻¹ • nes (dsum g) β a t ∧
        nes (fun x => ‖a‖⁻¹ • dsum g (‖a‖⁻¹⁻¹ • x)) β (‖a‖⁻¹ • a) (t + 1) = ‖a‖⁻¹ • nes (dsum g) β a (t + 1) := by
      intro t
      induction t with
      | zero => refine ⟨rfl, ?_⟩; simp only [nes]; rw [inv_smul_smul₀ wn, smul_sub]
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        simp only [nes]; rw [ih.1, ih.2, ← smul_sub, smul_comm β, ← smul_add, inv_smul_smul₀ wn, ← smul_sub]
    exact (this t).1
  refine ⟨fun x => ‖a‖⁻¹ ^ 2 * F (‖a‖⁻¹⁻¹ • x), fun x => ‖a‖⁻¹ • dsum g (‖a‖⁻¹⁻¹ • x), ‖a‖⁻¹ • a, isClass_scale w0 cF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [smul_zero, F0, mul_zero]
  · simp only [smul_zero, G0]
  · exact fun x => mul_nonneg (sq_nonneg _) (Fnn _)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ na.ne']
  · intro β γ t ht
    simp only
    rw [hb_scale wn, ev, ev, mul_div_assoc]
    exact mul_lt_mul_of_pos_left (low β γ t ht) (by positivity)
  · simp only
    rw [nsc, ev, ev, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left up (by positivity)


/-- **Mission III's function, with the sharper Nesterov bound.** One function of condition number 1000 and one start at distance 1:
every real momentum `β` and step `γ` leaves `F > F x₀ / 1000` after EVERY number `t ≤ 290` of steps, and Nesterov's method has `F ≤ F x₀ / 1000` after 165 steps. -/
theorem heavy_ball_290_nesterov_165 :
    ∃ (F : PiLp 2 (fun _ : Fin 5 ⊕ Fin 39 => E9) → ℝ) (G : PiLp 2 (fun _ : Fin 5 ⊕ Fin 39 => E9) → PiLp 2 (fun _ : Fin 5 ⊕ Fin 39 => E9)) (x₀ : PiLp 2 (fun _ : Fin 5 ⊕ Fin 39 => E9)),
      IsClass (1 / 1000) 1 F G ∧ F 0 = 0 ∧ G 0 = 0 ∧ (∀ x, 0 ≤ F x) ∧ ‖x₀‖ = 1 ∧
      (∀ β γ : ℝ, ∀ t ≤ 290, F x₀ / 1000 < F (hb G β γ x₀ x₀ (t + 1))) ∧
      F (nes G ((1 - √(1 / 1000)) / (1 + √(1 / 1000))) x₀ 165) ≤ F x₀ / 1000 := by
  refine combineN (fun j : Fin 39 => 1000 / 999 * (((WVN.getD j (0, 0, 0)).1 : ℝ) / ((WVN.getD j (0, 0, 0)).2.1 : ℝ)))
    (fun j : Fin 39 => 1000 / 999 * (((WVN.getD j (0, 0, 0)).2.2 : ℝ) / (2000 * ((WVN.getD j (0, 0, 0)).2.1 : ℝ)))) (fun j => Ls.getD j []) (fun j => piecesN j j.2) ?_ ?_ all_settings
  · rw [Fin.sum_univ_eq_sum_range (fun j => 1000 / 999 * (((WVN.getD j (0, 0, 0)).1 : ℝ) / ((WVN.getD j (0, 0, 0)).2.1 : ℝ))) 39]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, WVN, List.getD_cons_zero, List.getD_cons_succ]
    norm_num
  · rw [Fin.sum_univ_eq_sum_range (fun j => 1000 / 999 * (((WVN.getD j (0, 0, 0)).2.2 : ℝ) / (2000 * ((WVN.getD j (0, 0, 0)).2.1 : ℝ)))) 39]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, WVN, List.getD_cons_zero, List.getD_cons_succ]
    norm_num

end Tuning
