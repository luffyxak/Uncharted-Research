import Gen
import Nes

/-! One function out of five quadratics and finitely many blocks. -/

namespace Tuning
open InnerProductSpace

abbrev E9 := EuclideanSpace ℝ (Fin 9)

/-- curvatures and weights of the five quadratics -/
noncomputable def lam : Fin 5 → ℝ := ![1 / 1000, 7 / 4 / 1000, 5 / 2 / 1000, 16 / 1000, 1]
noncomputable def wt : Fin 5 → ℝ := ![560, 326, 3, 17, 21 / 20]

lemma lam_rng (k : Fin 5) : 1 / 1000 ≤ lam k ∧ lam k ≤ 1 := by fin_cases k <;> simp [lam] <;> norm_num
lemma wt_pos (k : Fin 5) : 0 < wt k := by fin_cases k <;> simp [wt]

noncomputable def e0 : E9 := EuclideanSpace.single 0 1
lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]

noncomputable def qf (k : Fin 5) : E9 → ℝ := fun x => lam k / 2 * ‖x‖ ^ 2
noncomputable def qg (k : Fin 5) : E9 → E9 := fun x => lam k • x
noncomputable def qa (k : Fin 5) : E9 := √(2 * wt k / lam k) • e0

lemma qf_smul (k : Fin 5) (c : ℝ) : qf k (c • qa k) = wt k * c ^ 2 := by
  have h1 := (lam_rng k).1
  have h2 := wt_pos k
  have h0 : 0 < lam k := by linarith
  unfold qf qa
  rw [norm_smul, norm_smul, norm_e0, mul_one, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  field_simp; ring

lemma QS_sum (β γ : ℝ) (n : ℕ) : ∑ k : Fin 5, qf k (hb (qg k) β γ (qa k) (qa k) n) = QS β γ n := by
  have : ∀ k, qf k (hb (qg k) β γ (qa k) (qa k) n) = wt k * q β (γ * lam k) n ^ 2 := by
    intro k; unfold qg; rw [hb_quad, qf_smul]
  simp only [this, Fin.sum_univ_five]
  simp only [wt, lam, QS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  rw [show γ * (1 / 1000) = γ / 1000 by ring, show γ * (7 / 4 / 1000) = 7 / 4 * (γ / 1000) by ring, show γ * (5 / 2 / 1000) = 5 / 2 * (γ / 1000) by ring,
    show γ * (16 / 1000) = 16 * (γ / 1000) by ring, mul_one]

lemma nes_term {α l W s c : ℝ} (hα : 3162 / 100000 ≤ α) (hα1 : α < 1) (hl : α ^ 2 ≤ l) (hl1 : l ≤ 1) (hW : 0 ≤ W) (hs : 0 ≤ s) (hsl : l ≤ s ^ 2)
    (hc : W * (((1 - l) * (96838 / 103162)) ^ 180 * (1 + 180 * s) ^ 2) ≤ c) :
    W * nes (fun x : ℝ => l * x) ((1 - α) / (1 + α)) 1 180 ^ 2 ≤ c := by
  have h0 : 0 ≤ (1 - α) / (1 + α) := div_nonneg (by linarith) (by linarith)
  have hq : 0 ≤ (1 - l) * ((1 - α) / (1 + α)) := mul_nonneg (by linarith) h0
  have l0 : 0 ≤ l := (sq_nonneg α).trans hl
  have h := nes_scalar (s := √l) (ρ := √((1 - l) * ((1 - α) / (1 + α)))) (by linarith) hα1 hl hl1 (Real.sqrt_nonneg _) (Real.sq_sqrt l0) (Real.sqrt_nonneg _) (Real.sq_sqrt hq) 180
  have h1 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, ← pow_mul, mul_comm 180 2, pow_mul, Real.sq_sqrt hq] at h1
  have hr : (1 - α) / (1 + α) ≤ 96838 / 103162 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hs2 : √l ≤ s := Real.sqrt_le_left hs |>.2 hsl |> fun h => h
  refine le_trans (mul_le_mul_of_nonneg_left (h1.trans ?_) hW) hc
  push_cast
  refine mul_le_mul (pow_le_pow_left₀ hq (mul_le_mul_of_nonneg_left hr (by linarith)) _) (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity) (pow_nonneg (mul_nonneg (by linarith) (by norm_num)) _)

/-- Nesterov on the quadratic part after 180 steps -/
lemma nes_part {α : ℝ} (hα : 3162 / 100000 ≤ α) (hμ : α ^ 2 = 1 / 1000) :
    ∑ k : Fin 5, qf k (nes (qg k) ((1 - α) / (1 + α)) (qa k) 180) ≤ 9 / 20 := by
  have hα1 : α < 1 := by nlinarith
  have : ∀ k, qf k (nes (qg k) ((1 - α) / (1 + α)) (qa k) 180) = wt k * nes (fun x : ℝ => lam k * x) ((1 - α) / (1 + α)) 1 180 ^ 2 := by
    intro k; unfold qg; rw [nes_quad, qf_smul]
  simp only [this, Fin.sum_univ_five]
  simp only [wt, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  have t0 := nes_term (W := 560) (l := 1 / 1000) (s := 31623 / 1000000) (c := 2385 / 10000) hα hα1 (by rw [hμ]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t1 := nes_term (W := 326) (l := 7 / 4 / 1000) (s := 41834 / 1000000) (c := 199 / 1000) hα hα1 (by rw [hμ]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t2 := nes_term (W := 3) (l := 5 / 2 / 1000) (s := 1 / 20) (c := 3 / 1000) hα hα1 (by rw [hμ]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := nes_term (W := 17) (l := 16 / 1000) (s := 12650 / 100000) (c := 8 / 1000) hα hα1 (by rw [hμ]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := nes_term (W := 21 / 20) (l := 1) (s := 1) (c := 0) hα hα1 (by rw [hμ]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- **the assembly**: gaps in thousandths; the blocks may use what the quadratics leave of 1000 -/
theorem combine {m : ℕ} (s : Fin m → ℝ) (L : Fin m → List Rect) (hp : ∀ j, Piece 291 (s j) (L j)) (hs : ∑ j, s j ≤ 86)
    (hcov : ∀ β γ : ℝ, (∀ t < 291, 1 < QS β γ (t + 1)) ∨ ∃ j, ∃ r ∈ L j, Rect.Mem r β γ) :
    ∃ (F : PiLp 2 (fun _ : Fin 5 ⊕ Fin m => E9) → ℝ) (G : PiLp 2 (fun _ : Fin 5 ⊕ Fin m => E9) → PiLp 2 (fun _ : Fin 5 ⊕ Fin m => E9)) (x₀ : PiLp 2 (fun _ : Fin 5 ⊕ Fin m => E9)),
      IsClass (1 / 1000) 1 F G ∧ F 0 = 0 ∧ G 0 = 0 ∧ (∀ x, 0 ≤ F x) ∧ ‖x₀‖ = 1 ∧
      (∀ β γ : ℝ, ∀ t ≤ 290, F x₀ / 1000 < F (hb G β γ x₀ x₀ (t + 1))) ∧
      F (nes G ((1 - √(1 / 1000)) / (1 + √(1 / 1000))) x₀ 180) ≤ F x₀ / 1000 := by
  choose fb gb ab hb1 hb2 hb3 hb4 hb5 hb6 using hp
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
  have B1 : B ≤ 86 := (Finset.sum_le_sum fun j _ => hb5 j).trans hs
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
  have up : F (nes (dsum g) ((1 - √(1 / 1000)) / (1 + √(1 / 1000))) a 180) ≤ F a / 1000 := by
    set α := √(1 / 1000 : ℝ) with hα
    have α0 : 0 < α := Real.sqrt_pos.2 (by norm_num)
    have α2 : α ^ 2 = 1 / 1000 := Real.sq_sqrt (by norm_num)
    have αl : 3162 / 100000 ≤ α := Real.le_sqrt_of_sq_le (by norm_num)
    have α1 : α ≤ 1 := by nlinarith
    have e : F (nes (dsum g) ((1 - α) / (1 + α)) a 180) = ∑ k : Fin 5, qf k (nes (qg k) ((1 - α) / (1 + α)) (qa k) 180) + ∑ j, fb j (nes (gb j) ((1 - α) / (1 + α)) (ab j) 180) := by
      rw [hsum]; simp only [nes_dsum]; rfl
    have h1 := nes_part αl α2
    have p1 : (1 - α) ^ 180 ≤ 31 / 10000 := by
      calc (1 - α) ^ 180 ≤ (1 - 3162 / 100000) ^ 180 := pow_le_pow_left₀ (by linarith) (by linarith) 180
        _ ≤ _ := by norm_num
    have h2 : ∑ j, fb j (nes (gb j) ((1 - α) / (1 + α)) (ab j) 180) ≤ ∑ j, 62 / 10000 * fb j (ab j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h3 := nes_rate α0 α1 α2 (hb1 j) (hb2 j) (ab j) 180
      have h4 := (hb1 j).lower 0 (ab j)
      rw [hb2, hb3, inner_zero_left, sub_zero] at h4
      have h5 := hb4 j (ab j)
      calc _ ≤ _ := h3
        _ ≤ (1 - α) ^ 180 * (2 * fb j (ab j)) := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)
        _ ≤ 31 / 10000 * (2 * fb j (ab j)) := mul_le_mul_of_nonneg_right p1 (by linarith)
        _ = _ := by ring
    rw [← Finset.mul_sum] at h2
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

end Tuning
