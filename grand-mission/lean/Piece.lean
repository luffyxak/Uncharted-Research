import Prox
import Polygon

/-! A function on `ℂ × ℂ` that keeps heavy ball on prescribed gradients at finitely many forcing steps,
and is `polygon ⊕ quadratic` elsewhere. -/

namespace Tuning
open InnerProductSpace

/-- The plane of the orbit (`true`) and one extra coordinate (`false`). -/
abbrev V := PiLp 2 (fun _ : Bool => ℂ)

/-- A point of `V` from its two coordinates. -/
noncomputable def mk (a b : ℂ) : V := (WithLp.equiv 2 (Bool → ℂ)).symm (fun i => cond i a b)

@[simp] lemma mk_true (a b : ℂ) : mk a b true = a := rfl
@[simp] lemma mk_false (a b : ℂ) : mk a b false = b := rfl

lemma inner_V (u v : V) : ⟪u, v⟫_ℝ = ⟪u true, v true⟫_ℝ + ⟪u false, v false⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_bool]

lemma norm_mk_le (a b : ℂ) : ‖mk a b‖ ≤ ‖a‖ + ‖b‖ := by
  have h : ‖mk a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_V, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; rfl
  apply le_of_sq_le_sq _ (by positivity)
  rw [h]
  nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]

lemma V_ext {u v : V} (h1 : u true = v true) (h2 : u false = v false) : u = v := by
  ext i; cases i <;> assumption

/-- Pointwise maximum of `A0` and the first `n` functions of a family. -/
noncomputable def maxi (A0 : V → ℝ) (M : ℕ → V → ℝ) : ℕ → V → ℝ
  | 0 => A0
  | n + 1 => fun w => max (maxi A0 M n w) (M n w)

lemma maxi_props {A0 : V → ℝ} {M : ℕ → V → ℝ} (h0 : ConvexOn ℝ Set.univ A0) (h0c : Continuous A0)
    (hM : ∀ s, ConvexOn ℝ Set.univ (M s)) (hMc : ∀ s, Continuous (M s)) (n : ℕ) :
    ConvexOn ℝ Set.univ (maxi A0 M n) ∧ Continuous (maxi A0 M n) ∧ (∀ w, A0 w ≤ maxi A0 M n w) ∧
      (∀ s < n, ∀ w, M s w ≤ maxi A0 M n w) ∧
      ∀ w b, A0 w ≤ b → (∀ s < n, M s w ≤ b) → maxi A0 M n w ≤ b := by
  induction n with
  | zero => exact ⟨h0, h0c, fun _ => le_refl _, fun s hs => absurd hs (Nat.not_lt_zero s), fun _ _ h _ => h⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    refine ⟨i1.sup (hM n), i2.max (hMc n), fun w => (i3 w).trans (le_max_left _ _), ?_, ?_⟩
    · intro s hs w
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
      · exact (i4 s h w).trans (le_max_left _ _)
      · exact le_max_right _ _
    · intro w b h1 h2
      exact max_le (i5 w b h1 fun s hs => h2 s (by omega)) (h2 n (by omega))

lemma convex_A0 {κ : ℝ} (hκ : 0 ≤ κ) : ConvexOn ℝ Set.univ (fun w : V => κ * ‖w false‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  show κ * ‖a • x false + b • y false‖ ^ 2 ≤ a • (κ * ‖x false‖ ^ 2) + b • (κ * ‖y false‖ ^ 2)
  have h1 : ‖a • x false + b • y false‖ ≤ a * ‖x false‖ + b * ‖y false‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (a * ‖x false‖ + b * ‖y false‖) ^ 2 ≤ a * ‖x false‖ ^ 2 + b * ‖y false‖ ^ 2 := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x false‖ - ‖y false‖))]
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hκ
  simp only [smul_eq_mul]; linarith

lemma convex_M (u G : V) (d : ℝ) : ConvexOn ℝ Set.univ (fun w : V => ⟪u, w - G⟫_ℝ + ‖w - G‖ + d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 : a • x + b • y - G = a • (x - G) + b • (y - G) := by
    have : G = a • G + b • G := by rw [← add_smul, hab, one_smul]
    nth_rewrite 1 [this]; module
  show ⟪u, a • x + b • y - G⟫_ℝ + ‖a • x + b • y - G‖ + d ≤ _
  rw [h1, inner_add_right, inner_smul_right, inner_smul_right]
  have h2 := norm_add_le (a • (x - G)) (b • (y - G))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h2
  have h3 : d = a * d + b * d := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]; linarith

/-- The prescribed function. -/
lemma exists_piece {K : ℕ} (hK : K ≠ 0) {μ c B g₀ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (hc0 : 0 < c) (hc1 : c < 1)
    {N : ℕ} {v xs es : ℕ → ℂ} (hv : ∀ s < N, v s ∈ poly K) (hv1 : ∀ s < N, ‖v s‖ ≤ 1)
    (hB : ∀ s < N, 2 * ‖xs s - v s‖ ≤ B) (hB0 : 0 ≤ B) (hg1 : 1 ≤ g₀) (hg : 2 * (B + 3) ≤ c * (1 - c) * g₀)
    (hsep : ∀ s < N, ∀ t < N, s ≠ t → g₀ ≤ ‖es s - es t‖) :
    ∃ (f : V → ℝ) (g : V → V), IsClass μ 1 f g ∧
      (∀ s < N, ∀ y : V, ‖y - mk (xs s) (es s)‖ ≤ 1 → g y = μ • y + (1 - μ) • mk (v s) (c • es s)) ∧
      ∀ y : V, ∀ w ∈ poly K, ‖w‖ ≤ 1 → (∀ u ∈ poly K, ⟪y true - w, u - w⟫_ℝ ≤ 0) →
        (∀ s < N, g₀ ≤ ‖y false - es s‖) → g y = μ • y + (1 - μ) • mk w (c • y false) := by
  set A0 : V → ℝ := fun w => (1 - c) / (2 * c) * ‖w false‖ ^ 2 with hA0
  set G : ℕ → V := fun s => mk (v s) (c • es s) with hG
  set M : ℕ → V → ℝ := fun s w =>
    ⟪mk (xs s) (es s) - G s, w - G s⟫_ℝ + ‖w - G s‖ + c * (1 - c) / 2 * ‖es s‖ ^ 2 with hM
  have hκ : 0 ≤ (1 - c) / (2 * c) := div_nonneg (by linarith) (by linarith)
  have hcf : Continuous fun w : V => w false := continuous_apply false |>.comp (PiLp.continuous_equiv 2 _)
  have hct : Continuous fun w : V => w true := continuous_apply true |>.comp (PiLp.continuous_equiv 2 _)
  obtain ⟨p1, p2, p3, p4, p5⟩ := maxi_props (A0 := A0) (M := M) (convex_A0 hκ) (by rw [hA0]; fun_prop)
    (fun s => convex_M _ _ _) (fun s => by rw [hM]; fun_prop) N
  set A := maxi A0 M N with hA
  have hA0' : ∀ w, 0 ≤ A w := fun w => le_trans (by simp only [hA0]; positivity) (p3 w)
  set C : Set V := {w | w true ∈ poly K} with hC
  have hCc : IsClosed C := (poly_compact K).isClosed.preimage hct
  have hCconv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    exact convex_convexHull ℝ _ hx hy ha hb hab
  have hCne : C.Nonempty := ⟨mk (om K ^ 0) 0, show (mk (om K ^ 0) 0 : V) true ∈ poly K from om_mem hK 0⟩
  choose P hP hPv using fun x => exists_prox hCne hCc hCconv p1 p2 hA0' x
  -- value of the quadratic at a prescribed point
  have hval : ∀ (w η : ℂ), A0 (mk w (c • η)) = c * (1 - c) / 2 * ‖η‖ ^ 2 := by
    intro w η
    simp only [hA0, mk_false, norm_smul, Real.norm_eq_abs, abs_of_pos hc0]
    field_simp; ring
  -- a forcing piece lies below the quadratic far away in the extra coordinate
  have hbelow : ∀ s < N, ∀ w η : ℂ, ‖w‖ ≤ 1 → g₀ ≤ ‖η - es s‖ →
      M s (mk w (c • η)) ≤ c * (1 - c) / 2 * ‖η‖ ^ 2 := by
    intro s hs w η hw hη
    set r := ‖η - es s‖ with hr
    have e1 : mk (xs s) (es s) - G s = mk (xs s - v s) ((1 - c) • es s) := by
      apply V_ext
      · rfl
      · show es s - c • es s = (1 - c) • es s
        module
    have e2 : mk w (c • η) - G s = mk (w - v s) (c • (η - es s)) := by
      apply V_ext
      · rfl
      · show c • η - c • es s = c • (η - es s)
        module
    have i1 : ⟪xs s - v s, w - v s⟫_ℝ ≤ B := by
      have h2 := real_inner_le_norm (xs s - v s) (w - v s)
      have h3 : ‖w - v s‖ ≤ 2 := (norm_sub_le _ _).trans (by have := hv1 s hs; linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (xs s - v s))
      have := hB s hs
      linarith
    have i2 : ⟪(1 - c) • es s, c • (η - es s)⟫_ℝ = c * (1 - c) / 2 * (‖η‖ ^ 2 - ‖es s‖ ^ 2 - r ^ 2) := by
      have h2 : ‖η‖ ^ 2 = ‖es s + (η - es s)‖ ^ 2 := by congr 2; abel
      rw [h2, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ← hr]; ring
    have i3 : ‖mk (w - v s) (c • (η - es s))‖ ≤ 2 + r := by
      refine (norm_mk_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_sub_le _ _).trans (by have := hv1 s hs; linarith)
      · rw [norm_smul, Real.norm_of_nonneg hc0.le, ← hr]
        have : 0 ≤ r := norm_nonneg _
        nlinarith
    simp only [hM]
    rw [e1, e2, inner_V]
    simp only [mk_true, mk_false]
    rw [i2]
    have hr1 : 1 ≤ r := hg1.trans hη
    have hcc : 0 < c * (1 - c) := mul_pos hc0 (by linarith)
    have j1 : 2 * (B + 3) ≤ c * (1 - c) * r := hg.trans (mul_le_mul_of_nonneg_left hη hcc.le)
    have j2 : 2 * (B + 3) * r ≤ c * (1 - c) * r * r := mul_le_mul_of_nonneg_right j1 (by linarith)
    have j3 : (B + 2) * 1 ≤ (B + 2) * r := mul_le_mul_of_nonneg_left hr1 (by linarith)
    linarith
  refine ⟨_, _, isClass_prox hP hPv h0 h1, ?_, ?_⟩
  · intro s hs y hy
    have hPy : P y = G s := by
      refine prox_unique (hP y) (hPv y) (show G s ∈ C from hv s hs) ?_
      intro w _
      have h2 : A (G s) ≤ c * (1 - c) / 2 * ‖es s‖ ^ 2 := by
        refine p5 _ _ (le_of_eq (hval _ _)) ?_
        intro t ht
        by_cases hts : t = s
        · subst hts; simp [hM]
        · exact hbelow t ht (v s) (es s) (hv1 s hs) (hsep s hs t ht (Ne.symm hts))
      have h3 := p4 s hs w
      have h4 : ⟪y - G s, w - G s⟫_ℝ ≤ ⟪mk (xs s) (es s) - G s, w - G s⟫_ℝ + ‖w - G s‖ := by
        have e : y - G s = (mk (xs s) (es s) - G s) + (y - mk (xs s) (es s)) := by abel
        rw [e, inner_add_left]
        have h5 := real_inner_le_norm (y - mk (xs s) (es s)) (w - G s)
        have h6 := mul_le_mul_of_nonneg_right hy (norm_nonneg (w - G s))
        linarith
      simp only [hM] at h3
      linarith
    show μ • y + (1 - μ) • P y = _
    rw [hPy]
  · intro y w hw hw1 hcone hgap
    have hPy : P y = mk w (c • y false) := by
      refine prox_unique (hP y) (hPv y) (show mk w (c • y false) ∈ C from hw) ?_
      intro u hu
      have h2 : A (mk w (c • y false)) ≤ c * (1 - c) / 2 * ‖y false‖ ^ 2 :=
        p5 _ _ (le_of_eq (hval _ _)) fun t ht => hbelow t ht w (y false) hw1 (hgap t ht)
      have h3 := p3 u
      have h4 := hcone (u true) hu
      rw [inner_V]
      show A _ + (⟪y true - w, u true - w⟫_ℝ + ⟪y false - c • y false, u false - c • y false⟫_ℝ) ≤ A u
      have h5 : c * (1 - c) / 2 * ‖y false‖ ^ 2 + ⟪y false - c • y false, u false - c • y false⟫_ℝ
          ≤ (1 - c) / (2 * c) * ‖u false‖ ^ 2 := by
        have e1 : y false - c • y false = (1 - c) • y false := by module
        have h6 : 0 ≤ (1 - c) / (2 * c) * ‖u false - c • y false‖ ^ 2 := by positivity
        rw [e1, real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hc0.le,
          real_inner_comm] at h6
        have e2 : (1 - c) / (2 * c) * (‖u false‖ ^ 2 - 2 * (c * ⟪y false, u false⟫_ℝ) + (c * ‖y false‖) ^ 2)
            = (1 - c) / (2 * c) * ‖u false‖ ^ 2 - (1 - c) * ⟪y false, u false⟫_ℝ
              + c * (1 - c) / 2 * ‖y false‖ ^ 2 := by
          field_simp; ring
        rw [e2] at h6
        linarith
      simp only [hA0] at h3
      linarith
    show μ • y + (1 - μ) • P y = _
    rw [hPy]

end Tuning
