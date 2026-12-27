import Prox
import Scalar

/-! A smooth strongly convex function with prescribed gradients on small balls around finitely many points. -/

namespace Tuning.Const
open InnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Maximum of zero and the first `n` functions of a family. -/
noncomputable def maxz (M : ℕ → E → ℝ) : ℕ → E → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun w => max (maxz M n w) (M n w)

lemma maxz_props {M : ℕ → E → ℝ} (hM : ∀ s, ConvexOn ℝ Set.univ (M s)) (hMc : ∀ s, Continuous (M s)) (n : ℕ) :
    ConvexOn ℝ Set.univ (maxz M n) ∧ Continuous (maxz M n) ∧ (∀ w, 0 ≤ maxz M n w) ∧
      (∀ s < n, ∀ w, M s w ≤ maxz M n w) ∧
      ∀ w b, 0 ≤ b → (∀ s < n, M s w ≤ b) → maxz M n w ≤ b := by
  induction n with
  | zero => exact ⟨convexOn_const 0 convex_univ, continuous_const, fun _ => le_refl _,
      fun s hs => absurd hs (Nat.not_lt_zero s), fun _ _ h _ => h⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    refine ⟨i1.sup (hM n), i2.max (hMc n), fun w => (i3 w).trans (le_max_left _ _), ?_, ?_⟩
    · intro s hs w
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
      · exact (i4 s h w).trans (le_max_left _ _)
      · exact le_max_right _ _
    · intro w b h1 h2
      exact max_le (i5 w b h1 fun s hs => h2 s (by omega)) (h2 n (by omega))

lemma convex_cone (u G : E) {r : ℝ} (hr : 0 ≤ r) (d : ℝ) :
    ConvexOn ℝ Set.univ (fun w : E => d + ⟪u, w - G⟫_ℝ + r * ‖w - G‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 : a • x + b • y - G = a • (x - G) + b • (y - G) := by
    have : G = a • G + b • G := by rw [← add_smul, hab, one_smul]
    nth_rewrite 1 [this]; module
  show d + ⟪u, a • x + b • y - G⟫_ℝ + r * ‖a • x + b • y - G‖ ≤ _
  rw [h1, inner_add_right, inner_smul_right, inner_smul_right]
  have h2 := norm_add_le (a • (x - G)) (b • (y - G))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h2
  have h3 : d = a * d + b * d := by rw [← add_mul, hab, one_mul]
  have h4 := mul_le_mul_of_nonneg_left h2 hr
  simp only [smul_eq_mul]
  linarith

/-- **Interpolation with room.** Points `Y s`, wanted gradients `G s`, values `A s`, radii `r s`. -/
lemma exists_interp [ProperSpace E] {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) {n : ℕ} {Y G : ℕ → E} {A r : ℕ → ℝ}
    (hr : ∀ s, 0 ≤ r s) (hA : ∀ s < n, 0 ≤ A s)
    (hc : ∀ s < n, ∀ t < n, s ≠ t → A s + ⟪Y s - G s, G t - G s⟫_ℝ + r s * ‖G t - G s‖ ≤ A t)
    (hz : ∀ s < n, A s + ⟪Y s - G s, 0 - G s⟫_ℝ + r s * ‖0 - G s‖ ≤ 0) :
    ∃ (f : E → ℝ) (g : E → E), IsClass μ 1 f g ∧ g 0 = 0 ∧
      ∀ s < n, ∀ y, ‖y - Y s‖ ≤ r s → g y = μ • y + (1 - μ) • G s := by
  set M : ℕ → E → ℝ := fun s w => A s + ⟪Y s - G s, w - G s⟫_ℝ + r s * ‖w - G s‖ with hM
  obtain ⟨p1, p2, p3, p4, p5⟩ := maxz_props (M := M) (fun s => convex_cone _ _ (hr s) _)
    (fun s => by simp only [hM]; fun_prop) n
  choose P hP hPv using fun x => exists_prox (C := (Set.univ : Set E)) Set.univ_nonempty isClosed_univ convex_univ
    p1 p2 p3 x
  refine ⟨_, _, isClass_prox hP hPv h0 h1, ?_, ?_⟩
  · have : P 0 = 0 := by
      refine prox_unique (hP 0) (hPv 0) (Set.mem_univ 0) ?_
      intro w _
      have h2 : maxz M n 0 ≤ 0 := p5 0 0 (le_refl _) fun s hs => hz s hs
      have h3 := p3 w
      simp only [sub_zero, inner_zero_left]; linarith
    simp only [this, smul_zero, add_zero]
  · intro s hs y hy
    have hPy : P y = G s := by
      refine prox_unique (hP y) (hPv y) (Set.mem_univ _) ?_
      intro w _
      have h2 : maxz M n (G s) ≤ A s := by
        refine p5 _ _ (hA s hs) ?_
        intro t ht
        by_cases hts : t = s
        · subst hts; simp [hM]
        · exact hc t ht s hs hts
      have h3 := p4 s hs w
      have h4 : ⟪y - G s, w - G s⟫_ℝ ≤ ⟪Y s - G s, w - G s⟫_ℝ + r s * ‖w - G s‖ := by
        have e : y - G s = (Y s - G s) + (y - Y s) := by abel
        rw [e, inner_add_left]
        have h5 := real_inner_le_norm (y - Y s) (w - G s)
        have h6 := mul_le_mul_of_nonneg_right hy (norm_nonneg (w - G s))
        linarith
      simp only [hM] at h3
      linarith
    show μ • y + (1 - μ) • P y = _
    rw [hPy]

/-- Rescaling a function: the start can be given any length. -/
lemma isClass_scale {μ L w : ℝ} (hw : 0 < w) {f : E → ℝ} {g : E → E} (h : IsClass μ L f g) :
    IsClass μ L (fun x => w ^ 2 * f (w⁻¹ • x)) (fun x => w • g (w⁻¹ • x)) := by
  have key : ∀ x y : E, w ^ 2 * f (w⁻¹ • y) - w ^ 2 * f (w⁻¹ • x) - ⟪w • g (w⁻¹ • x), y - x⟫_ℝ
      = w ^ 2 * (f (w⁻¹ • y) - f (w⁻¹ • x) - ⟪g (w⁻¹ • x), w⁻¹ • y - w⁻¹ • x⟫_ℝ) := by
    intro x y
    rw [← smul_sub, inner_smul_left, inner_smul_right, conj_trivial]
    field_simp; ring
  have nrm : ∀ x y : E, w ^ 2 * ‖w⁻¹ • y - w⁻¹ • x‖ ^ 2 = ‖y - x‖ ^ 2 := by
    intro x y
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  constructor
  · intro x y
    have := mul_le_mul_of_nonneg_left (h.lower (w⁻¹ • x) (w⁻¹ • y)) (sq_nonneg w)
    show _ ≤ w ^ 2 * f (w⁻¹ • y) - w ^ 2 * f (w⁻¹ • x) - ⟪w • g (w⁻¹ • x), y - x⟫_ℝ
    rw [key, ← nrm]; linarith
  · intro x y
    have := mul_le_mul_of_nonneg_left (h.upper (w⁻¹ • x) (w⁻¹ • y)) (sq_nonneg w)
    show w ^ 2 * f (w⁻¹ • y) - w ^ 2 * f (w⁻¹ • x) - ⟪w • g (w⁻¹ • x), y - x⟫_ℝ ≤ _
    rw [key, ← nrm]; linarith

omit [InnerProductSpace ℝ E] in
lemma hb_scale [Module ℝ E] {w : ℝ} (hw : w ≠ 0) (g : E → E) (β γ : ℝ) (a b : E) (t : ℕ) :
    hb (fun x => w • g (w⁻¹ • x)) β γ (w • a) (w • b) t = w • hb g β γ a b t := by
  have : ∀ t, hb (fun x => w • g (w⁻¹ • x)) β γ (w • a) (w • b) t = w • hb g β γ a b t ∧
      hb (fun x => w • g (w⁻¹ • x)) β γ (w • a) (w • b) (t + 1) = w • hb g β γ a b (t + 1) := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show hb (fun x => w • g (w⁻¹ • x)) β γ (w • a) (w • b) (n + 2) = w • hb g β γ a b (n + 2)
      simp only [hb]
      rw [ih.1, ih.2, inv_smul_smul₀ hw]
      module
  exact (this t).1

end
end Tuning.Const
