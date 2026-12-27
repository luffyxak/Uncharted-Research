import Prox
import Scalar
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A building block: `f(x) = μ|x|²/2 + (1-μ) h(x)`, `h` the Moreau envelope of `max(0, max_j (⟪p_j,x⟫ - A_j))`.
Where the point `p_j` is the active one, the gradient is `μ x + (1-μ) p_j`. -/

namespace Tuning
open InnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `max(0, max_{j<n} (⟪p_j,w⟫ - A_j))`. -/
noncomputable def phi (P : ℕ → E) (A : ℕ → ℝ) : ℕ → E → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun w => max (phi P A n w) (⟪P n, w⟫_ℝ - A n)

lemma phi_props (P : ℕ → E) (A : ℕ → ℝ) (n : ℕ) :
    ConvexOn ℝ Set.univ (phi P A n) ∧ Continuous (phi P A n) ∧ (∀ w, 0 ≤ phi P A n w) ∧
      (∀ s < n, ∀ w, ⟪P s, w⟫_ℝ - A s ≤ phi P A n w) ∧
      ∀ w b, 0 ≤ b → (∀ s < n, ⟪P s, w⟫_ℝ - A s ≤ b) → phi P A n w ≤ b := by
  induction n with
  | zero => exact ⟨convexOn_const 0 convex_univ, continuous_const, fun _ => le_refl _,
      fun s hs => absurd hs (Nat.not_lt_zero s), fun _ _ h _ => h⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    have hc : ConvexOn ℝ Set.univ (fun w : E => ⟪P n, w⟫_ℝ - A n) := by
      refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
      simp only [inner_add_right, inner_smul_right, smul_eq_mul]
      have : A n = a * A n + b * A n := by rw [← add_mul, hab, one_mul]
      linarith
    refine ⟨i1.sup hc, i2.max (by fun_prop), fun w => (i3 w).trans (le_max_left _ _), ?_, ?_⟩
    · intro s hs w
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
      · exact (i4 s h w).trans (le_max_left _ _)
      · exact le_max_right _ _
    · intro w b h1 h2
      exact max_le (i5 w b h1 fun s hs => h2 s (by omega)) (h2 n (by omega))

/-- **Block lemma.** -/
theorem exists_block [ProperSpace E] {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (P : ℕ → E) (A : ℕ → ℝ) (n : ℕ) (hA : ∀ s < n, 0 ≤ A s) :
    ∃ (f : E → ℝ) (g : E → E), IsClass μ 1 f g ∧ f 0 = 0 ∧ g 0 = 0 ∧ (∀ x, 0 ≤ f x) ∧
      ∀ s < n, ∀ x, (∀ j < n, ⟪x - P s, P j⟫_ℝ - A j ≤ ⟪x - P s, P s⟫_ℝ - A s) → 0 ≤ ⟪x - P s, P s⟫_ℝ - A s →
        g x = μ • x + (1 - μ) • P s ∧ f x = μ / 2 * ‖x‖ ^ 2 + (1 - μ) * (⟪x, P s⟫_ℝ - ‖P s‖ ^ 2 / 2 - A s) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := phi_props P A n
  choose R hR hRv using fun x => exists_prox (C := (Set.univ : Set E)) Set.univ_nonempty isClosed_univ convex_univ p1 p2 p3 x
  -- the conjugate side, class `0, 1`
  have hF := isClass_prox (μ := 0) hR hRv (le_refl _) zero_le_one
  have quad : ∀ x y : E, ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫_ℝ = ‖y - x‖ ^ 2 := by
    intro x y
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
    have c1 := real_inner_comm x y
    linarith
  set H : E → ℝ := fun x => ‖x‖ ^ 2 / 2 - (⟪x, R x⟫_ℝ - ‖R x‖ ^ 2 / 2 - phi P A n (R x)) with hH
  have key : ∀ x y, 0 ≤ H y - H x - ⟪x - R x, y - x⟫_ℝ ∧ H y - H x - ⟪x - R x, y - x⟫_ℝ ≤ ‖y - x‖ ^ 2 / 2 := by
    intro x y
    have a1 := hF.lower x y
    have a2 := hF.upper x y
    have a3 := quad x y
    simp only [zero_div, zero_mul, zero_add, zero_smul, sub_zero, one_mul, one_smul] at a1 a2
    simp only [hH]
    rw [inner_sub_left]
    constructor <;> linarith
  have hR0 : R 0 = 0 := by
    refine prox_unique (hR 0) (hRv 0) (Set.mem_univ 0) ?_
    intro w _
    have h2 : phi P A n 0 ≤ 0 := p5 0 0 (le_refl _) fun s hs => by simpa using hA s hs
    have h3 := p3 w
    simp only [sub_zero, inner_zero_left]; linarith
  have hphi0 : phi P A n 0 = 0 := le_antisymm (p5 0 0 (le_refl _) fun s hs => by simpa using hA s hs) (p3 0)
  have hH0 : H 0 = 0 := by simp [hH, hR0, hphi0]
  refine ⟨fun x => μ / 2 * ‖x‖ ^ 2 + (1 - μ) * H x, fun x => μ • x + (1 - μ) • (x - R x), ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro x y
      have h2 := (key x y).1
      have h3 := congrArg (fun z => μ / 2 * z) (quad x y)
      have h4 := mul_nonneg (sub_nonneg.2 h1) h2
      simp only [inner_add_left, inner_smul_left, conj_trivial] at h3 h4 ⊢
      linear_combination h4 - h3
    · intro x y
      have h2 := (key x y).2
      have h3 := congrArg (fun z => μ / 2 * z) (quad x y)
      have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h1)
      simp only [inner_add_left, inner_smul_left, conj_trivial] at h3 h4 ⊢
      linear_combination h4 + h3
  · simp [hH0]
  · simp [hR0]
  · intro x
    have h2 := (key 0 x).1
    rw [hH0, hR0] at h2
    simp only [sub_zero, inner_zero_left] at h2
    have : 0 ≤ 1 - μ := by linarith
    positivity
  · intro s hs x hx hx0
    have hv : phi P A n (x - P s) = ⟪x - P s, P s⟫_ℝ - A s := by
      apply le_antisymm
      · exact p5 _ _ hx0 fun j hj => by rw [real_inner_comm]; exact hx j hj
      · have := p4 s hs (x - P s)
        rwa [real_inner_comm] at this
    have hRx : R x = x - P s := by
      refine prox_unique (hR x) (hRv x) (Set.mem_univ _) ?_
      intro w _
      have h4 := p4 s hs w
      rw [hv, sub_sub_cancel, inner_sub_right, real_inner_comm (P s) (x - P s)] 
      linarith
    refine ⟨by simp only [hRx, sub_sub_cancel], ?_⟩
    simp only [hH, hRx, hv]
    congr 2
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
    have c1 := real_inner_comm x (P s)
    linarith

end
end Tuning
