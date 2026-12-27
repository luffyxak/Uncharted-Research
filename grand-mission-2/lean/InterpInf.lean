import Interp

/-! The interpolation lemma for infinitely many bounded points. -/

namespace Tuning
open InnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma exists_interp_inf [ProperSpace E] {μ B : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) {Y G : ℕ → E} {A r : ℕ → ℝ}
    (hr : ∀ s, 0 ≤ r s) (hA : ∀ s, 0 ≤ A s) (hB1 : ∀ s, A s ≤ B) (hB2 : ∀ s, ‖Y s - G s‖ ≤ B) (hB3 : ∀ s, r s ≤ B)
    (hB4 : ∀ s, ‖G s‖ ≤ B)
    (hc : ∀ s t, s ≠ t → A s + ⟪Y s - G s, G t - G s⟫_ℝ + r s * ‖G t - G s‖ ≤ A t)
    (hz : ∀ s, A s + ⟪Y s - G s, 0 - G s⟫_ℝ + r s * ‖0 - G s‖ ≤ 0) :
    ∃ (f : E → ℝ) (g : E → E), IsClass μ 1 f g ∧ g 0 = 0 ∧
      ∀ s, ∀ y, ‖y - Y s‖ ≤ r s → g y = μ • y + (1 - μ) • G s := by
  have hB0 : 0 ≤ B := (hA 0).trans (hB1 0)
  set M : ℕ → E → ℝ := fun s w => A s + ⟪Y s - G s, w - G s⟫_ℝ + r s * ‖w - G s‖ with hM
  have hbound : ∀ w s, max 0 (M s w) ≤ B + 2 * B * (‖w‖ + B) := by
    intro w s
    have a1 : ‖w - G s‖ ≤ ‖w‖ + B := (norm_sub_le _ _).trans (by linarith [hB4 s])
    have a2 := real_inner_le_norm (Y s - G s) (w - G s)
    have a3 : ‖Y s - G s‖ * ‖w - G s‖ ≤ B * (‖w‖ + B) := mul_le_mul (hB2 s) a1 (norm_nonneg _) hB0
    have a4 : r s * ‖w - G s‖ ≤ B * (‖w‖ + B) := mul_le_mul (hB3 s) a1 (norm_nonneg _) hB0
    have a5 : 0 ≤ B * (‖w‖ + B) := mul_nonneg hB0 (add_nonneg (norm_nonneg _) hB0)
    apply max_le
    · linarith
    · simp only [hM]; linarith [hB1 s]
  have hbdd : ∀ w, BddAbove (Set.range fun s => max 0 (M s w)) := fun w =>
    ⟨_, by rintro _ ⟨s, rfl⟩; exact hbound w s⟩
  set S : E → ℝ := fun w => ⨆ s, max 0 (M s w) with hS
  have p4 : ∀ s w, max 0 (M s w) ≤ S w := fun s w => le_ciSup (hbdd w) s
  have p3 : ∀ w, 0 ≤ S w := fun w => (le_max_left _ _).trans (p4 0 w)
  have p1 : ConvexOn ℝ Set.univ S := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    apply ciSup_le
    intro s
    have h2 := ((convexOn_const 0 convex_univ).sup (convex_cone (Y s - G s) (G s) (hr s) (A s))).2
      (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    refine le_trans h2 ?_
    simp only [smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (p4 s x) ha) (mul_le_mul_of_nonneg_left (p4 s y) hb)
  have hlip : ∀ x y, S x ≤ S y + 2 * B * ‖x - y‖ := by
    intro x y
    apply ciSup_le
    intro s
    have h2 := p4 s y
    have h3 : M s x ≤ M s y + 2 * B * ‖x - y‖ := by
      have e1 : x - G s = (y - G s) + (x - y) := by abel
      have a1 : ⟪Y s - G s, x - G s⟫_ℝ ≤ ⟪Y s - G s, y - G s⟫_ℝ + B * ‖x - y‖ := by
        rw [e1, inner_add_right]
        have := real_inner_le_norm (Y s - G s) (x - y)
        have := mul_le_mul_of_nonneg_right (hB2 s) (norm_nonneg (x - y))
        linarith
      have a2 : r s * ‖x - G s‖ ≤ r s * ‖y - G s‖ + B * ‖x - y‖ := by
        have b1 : ‖x - G s‖ ≤ ‖y - G s‖ + ‖x - y‖ := by rw [e1]; exact norm_add_le _ _
        have b2 := mul_le_mul_of_nonneg_left b1 (hr s)
        have b3 := mul_le_mul_of_nonneg_right (hB3 s) (norm_nonneg (x - y))
        linarith
      simp only [hM]; linarith
    have h4 : 0 ≤ 2 * B * ‖x - y‖ := by positivity
    have h5 := le_max_left 0 (M s y)
    have h6 := le_max_right 0 (M s y)
    exact max_le (by linarith) (by linarith)
  have p2 : Continuous S := by
    apply (LipschitzWith.of_dist_le_mul (K := ⟨2 * B, by positivity⟩) ?_).continuous
    intro x y
    rw [Real.dist_eq, dist_eq_norm, abs_le]
    have a1 := hlip x y
    have a2 := hlip y x
    rw [norm_sub_rev] at a2
    constructor
    · show -(2 * B * ‖x - y‖) ≤ _; linarith
    · show _ ≤ 2 * B * ‖x - y‖; linarith
  choose P hP hPv using fun x => exists_prox (C := (Set.univ : Set E)) Set.univ_nonempty isClosed_univ convex_univ
    p1 p2 p3 x
  refine ⟨_, _, isClass_prox hP hPv h0 h1, ?_, ?_⟩
  · have : P 0 = 0 := by
      refine prox_unique (hP 0) (hPv 0) (Set.mem_univ 0) ?_
      intro w _
      have h2 : S 0 ≤ 0 := ciSup_le fun s => max_le (le_refl _) (hz s)
      have h3 := p3 w
      simp only [sub_zero, inner_zero_left]; linarith
    simp only [this, smul_zero, add_zero]
  · intro s y hy
    have hPy : P y = G s := by
      refine prox_unique (hP y) (hPv y) (Set.mem_univ _) ?_
      intro w _
      have h2 : S (G s) ≤ A s := by
        refine ciSup_le fun t => max_le (hA s) ?_
        by_cases hts : t = s
        · subst hts; simp [hM]
        · exact hc t s hts
      have h3 := (le_max_right _ _).trans (p4 s w)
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

end
end Tuning
