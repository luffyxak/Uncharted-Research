import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-! A nondecreasing 1-Lipschitz function on the line with prescribed values on windows. -/

namespace Tuning

lemma exists_windows {ι : Type*} [Nonempty ι] (c r v : ι → ℝ) {M : ℝ} (hb : ∀ i, -M ≤ v i)
    (hcompat : ∀ i j x, |x - c j| ≤ r j → v j ≤ v i + max 0 (x - c i - r i)) :
    ∃ h : ℝ → ℝ, (∀ j x, |x - c j| ≤ r j → h x = v j) ∧ ∀ x y, x ≤ y → h x ≤ h y ∧ h y - h x ≤ y - x := by
  have hbdd : ∀ x, BddBelow (Set.range fun i => v i + max 0 (x - c i - r i)) := by
    intro x
    refine ⟨-M, ?_⟩
    rintro _ ⟨i, rfl⟩
    have := le_max_left 0 (x - c i - r i)
    simp only
    linarith [hb i]
  refine ⟨fun x => ⨅ i, (v i + max 0 (x - c i - r i)), ?_, ?_⟩
  · intro j x hx
    apply le_antisymm
    · refine (ciInf_le (hbdd x) j).trans ?_
      have h1 := (abs_le.1 hx).2
      rw [max_eq_left (by linarith)]; linarith
    · exact le_ciInf fun i => hcompat i j x hx
  · intro x y hxy
    constructor
    · refine le_ciInf fun i => (ciInf_le (hbdd x) i).trans ?_
      have := max_le_max (le_refl (0 : ℝ)) (by linarith : x - c i - r i ≤ y - c i - r i)
      linarith
    · rw [sub_le_iff_le_add]
      have : (⨅ i, (v i + max 0 (y - c i - r i))) - (y - x) ≤ ⨅ i, (v i + max 0 (x - c i - r i)) := by
        refine le_ciInf fun i => ?_
        have h1 := ciInf_le (hbdd y) i
        have h2 : max 0 (y - c i - r i) ≤ max 0 (x - c i - r i) + (y - x) := by
          apply max_le
          · linarith [le_max_left 0 (x - c i - r i)]
          · linarith [le_max_right 0 (x - c i - r i)]
        simp only at h1
        linarith
      simp only at this ⊢
      linarith

/-- The function whose derivative is `μ x + (1-μ) h x`. -/
lemma exists_primitive {h : ℝ → ℝ} (hh : ∀ x y, x ≤ y → h x ≤ h y ∧ h y - h x ≤ y - x) (μ : ℝ) :
    ∃ f : ℝ → ℝ, ∀ x, HasDerivAt f (μ * x + (1 - μ) * h x) x := by
  have hlip : LipschitzWith 1 h := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h1 | h1
    · obtain ⟨a, b⟩ := hh x y h1
      rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm x y, abs_of_nonneg (by linarith)]; exact b
    · obtain ⟨a, b⟩ := hh y x h1
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact b
  have hcont : Continuous fun x => μ * x + (1 - μ) * h x :=
    (continuous_const.mul continuous_id).add (continuous_const.mul hlip.continuous)
  exact ⟨fun u => ∫ x in (0 : ℝ)..u, (μ * x + (1 - μ) * h x), fun x => (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt⟩

end Tuning
