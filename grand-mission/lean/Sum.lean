import Scalar
import Projection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Orthogonal sums: heavy ball runs every summand separately with the same two parameters. -/

namespace Tuning
open InnerProductSpace

section sum
variable {ι : Type} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal sum of vector fields. -/
noncomputable def dsum (g : ι → E → E) (x : PiLp 2 (fun _ : ι => E)) : PiLp 2 (fun _ : ι => E) :=
  (WithLp.equiv 2 (ι → E)).symm (fun i => g i (x i))

omit [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma dsum_apply (g : ι → E → E) (x : PiLp 2 (fun _ : ι => E)) (i : ι) : dsum g x i = g i (x i) := rfl

omit [Fintype ι] in
/-- Heavy ball on an orthogonal sum runs every summand separately, with the same parameters. -/
lemma hb_dsum (g : ι → E → E) (β γ : ℝ) (x₀ x₁ : PiLp 2 (fun _ : ι => E)) (i : ι) (t : ℕ) :
    hb (dsum g) β γ x₀ x₁ t i = hb (g i) β γ (x₀ i) (x₁ i) t := by
  have : ∀ t, hb (dsum g) β γ x₀ x₁ t i = hb (g i) β γ (x₀ i) (x₁ i) t ∧
      hb (dsum g) β γ x₀ x₁ (t + 1) i = hb (g i) β γ (x₀ i) (x₁ i) (t + 1) := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show hb (dsum g) β γ x₀ x₁ (n + 2) i = hb (g i) β γ (x₀ i) (x₁ i) (n + 2)
      simp only [hb, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, dsum_apply]
      rw [ih.1, ih.2]
  exact (this t).1

lemma isClass_dsum {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E} (h : ∀ i, IsClass μ L (f i) (g i)) :
    IsClass μ L (fun x : PiLp 2 (fun _ : ι => E) => ∑ i, f i (x i)) (dsum g) := by
  constructor
  · intro x y
    rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => (h i).lower (x i) (y i)
  · intro x y
    rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => (h i).upper (x i) (y i)

end sum

end Tuning
