import Block
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Data.Complex.FiniteDimensional

/-! The three-dimensional space of one block (a plane and a height), and heavy ball with prescribed gradients. -/

namespace Tuning
open InnerProductSpace Complex

/-- plane plus height: three real dimensions -/
abbrev W3 := WithLp 2 (ℂ × ℝ)

lemma finrank_W3 : Module.finrank ℝ W3 = 3 := by
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (ℂ × ℝ)), Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]

instance : ProperSpace W3 := FiniteDimensional.proper_real W3

noncomputable def pt (u : ℂ) (y : ℝ) : W3 := (WithLp.equiv 2 (ℂ × ℝ)).symm (u, y)

@[simp] lemma pt_fst (u : ℂ) (y : ℝ) : (pt u y).fst = u := rfl
@[simp] lemma pt_snd (u : ℂ) (y : ℝ) : (pt u y).snd = y := rfl

lemma inner_W3 (u v : W3) : ⟪u, v⟫_ℝ = ⟪u.fst, v.fst⟫_ℝ + u.snd * v.snd := by
  rw [WithLp.prod_inner_apply]; simp [mul_comm]

lemma normsq_W3 (u : W3) : ‖u‖ ^ 2 = ‖u.fst‖ ^ 2 + u.snd ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_W3, real_inner_self_eq_norm_sq]; ring

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Heavy ball with prescribed gradients; `fr G … n` is the iterate after `n` steps, the start is `x₀` at rest. -/
def fr (G : ℕ → E → E) (β γ : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | 1 => x₀ - γ • G 0 x₀
  | (t + 2) => fr G β γ x₀ (t + 1) + β • (fr G β γ x₀ (t + 1) - fr G β γ x₀ t) - γ • G (t + 1) (fr G β γ x₀ (t + 1))

/-- If the prescribed gradients are the true ones along the path, heavy ball from rest follows the path. -/
lemma hb_eq_fr {G : ℕ → E → E} {g : E → E} {β γ : ℝ} {x₀ : E} (h : ∀ t, g (fr G β γ x₀ t) = G t (fr G β γ x₀ t)) (t : ℕ) :
    hb g β γ x₀ x₀ (t + 1) = fr G β γ x₀ t := by
  have : ∀ t, hb g β γ x₀ x₀ (t + 1) = fr G β γ x₀ t ∧ hb g β γ x₀ x₀ (t + 2) = fr G β γ x₀ (t + 1) := by
    intro t
    induction t with
    | zero =>
      refine ⟨rfl, ?_⟩
      simp only [hb, fr, sub_self, smul_zero, add_zero]
      rw [show g x₀ = G 0 x₀ from h 0]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e : hb g β γ x₀ x₀ (n + 1 + 2) = hb g β γ x₀ x₀ (n + 2) + β • (hb g β γ x₀ x₀ (n + 2) - hb g β γ x₀ x₀ (n + 1)) - γ • g (hb g β γ x₀ x₀ (n + 2)) := rfl
      rw [e, ih.1, ih.2, h (n + 1)]; rfl
  exact (this t).1
end

lemma inner_eq (z w : ℂ) : ⟪z, w⟫_ℝ = z.re * w.re + z.im * w.im := by
  rw [Complex.inner]; simp [Complex.mul_re]; ring

lemma inner_rot {x y v : ℂ} (hv : ‖v‖ = 1) : ⟪x * v, y * v⟫_ℝ = ⟪x, y⟫_ℝ := by
  have h : v.re ^ 2 + v.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq v
    rw [hv, Complex.normSq_apply] at this; linarith
  rw [inner_eq, inner_eq]
  simp only [Complex.mul_re, Complex.mul_im]
  linear_combination (x.re * y.re + x.im * y.im) * h

end Tuning
