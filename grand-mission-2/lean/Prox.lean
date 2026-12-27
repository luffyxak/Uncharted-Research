import Projection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp

/-! Functions whose gradient is a prescribed proximal map: `F y = max_p (⟪y,p⟫ - |p|²/2 - A p)` over a convex set. -/

namespace Tuning
open InnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : Set E} {A : E → ℝ}

/-- The proximal point of a convex function `A ≥ 0` on a closed convex set, through its variational inequality. -/
lemma exists_prox [ProperSpace E] (hne : C.Nonempty) (hc : IsClosed C) (hconv : Convex ℝ C)
    (hA : ConvexOn ℝ Set.univ A) (hAc : Continuous A) (hA0 : ∀ w, 0 ≤ A w) (x : E) :
    ∃ p ∈ C, ∀ w ∈ C, A p + ⟪x - p, w - p⟫_ℝ ≤ A w := by
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨φ, hφ⟩ : ∃ φ : E → ℝ, φ = fun p => ‖x - p‖ ^ 2 / 2 + A p := ⟨_, rfl⟩
  have hφc : Continuous φ := by rw [hφ]; fun_prop
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * φ p₀ + 2 := ⟨_, rfl⟩
  have hφ0 : 0 ≤ φ p₀ := by
    have := hA0 p₀
    simp only [hφ]; positivity
  have hcomp : IsCompact (C ∩ Metric.closedBall x R) := (isCompact_closedBall x R).inter_left hc
  have hmem : p₀ ∈ C ∩ Metric.closedBall x R := by
    refine ⟨hp₀, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    have h1 : ‖x - p₀‖ ^ 2 / 2 ≤ φ p₀ := by
      have := hA0 p₀
      simp only [hφ]; linarith
    by_contra hh
    rw [not_le] at hh
    have h2 := mul_self_le_mul_self (by linarith : 0 ≤ R) hh.le
    rw [hR] at h2
    nlinarith [mul_nonneg hφ0 hφ0]
  obtain ⟨p, ⟨hpC, -⟩, hmin⟩ := hcomp.exists_isMinOn ⟨p₀, hmem⟩ hφc.continuousOn
  have hglob : ∀ w ∈ C, φ p ≤ φ w := by
    intro w hw
    by_cases h : w ∈ Metric.closedBall x R
    · exact hmin ⟨hw, h⟩
    · have h1 : φ p ≤ φ p₀ := hmin hmem
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at h
      have h2 : ‖x - w‖ ^ 2 / 2 ≤ φ w := by
        have := hA0 w
        simp only [hφ]; linarith
      have h3 := mul_self_le_mul_self (by linarith : 0 ≤ R) h.le
      rw [hR] at h3
      nlinarith [mul_nonneg hφ0 hφ0]
  refine ⟨p, hpC, fun w hw => ?_⟩
  by_contra hcon
  push_neg at hcon
  set δ : ℝ := A p + ⟪x - p, w - p⟫_ℝ - A w with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set N : ℝ := ‖w - p‖ ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  set t : ℝ := δ / (N + δ + 1) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; linarith
  have hw' : (1 - t) • p + t • w ∈ C := hconv hpC hw (by linarith) ht0.le (by ring)
  have h1 := hglob _ hw'
  have h2 : A ((1 - t) • p + t • w) ≤ (1 - t) • A p + t • A w :=
    hA.2 (Set.mem_univ p) (Set.mem_univ w) (by linarith) ht0.le (by ring)
  have h3 : ‖x - ((1 - t) • p + t • w)‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * t * ⟪x - p, w - p⟫_ℝ + t ^ 2 * N := by
    have : x - ((1 - t) • p + t • w) = (x - p) - t • (w - p) := by module
    rw [this, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  simp only [hφ, h3, smul_eq_mul] at h1 h2
  have h4 : t * δ ≤ t * (t * N / 2) := by rw [hδ]; nlinarith
  have h5 : δ ≤ t * N / 2 := le_of_mul_le_mul_left h4 ht0
  have h6 : t * (N + δ + 1) = δ := by rw [ht]; field_simp
  nlinarith

lemma prox_unique {x p p' : E} (hp : p ∈ C) (h : ∀ w ∈ C, A p + ⟪x - p, w - p⟫_ℝ ≤ A w)
    (hp' : p' ∈ C) (h' : ∀ w ∈ C, A p' + ⟪x - p', w - p'⟫_ℝ ≤ A w) : p = p' := by
  have h1 := h p' hp'
  have h2 := h' p hp
  have h3 : ⟪x - p, p' - p⟫_ℝ + ⟪x - p', p - p'⟫_ℝ = ‖p - p'‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
  have h4 : ‖p - p'‖ ^ 2 ≤ 0 := by linarith
  have h5 : ‖p - p'‖ = 0 := by nlinarith [norm_nonneg (p - p')]
  exact sub_eq_zero.1 (norm_eq_zero.1 h5)

/-- The function with gradient `μ x + (1-μ) P x`, `P` the proximal map, is in the class. -/
lemma isClass_prox {P : E → E} (hP : ∀ x, P x ∈ C)
    (hPv : ∀ x, ∀ w ∈ C, A (P x) + ⟪x - P x, w - P x⟫_ℝ ≤ A w) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    IsClass μ 1 (fun x => μ / 2 * ‖x‖ ^ 2 + (1 - μ) * (⟪x, P x⟫_ℝ - ‖P x‖ ^ 2 / 2 - A (P x)))
      (fun x => μ • x + (1 - μ) • P x) := by
  have key : ∀ x y, 0 ≤ (⟪y, P y⟫_ℝ - ‖P y‖ ^ 2 / 2 - A (P y)) - (⟪x, P x⟫_ℝ - ‖P x‖ ^ 2 / 2 - A (P x))
        - ⟪P x, y - x⟫_ℝ ∧
      (⟪y, P y⟫_ℝ - ‖P y‖ ^ 2 / 2 - A (P y)) - (⟪x, P x⟫_ℝ - ‖P x‖ ^ 2 / 2 - A (P x)) - ⟪P x, y - x⟫_ℝ
        ≤ ‖y - x‖ ^ 2 / 2 := by
    intro x y
    have a1 := hPv y (P x) (hP x)
    have a2 := hPv x (P y) (hP y)
    have a3 := real_inner_self_nonneg (x := P x - P y)
    have a4 := real_inner_self_nonneg (x := (y - P y) - (x - P x))
    simp only [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right] at a1 a2 a3 a4 ⊢
    have c1 := real_inner_comm x y
    have c2 := real_inner_comm x (P x)
    have c3 := real_inner_comm x (P y)
    have c4 := real_inner_comm y (P x)
    have c5 := real_inner_comm y (P y)
    have c6 := real_inner_comm (P x) (P y)
    constructor <;> linarith
  have quad : ∀ x y : E, ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫_ℝ = ‖y - x‖ ^ 2 := by
    intro x y
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
    have c1 := real_inner_comm x y
    linarith
  constructor
  · intro x y
    have h2 := (key x y).1
    have h3 := quad x y
    simp only [inner_add_left, inner_smul_left, conj_trivial]
    nlinarith
  · intro x y
    have h2 := (key x y).2
    have h3 := quad x y
    simp only [inner_add_left, inner_smul_left, conj_trivial]
    nlinarith

/-- A function in the class (`μ > 0`) has a point where the gradient vanishes. -/
lemma IsClass.exists_zero [ProperSpace E] [CompleteSpace E] {μ L : ℝ} {f : E → ℝ} {g : E → E} (h : IsClass μ L f g)
    (hμ : 0 < μ) (hL : 0 ≤ L) : ∃ x, g x = 0 := by
  have hgrad := h.hasGradientAt hμ.le hL
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x => (hgrad x).continuousAt
  set R : ℝ := 2 * ‖g 0‖ / μ with hR
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨p, hp, hmin⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn ⟨0, by simpa using hR0⟩ hcont.continuousOn
  have hglob : ∀ w, f p ≤ f w := by
    intro w
    by_cases hw : w ∈ Metric.closedBall (0 : E) R
    · exact hmin hw
    · have h1 : f p ≤ f 0 := hmin (by simpa using hR0)
      rw [Metric.mem_closedBall, dist_zero_right, not_le, hR, div_lt_iff₀ hμ] at hw
      have h2 := h.lower 0 w
      rw [sub_zero] at h2
      have h3 := neg_le_of_abs_le (abs_real_inner_le_norm (g 0) w)
      nlinarith [norm_nonneg w, norm_nonneg (g 0)]
  refine ⟨p, ?_⟩
  have h1 : IsLocalMin f p := Filter.Eventually.of_forall hglob
  have h2 := h1.hasFDerivAt_eq_zero (hgrad p).hasFDerivAt
  exact (toDual ℝ E).map_eq_zero_iff.1 h2

end
end Tuning
