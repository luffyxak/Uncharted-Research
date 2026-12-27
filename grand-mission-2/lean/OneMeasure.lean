import OneFunction
import Scalar
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic.Push
import Mathlib.Tactic.FunProp

/-! Large momentum: heavy ball multiplies areas by `|β|`, so fast convergence happens on a null set of starts only. -/

namespace Tuning
open MeasureTheory Filter Topology

/-- One heavy-ball step on pairs. -/
def stepMap (g : ℝ → ℝ) (β γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.2, p.2 + β * (p.2 - p.1) - γ * g p.2)

lemma iter_step (g : ℝ → ℝ) (β γ : ℝ) (p : ℝ × ℝ) (t : ℕ) :
    (stepMap g β γ)^[t] p = (hb g β γ p.1 p.2 t, hb g β γ p.1 p.2 (t + 1)) := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    show (hb g β γ p.1 p.2 (n + 1), _) = (hb g β γ p.1 p.2 (n + 1), hb g β γ p.1 p.2 (n + 2))
    rfl

lemma step_measure {g : ℝ → ℝ} (hg : Measurable g) {β : ℝ} (hβ : β ≠ 0) (γ : ℝ) :
    MeasurePreserving (stepMap g β γ) (volume : Measure (ℝ × ℝ)) (ENNReal.ofReal |(-β)⁻¹| • (volume : Measure (ℝ × ℝ))) := by
  have h1 : MeasurePreserving (fun p : ℝ × ℝ => (id p.1, -β * p.2 + (p.1 + β * p.1 - γ * g p.1)))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod (ENNReal.ofReal |(-β)⁻¹| • volume)) := by
    refine MeasurePreserving.skew_product (g := fun a c => -β * c + (a + β * a - γ * g a)) (MeasurePreserving.id _) ?_ ?_
    · show Measurable fun p : ℝ × ℝ => -β * p.2 + (p.1 + β * p.1 - γ * g p.1)
      fun_prop
    · refine Filter.Eventually.of_forall fun a => ?_
      show Measure.map (fun c => -β * c + (a + β * a - γ * g a)) volume = _
      have e : (fun c => -β * c + (a + β * a - γ * g a)) = (fun x => x + (a + β * a - γ * g a)) ∘ (fun c => -β * c) := rfl
      rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left (neg_ne_zero.2 hβ), Measure.map_smul,
        map_add_right_eq_self]
  have h2 : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
  have h3 := h1.comp h2
  have e2 : (fun p : ℝ × ℝ => (id p.1, -β * p.2 + (p.1 + β * p.1 - γ * g p.1))) ∘ Prod.swap = stepMap g β γ := by
    funext p
    simp only [Function.comp, Prod.swap, stepMap, id]
    congr 1; ring
  rw [e2] at h3
  have e3 : (volume : Measure ℝ).prod (ENNReal.ofReal |(-β)⁻¹| • volume) = ENNReal.ofReal |(-β)⁻¹| • (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.prod_smul_right]; rfl
  rw [e3] at h3
  exact h3

lemma iter_measure {g : ℝ → ℝ} (hg : Measurable g) {β : ℝ} (hβ : β ≠ 0) (γ : ℝ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (t : ℕ) :
    volume ((stepMap g β γ)^[t] ⁻¹' S) = ENNReal.ofReal |(-β)⁻¹| ^ t * volume S := by
  have hm : Measurable (stepMap g β γ) := (step_measure hg hβ γ).measurable
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ, Set.preimage_comp, (step_measure hg hβ γ).measure_preimage ((hm.iterate n) hS).nullMeasurableSet,
      Measure.smul_apply, ih, smul_eq_mul, pow_succ]
    ring

/-- Starts from which the iterates are bounded by `C ρ^t` form a null set as soon as `ρ² < |β|`. -/
lemma fast_null {g : ℝ → ℝ} (hg : Measurable g) {β ρ : ℝ} (hρ0 : 0 < ρ) (hβ : ρ ^ 2 < |β|) (γ C : ℝ) :
    volume {p : ℝ × ℝ | ∀ t, |hb g β γ p.1 p.2 t| ≤ C * ρ ^ t} = 0 := by
  have hβ0 : 0 < |β| := lt_trans (by positivity) hβ
  have hβne : β ≠ 0 := abs_pos.1 hβ0
  obtain ⟨D, hD⟩ : ∃ D, D = |C| := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact abs_nonneg C
  -- the bound at time `t`
  have hbound : ∀ t : ℕ, volume {p : ℝ × ℝ | ∀ t, |hb g β γ p.1 p.2 t| ≤ C * ρ ^ t}
      ≤ ENNReal.ofReal (4 * D ^ 2 * ρ * (|β|⁻¹ * ρ ^ 2) ^ t) := by
    intro t
    have hsub : {p : ℝ × ℝ | ∀ t, |hb g β γ p.1 p.2 t| ≤ C * ρ ^ t}
        ⊆ (stepMap g β γ)^[t] ⁻¹' (Set.Icc (-(D * ρ ^ t)) (D * ρ ^ t) ×ˢ Set.Icc (-(D * ρ ^ (t + 1))) (D * ρ ^ (t + 1))) := by
      intro p hp
      rw [Set.mem_preimage, iter_step]
      have hle : ∀ s : ℕ, C * ρ ^ s ≤ D * ρ ^ s := fun s => mul_le_mul_of_nonneg_right (by rw [hD]; exact le_abs_self C) (by positivity)
      exact ⟨abs_le.1 ((hp t).trans (hle t)), abs_le.1 ((hp (t + 1)).trans (hle (t + 1)))⟩
    refine (measure_mono hsub).trans ?_
    rw [iter_measure hg hβne γ (measurableSet_Icc.prod measurableSet_Icc), Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_Icc, ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (by
        have : 0 ≤ D * ρ ^ t := by positivity
        linarith), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have e : |(-β)⁻¹| = |β|⁻¹ := by rw [abs_inv, abs_neg]
    rw [e, mul_pow]
    apply le_of_eq; ring
  have hlim : Tendsto (fun t : ℕ => ENNReal.ofReal (4 * D ^ 2 * ρ * (|β|⁻¹ * ρ ^ 2) ^ t)) atTop (𝓝 0) := by
    have h1 : |β|⁻¹ * ρ ^ 2 < 1 := by rw [inv_mul_lt_iff₀ hβ0]; linarith
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1).const_mul (4 * D ^ 2 * ρ)
    rw [mul_zero] at h2
    have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp h2
    rwa [ENNReal.ofReal_zero] at h3
  exact le_antisymm (ge_of_tendsto' hlim hbound) (zero_le _)

/-- For momentum with `ρ² < |β|` almost every start is slow. -/
lemma slow_pos_of_large {g : ℝ → ℝ} (hg : Measurable g) {β ρ : ℝ} (hρ0 : 0 < ρ) (hβ : ρ ^ 2 < |β|) (γ : ℝ) :
    0 < volume {p : ℝ × ℝ | ∀ C q : ℝ, 0 < q → q < ρ → ∃ t, C * q ^ t < |hb g β γ p.1 p.2 t|} := by
  rw [pos_iff_ne_zero]
  intro h0
  have hU : (Set.univ : Set (ℝ × ℝ)) ⊆ {p : ℝ × ℝ | ∀ C q : ℝ, 0 < q → q < ρ → ∃ t, C * q ^ t < |hb g β γ p.1 p.2 t|} ∪
      ⋃ n : ℕ, {p : ℝ × ℝ | ∀ t, |hb g β γ p.1 p.2 t| ≤ (n : ℝ) * ρ ^ t} := by
    intro p _
    rcases Classical.em (∀ C q : ℝ, 0 < q → q < ρ → ∃ t, C * q ^ t < |hb g β γ p.1 p.2 t|) with h | h
    · exact Or.inl h
    · right
      push_neg at h
      obtain ⟨C, q, hq0, hq, hle⟩ := h
      obtain ⟨n, hn⟩ := exists_nat_ge C
      refine Set.mem_iUnion.2 ⟨n, fun t => (hle t).trans ?_⟩
      exact mul_le_mul hn (pow_le_pow_left₀ hq0.le hq.le t) (by positivity) (Nat.cast_nonneg n)
  have h1 := measure_mono (μ := (volume : Measure (ℝ × ℝ))) hU
  have h2 : volume (⋃ n : ℕ, {p : ℝ × ℝ | ∀ t, |hb g β γ p.1 p.2 t| ≤ (n : ℝ) * ρ ^ t}) = 0 :=
    measure_iUnion_null fun n => fast_null hg hρ0 hβ γ n
  have h3 := (h1.trans (measure_union_le _ _))
  rw [h0, h2, add_zero] at h3
  exact absurd (isOpen_univ.measure_pos (volume : Measure (ℝ × ℝ)) Set.univ_nonempty) (not_lt.2 h3)

end Tuning
