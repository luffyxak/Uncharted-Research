import Cycle
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Cardinality

/-! The two-term linear recursion of heavy ball on a quadratic: uniform decay, and distinct positions for a generic curvature. -/

namespace Tuning
open Polynomial

/-- Energy of a two-term recursion. -/
noncomputable def W (l : ℝ) (u : ℕ → ℂ) (t : ℕ) : ℝ := (1 - l) * ‖u (t + 1) - u t‖ ^ 2 + l * ‖u (t + 1)‖ ^ 2

lemma W_succ_le {l β θ : ℝ} (hθl : θ ≤ l) (hl : 0 ≤ l) (hβ : β ^ 2 ≤ (1 - l) * (1 - θ)) {u : ℕ → ℂ} {t : ℕ}
    (hu : u (t + 2) = u (t + 1) + (β • (u (t + 1) - u t) - l • u (t + 1))) :
    W l u (t + 1) ≤ (1 - θ) * W l u t := by
  unfold W
  rw [show t + 1 + 1 = t + 2 from rfl, hu, add_sub_cancel_left]
  generalize u (t + 1) - u t = d
  generalize u (t + 1) = e
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have h1 : 0 ≤ ((1 - l) * (1 - θ) - β ^ 2) * (d.re ^ 2 + d.im ^ 2) := by
    apply mul_nonneg (by linarith); positivity
  have h2 : 0 ≤ l * (l - θ) * (e.re ^ 2 + e.im ^ 2) :=
    mul_nonneg (mul_nonneg hl (by linarith)) (by positivity)
  linarith

lemma W_le {l β θ : ℝ} (hθl : θ ≤ l) (hl : 0 ≤ l) (hθ1 : θ ≤ 1) (hβ : β ^ 2 ≤ (1 - l) * (1 - θ)) {u : ℕ → ℂ} {n : ℕ}
    (hu : ∀ t, n ≤ t → u (t + 2) = u (t + 1) + (β • (u (t + 1) - u t) - l • u (t + 1))) (t : ℕ) :
    W l u (n + t) ≤ (1 - θ) ^ t * W l u n := by
  induction t with
  | zero => simp
  | succ k ih =>
    refine (W_succ_le hθl hl hβ (hu (n + k) (by omega))).trans ?_
    rw [pow_succ']
    calc (1 - θ) * W l u (n + k) ≤ (1 - θ) * ((1 - θ) ^ k * W l u n) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = _ := by ring

lemma norm_le_of_W {l m : ℝ} {u : ℕ → ℂ} {t : ℕ} (hl0 : 0 < l) (hl1 : l ≤ 1) (hm : 0 ≤ m)
    (h : W l u t ≤ l * m ^ 2) : ‖u (t + 1)‖ ≤ m := by
  unfold W at h
  have h2 : 0 ≤ (1 - l) * ‖u (t + 1) - u t‖ ^ 2 := mul_nonneg (by linarith) (by positivity)
  have h3 : l * ‖u (t + 1)‖ ^ 2 ≤ l * m ^ 2 := by linarith
  exact le_of_sq_le_sq (le_of_mul_le_mul_left h3 hl0) hm

lemma W_bound {l R : ℝ} {u : ℕ → ℂ} {t : ℕ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (h0 : ‖u t‖ ≤ R) (h1 : ‖u (t + 1)‖ ≤ R) : W l u t ≤ 5 * R ^ 2 := by
  unfold W
  have hR : 0 ≤ R := (norm_nonneg _).trans h0
  have a2 : ‖u (t + 1) - u t‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
  have a3 : ‖u (t + 1) - u t‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a2 2
  have a4 : ‖u (t + 1)‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have b1 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ 1 - l)
  have b2 := mul_le_mul_of_nonneg_left a4 hl0
  have b3 : 0 ≤ l * R ^ 2 := by positivity
  have b4 : 0 ≤ (1 - l) * R ^ 2 := mul_nonneg (by linarith) (by positivity)
  nlinarith

/-- What the region gives for curvature `k` between `μ` and `2μ`. -/
lemma region_facts {μ k β γ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) (hp : (β, γ) ∈ region μ)
    (hk1 : μ ≤ k) (hk2 : k ≤ 2 * μ) :
    317 * μ ^ 2 ≤ γ * k ∧ γ * k ≤ 1 ∧ β ^ 2 ≤ (1 - γ * k) * (1 - μ ^ 2) := by
  obtain ⟨e1, e2, e3⟩ := hp
  simp only at e1 e2 e3
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 317 * μ ≤ γ := by linarith
  have hγ4 : γ ≤ 4 := by linarith
  have hβ0 : 6 / 10 ≤ β := by linarith
  have a1 : γ * μ ≤ γ * k := mul_le_mul_of_nonneg_left hk1 hγ0.le
  have a2 : 317 * μ * μ ≤ γ * μ := mul_le_mul_of_nonneg_right hγ1 h0.le
  have a3 : γ * k ≤ 4 * (2 * μ) := mul_le_mul hγ4 hk2 (by linarith) (by norm_num)
  have a4 : 35.67 * μ * (1 + β) ≤ (1 - β) * (1 + β) := mul_le_mul_of_nonneg_right e1 (by linarith)
  have a5 : μ * (6 / 10) ≤ μ * β := mul_le_mul_of_nonneg_left hβ0 h0.le
  have a6 : μ * μ ≤ 1 / 1000 * μ := mul_le_mul_of_nonneg_right h1 h0.le
  have hk0 : 0 < k := by linarith
  have a7 : 0 ≤ γ * k * μ ^ 2 := by positivity
  refine ⟨by linarith, by linarith, ?_⟩
  linarith

/-- The heavy-ball iterates from rest at 1 on `λx²/2`, as polynomials in `λ`. -/
noncomputable def Rp (β γ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | (t + 2) => (C (-γ) * X + C (1 + β)) * Rp β γ (t + 1) - C β * Rp β γ t

lemma degree_Rp {β γ : ℝ} (hγ : γ ≠ 0) (t : ℕ) :
    (Rp β γ (t + 1)).degree = t ∧ (Rp β γ t).degree < ((t + 1 : ℕ) : WithBot ℕ) := by
  induction t with
  | zero =>
    constructor
    · show (1 : ℝ[X]).degree = _
      simp
    · show (1 : ℝ[X]).degree < _
      simp
  | succ n ih =>
    have h1 : (Rp β γ (n + 1)).degree < ((n + 1 + 1 : ℕ) : WithBot ℕ) := by
      rw [ih.1]; exact_mod_cast (by omega : n < n + 1 + 1)
    refine ⟨?_, h1⟩
    show ((C (-γ) * X + C (1 + β)) * Rp β γ (n + 1) - C β * Rp β γ n).degree = _
    have h2 : ((C (-γ) * X + C (1 + β)) * Rp β γ (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_mul, degree_linear (neg_ne_zero.2 hγ), ih.1]
      push_cast; ring
    have h3 : (C β * Rp β γ n).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt ?_ ih.2
      by_cases hβ : β = 0
      · simp [hβ]
      · rw [degree_C_mul hβ]
    rw [degree_sub_eq_left_of_degree_lt (by rw [h2]; exact h3), h2]

/-- For some curvature in `(μ, 2μ)` all positions from time 1 on are distinct and nonzero. -/
lemma exists_generic {μ β γ : ℝ} (h0 : 0 < μ) (hγ : γ ≠ 0) :
    ∃ k, μ < k ∧ k < 2 * μ ∧ (∀ s t, s < t → (Rp β γ (s + 1)).eval k ≠ (Rp β γ (t + 1)).eval k) ∧
      ∀ t, (Rp β γ (t + 1)).eval k ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hsub : Set.Ioo μ (2 * μ) ⊆ (⋃ st : {st : ℕ × ℕ // st.1 < st.2},
        {x | IsRoot (Rp β γ (st.1.1 + 1) - Rp β γ (st.1.2 + 1)) x}) ∪ ⋃ t : ℕ, {x | IsRoot (Rp β γ (t + 1)) x} := by
    intro k hk
    by_cases h : ∀ s t, s < t → (Rp β γ (s + 1)).eval k ≠ (Rp β γ (t + 1)).eval k
    · obtain ⟨t, ht⟩ := hcon k hk.1 hk.2 h
      exact Or.inr (Set.mem_iUnion.2 ⟨t, ht⟩)
    · push_neg at h
      obtain ⟨s, t, hst, he⟩ := h
      refine Or.inl (Set.mem_iUnion.2 ⟨⟨(s, t), hst⟩, ?_⟩)
      show eval k _ = 0
      rw [eval_sub, he, sub_self]
  have hcount : (Set.Ioo μ (2 * μ)).Countable := by
    refine Set.Countable.mono hsub ((Set.countable_iUnion fun st => ?_).union (Set.countable_iUnion fun t => ?_))
    · refine (finite_setOf_isRoot ?_).countable
      intro h
      have h1 := congrArg degree (sub_eq_zero.1 h)
      rw [(degree_Rp hγ st.1.1).1, (degree_Rp hγ st.1.2).1] at h1
      have h2 : st.1.1 = st.1.2 := by exact_mod_cast h1
      exact absurd h2 (Nat.ne_of_lt st.2)
    · refine (finite_setOf_isRoot ?_).countable
      intro h
      have h1 := (degree_Rp (β := β) hγ t).1
      rw [h, degree_zero] at h1
      exact absurd h1 (WithBot.bot_ne_coe)
  have h1 := Cardinal.le_aleph0_iff_set_countable.2 hcount
  rw [Cardinal.mk_Ioo_real (by linarith)] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)

lemma hb_eq_Rp (β γ k : ℝ) (L : ℂ) (t : ℕ) :
    hb (fun x : ℂ => k • x) β γ L L t = ((Rp β γ t).eval k : ℝ) • L := by
  have : ∀ t, hb (fun x : ℂ => k • x) β γ L L t = ((Rp β γ t).eval k : ℝ) • L ∧
      hb (fun x : ℂ => k • x) β γ L L (t + 1) = ((Rp β γ (t + 1)).eval k : ℝ) • L := by
    intro t
    induction t with
    | zero => exact ⟨by simp [hb, Rp], by simp [hb, Rp]⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show hb (fun x : ℂ => k • x) β γ L L (n + 2) = ((Rp β γ (n + 2)).eval k : ℝ) • L
      simp only [hb]
      rw [ih.1, ih.2]
      simp only [Rp, eval_sub, eval_mul, eval_add, eval_C, eval_X, Complex.real_smul]
      push_cast; ring
  exact (this t).1

end Tuning
