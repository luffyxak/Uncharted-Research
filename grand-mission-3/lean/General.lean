import Quad
import Projection

/-! Every condition number: one quadratic makes heavy ball need at least `(2/3) κ (1-β)/γ` steps to reach 0.1% of the gap. -/

namespace Tuning

/-- momentum in `[0,1]`: the first iterates move at most ballistically -/
lemma q_ballistic {β g : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hg : 0 ≤ g) {N : ℕ} (hN : g * (N : ℝ) ^ 2 ≤ 2) :
    ∀ n ≤ N, 1 - g * (n : ℝ) ^ 2 / 2 ≤ q β g n ∧ q β g n ≤ 1 ∧ 0 ≤ q β g n - q β g (n + 1) ∧ q β g n - q β g (n + 1) ≤ g * n := by
  intro n
  induction n with
  | zero => intro _; simp [q]
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    have hnN : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hn
    have e : q β g (n + 1) - q β g (n + 1 + 1) = β * (q β g n - q β g (n + 1)) + g * q β g (n + 1) := by rw [show n + 1 + 1 = n + 2 from rfl, q_two]; ring
    have l1 : 1 - g * ((n + 1 : ℕ) : ℝ) ^ 2 / 2 ≤ q β g (n + 1) := by push_cast; nlinarith
    have l0 : 0 ≤ q β g (n + 1) := by
      have : g * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ g * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnN 2) hg
      linarith
    have l2 : q β g (n + 1) ≤ 1 := by linarith
    refine ⟨l1, l2, ?_, ?_⟩
    · rw [e]; exact add_nonneg (mul_nonneg hβ h3) (mul_nonneg hg l0)
    · rw [e]
      have a1 := mul_le_mul_of_nonneg_right hβ1 h3
      have a2 := mul_le_mul_of_nonneg_left l2 hg
      push_cast; linarith

lemma pow_lower {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) {n : ℕ} (hn : (n : ℝ) * x ≤ 4 / 3) : 1 / 16 ≤ (1 - x) ^ n := by
  have h1 : Real.exp (-(2 * x)) ≤ 1 - x := by
    have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
    have h3 : -(2 * x) ≤ 1 - (1 - x)⁻¹ := by
      have : (1 - x)⁻¹ ≤ 1 + 2 * x := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      linarith
    calc Real.exp (-(2 * x)) ≤ Real.exp (Real.log (1 - x)) := Real.exp_le_exp.2 (h3.trans h2)
      _ = 1 - x := Real.exp_log (by linarith)
  have h4 : Real.exp (-(8 / 3)) ≤ (1 - x) ^ n := by
    calc Real.exp (-(8 / 3)) ≤ Real.exp (n * -(2 * x)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-(2 * x)) ^ n := by rw [Real.exp_nat_mul]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 n
  refine le_trans ?_ h4
  calc (1 / 16 : ℝ) ≤ (1 + -(1 / 30)) ^ 80 := by norm_num
    _ ≤ Real.exp (-(1 / 30)) ^ 80 := pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp (-(1 / 30)); linarith) 80
    _ = Real.exp (-(8 / 3)) := by rw [← Real.exp_nat_mul]; norm_num

/-- the scalar statement: `a = 1-β`, `μ = 1/κ`; if `n γ μ ≤ (2/3) a` then the value is still above `1/1000` of the start -/
lemma q_general {μ β γ : ℝ} (hμ : 0 < μ) (hβ : 0 ≤ β) (hβ1 : β < 1) (hγ : 4 * γ * μ ≤ 1 - β) {n : ℕ} (hn : 3 * (n : ℝ) * γ * μ ≤ 2 * (1 - β)) :
    1 / 1000 < q β (γ * μ) n ^ 2 := by
  rcases le_or_lt γ 0 with h0 | h0
  · have := q_neg_step hβ (mul_nonpos_of_nonpos_of_nonneg h0 hμ.le) n
    nlinarith
  have ha : 0 < 1 - β := by linarith
  have hg : 0 < γ * μ := mul_pos h0 hμ
  -- `x = 2 γ μ / (1-β)` is twice the slow rate
  set x := 2 * (γ * μ) / (1 - β) with hx
  have hxa : x * (1 - β) = 2 * (γ * μ) := by rw [hx]; field_simp
  have x0 : 0 < x := by positivity
  have x1 : x ≤ 1 / 2 := by rw [hx, div_le_iff₀ ha]; linarith
  have hnx : (n : ℝ) * x ≤ 4 / 3 := by
    have : (n : ℝ) * x * (1 - β) ≤ 4 / 3 * (1 - β) := by rw [mul_assoc, hxa]; linarith
    exact le_of_mul_le_mul_right this ha
  rcases le_or_lt (2 * x) (1 - β) with h1 | h1
  · -- a slow real mode
    have h2 := q_slow (β := β) (g := γ * μ) (ρ := 1 - x) hβ (by linarith) (by linarith) (by
      have h3 : (1 - x) ^ 2 - (1 + β - γ * μ) * (1 - x) + β = -(x * (1 - β - x)) + γ * μ * (1 - x) := by ring
      have h4 : γ * μ = x * (1 - β) / 2 := by linarith
      rw [h3, h4]
      nlinarith [mul_nonneg x0.le (by linarith : 0 ≤ 1 - β - 2 * x), mul_pos x0 (mul_pos ha x0)]) n
    have h5 := (pow_lower x0.le x1 hnx).trans h2
    nlinarith
  · -- tiny steps
    have h2 : γ * μ * (n : ℝ) ^ 2 ≤ 16 / 9 := by
      have h3 : γ * μ ≤ x * x := by nlinarith
      calc γ * μ * (n : ℝ) ^ 2 ≤ x * x * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
        _ = (n * x) ^ 2 := by ring
        _ ≤ (4 / 3) ^ 2 := pow_le_pow_left₀ (by positivity) hnx 2
        _ = _ := by norm_num
    have h4 := (q_ballistic hβ hβ1.le hg.le (N := n) (by linarith) n le_rfl).1
    have h5 : 1 / 9 ≤ q β (γ * μ) n := by linarith
    nlinarith

/-- **Every condition number `1/μ`.** On the single function `μ/2 ‖x‖²`, from any start, heavy ball with momentum `0 ≤ β < 1` and step `γ`
(with `4γμ ≤ 1-β`) needs more than `(2/3) (1/μ) (1-β)/γ - 1` gradient steps to reach 0.1% of the initial gap.
So if `γ ≤ 8 (1-β)`, it needs more than `κ/12 - 1` steps. -/
theorem general_kappa {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    ∃ (F : E → ℝ) (G : E → E), IsClass μ 1 F G ∧ F 0 = 0 ∧ (∀ x, 0 ≤ F x) ∧
      ∀ x₀ : E, x₀ ≠ 0 → ∀ β γ : ℝ, 0 ≤ β → β < 1 → 4 * γ * μ ≤ 1 - β →
        ∀ t : ℕ, 3 * ((t : ℝ) + 1) * γ * μ ≤ 2 * (1 - β) → F x₀ / 1000 < F (hb G β γ x₀ x₀ (t + 1)) := by
  refine ⟨fun x => μ / 2 * ‖x‖ ^ 2, fun x => μ • x, isClass_quad le_rfl hμ1, by simp, fun x => by positivity, ?_⟩
  intro x₀ hx β γ hβ hβ1 h1 t ht
  have h2 := q_general hμ hβ hβ1 h1 (n := t + 1) (by push_cast; exact ht)
  have h3 : 0 < ‖x₀‖ := norm_pos_iff.2 hx
  simp only
  rw [hb_quad, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h4 : 0 < μ / 2 * ‖x₀‖ ^ 2 := by positivity
  nlinarith

end Tuning

#print axioms Tuning.general_kappa
