import Linear
import Piece

/-! Heavy ball with prescribed gradients, and the choice of the constants for a start at rest. -/

namespace Tuning
open Filter Topology

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Heavy ball driven by a field that may depend on time. -/
def fr (G : ℕ → E → E) (β γ : ℝ) (x₀ x₁ : E) : ℕ → E
  | 0 => x₀
  | 1 => x₁
  | (t + 2) => fr G β γ x₀ x₁ (t + 1) + β • (fr G β γ x₀ x₁ (t + 1) - fr G β γ x₀ x₁ t)
      - γ • G (t + 1) (fr G β γ x₀ x₁ (t + 1))

lemma fr_continuous {G : ℕ → E → E} (hG : ∀ t, Continuous (G t)) (t : ℕ) :
    Continuous fun q : ℝ × ℝ × E × E => fr G q.1 q.2.1 q.2.2.1 q.2.2.2 t := by
  have : ∀ t, Continuous (fun q : ℝ × ℝ × E × E => fr G q.1 q.2.1 q.2.2.1 q.2.2.2 t) ∧
      Continuous (fun q : ℝ × ℝ × E × E => fr G q.1 q.2.1 q.2.2.1 q.2.2.2 (t + 1)) := by
    intro t
    induction t with
    | zero => exact ⟨by simp only [fr]; fun_prop, by simp only [fr]; fun_prop⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨c1, c2⟩ := ih
      have c3 := (hG (n + 1)).comp c2
      show Continuous fun q : ℝ × ℝ × E × E => fr G q.1 q.2.1 q.2.2.1 q.2.2.2 (n + 2)
      simp only [fr]
      exact (c2.add (continuous_fst.smul (c2.sub c1))).sub ((continuous_fst.comp continuous_snd).smul c3)
  exact (this t).1

lemma hb_eq_fr {G : ℕ → E → E} {g : E → E} {β γ : ℝ} {x₀ x₁ : E}
    (h : ∀ t, g (fr G β γ x₀ x₁ (t + 1)) = G (t + 1) (fr G β γ x₀ x₁ (t + 1))) (t : ℕ) :
    hb g β γ x₀ x₁ t = fr G β γ x₀ x₁ t := by
  have : ∀ t, hb g β γ x₀ x₁ t = fr G β γ x₀ x₁ t ∧ hb g β γ x₀ x₁ (t + 1) = fr G β γ x₀ x₁ (t + 1) := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show hb g β γ x₀ x₁ (n + 2) = fr G β γ x₀ x₁ (n + 2)
      simp only [hb, fr]
      rw [ih.1, ih.2, h n]
  exact (this t).1

end

/-- One waiting time works for all settings of the region and all curvatures in `[μ, 2μ]`. -/
lemma uniform_decay {μ R σ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) (hσ : 0 < σ) :
    ∃ T : ℕ, ∀ β γ k : ℝ, (β, γ) ∈ region μ → μ ≤ k → k ≤ 2 * μ → ∀ u : ℕ → ℂ,
      (∀ t, u (t + 2) = u (t + 1) + (β • (u (t + 1) - u t) - (γ * k) • u (t + 1))) →
      ‖u 0‖ ≤ R → ‖u 1‖ ≤ R → ∀ t, T ≤ t → ‖u (t + 1)‖ ≤ σ := by
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hμ3 : μ ^ 2 ≤ 1 := by nlinarith
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (show 0 < 317 * μ ^ 2 * σ ^ 2 / (5 * R ^ 2 + 1) by positivity)
    (show 1 - μ ^ 2 < 1 by linarith)
  refine ⟨T, fun β γ k hp hk1 hk2 u hu hu0 hu1 t ht => ?_⟩
  obtain ⟨r1, r2, r3⟩ := region_facts h0 h1 hp hk1 hk2
  have hl0 : 0 < γ * k := lt_of_lt_of_le (by positivity) r1
  have hW := W_le (θ := μ ^ 2) (by linarith) hl0.le hμ3 r3 (n := 0) (fun t _ => hu t) t
  have hW0 := W_bound (u := u) (t := 0) hl0.le r2 hu0 hu1
  rw [zero_add] at hW
  apply norm_le_of_W hl0 r2 hσ.le
  have hp1 : (1 - μ ^ 2) ^ t ≤ (1 - μ ^ 2) ^ T := pow_le_pow_of_le_one (by linarith) (by linarith) ht
  have hp0 : 0 ≤ (1 - μ ^ 2) ^ t := pow_nonneg (by linarith) t
  rw [lt_div_iff₀ (by positivity)] at hT
  calc W (γ * k) u t ≤ (1 - μ ^ 2) ^ t * W (γ * k) u 0 := hW
    _ ≤ (1 - μ ^ 2) ^ t * (5 * R ^ 2) := mul_le_mul_of_nonneg_left hW0 hp0
    _ ≤ (1 - μ ^ 2) ^ T * (5 * R ^ 2) := mul_le_mul_of_nonneg_right hp1 (by positivity)
    _ ≤ (1 - μ ^ 2) ^ T * (5 * R ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) T)
    _ ≤ 317 * μ ^ 2 * σ ^ 2 := hT.le
    _ ≤ γ * k * σ ^ 2 := mul_le_mul_of_nonneg_right r1 (by positivity)

/-- Finitely many positive numbers have a positive lower bound. -/
lemma exists_low (F : ℕ → ℝ) (n : ℕ) (h : ∀ t < n, 0 < F t) : ∃ ρ > 0, ∀ t < n, ρ ≤ F t := by
  induction n with
  | zero => exact ⟨1, one_pos, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | succ n ih =>
    obtain ⟨ρ, h1, h2⟩ := ih fun t ht => h t (by omega)
    refine ⟨min ρ (F n), lt_min h1 (h n (by omega)), fun t ht => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h3 | rfl
    · exact (min_le_left _ _).trans (h2 t h3)
    · exact min_le_right _ _

/-- Distinct positions tending to 0 are uniformly separated from the first `N` ones. -/
lemma exists_gap {r : ℕ → ℝ} (h1 : ∀ s t, s < t → r s ≠ r t) (h2 : ∀ t, r t ≠ 0)
    (h3 : ∀ σ > 0, ∃ T, ∀ t, T ≤ t → |r t| ≤ σ) (N : ℕ) :
    ∃ ρ > 0, ∀ s < N, ρ ≤ |r s| ∧ ∀ t, s ≠ t → ρ ≤ |r s - r t| := by
  have hone : ∀ s, ∃ ρ > 0, ρ ≤ |r s| ∧ ∀ t, s ≠ t → ρ ≤ |r s - r t| := by
    intro s
    have ha : 0 < |r s| := abs_pos.2 (h2 s)
    obtain ⟨T, hT⟩ := h3 (|r s| / 2) (by linarith)
    obtain ⟨ρ, hρ, hlow⟩ := exists_low (fun t => if s = t then 1 else |r s - r t|) T (by
      intro t _
      show 0 < ite _ _ _
      split_ifs with h
      · exact one_pos
      · apply abs_pos.2
        rcases Nat.lt_or_gt_of_ne h with h' | h'
        · exact sub_ne_zero.2 (h1 s t h')
        · exact sub_ne_zero.2 (h1 t s h').symm)
    refine ⟨min ρ (|r s| / 2), lt_min hρ (by linarith), (min_le_right _ _).trans (by linarith), fun t hst => ?_⟩
    rcases Nat.lt_or_ge t T with h | h
    · have := hlow t h
      simp only [if_neg hst] at this
      exact (min_le_left _ _).trans this
    · have h4 := hT t h
      have h5 := abs_sub_abs_le_abs_sub (r s) (r t)
      exact (min_le_right _ _).trans (by linarith)
  choose ρ hρ hρ1 hρ2 using hone
  obtain ⟨ρ', h4, h5⟩ := exists_low ρ N fun t _ => hρ t
  exact ⟨ρ', h4, fun s hs => ⟨(h5 s hs).trans (hρ1 s), fun t ht => (h5 s hs).trans (hρ2 s t ht)⟩⟩

end Tuning
