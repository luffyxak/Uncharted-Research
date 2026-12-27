import Combine
import Cert.Columns
import Cert.Blocks

/-! # One function, one start: every heavy-ball setting needs more than 290 steps at condition number 1000 -/

namespace Tuning
open Cert

/-- momentum above `1.699`: no cell is needed -/
lemma QS_far' {β γ : ℝ} (hβ : 1699 / 1000 ≤ β) (n : ℕ) : 1 < QS β γ n := by
  rcases le_or_lt γ 0 with h | h
  · exact QS_step_neg (by linarith) h n
  rcases le_or_lt (2 + 2 * β) γ with h1 | h1
  · exact QS_huge (by linarith) h1 n
  refine QS_pair (by linarith) h.le ?_ n
  nlinarith

/-- every real momentum and step size is covered -/
theorem all_settings (β γ : ℝ) : (∀ t < 291, 1 < QS β γ (t + 1)) ∨ ∃ j : Fin 39, ∃ r ∈ Ls.getD j [], Rect.Mem r β γ := by
  rcases lt_or_le β 0 with h | h
  · left; intro t ht
    have := QS_neg (B := -β) (γ := γ) (by linarith) (n := t + 1) (by omega) (by omega)
    rwa [neg_neg] at this
  rcases le_or_lt (1699 / 1000) β with h1 | h1
  · left; intro t _; exact QS_far' h1 _
  rcases le_or_lt γ 0 with h2 | h2
  · left; intro t _; exact QS_step_neg h h2 _
  rcases le_or_lt (2 + 2 * β) γ with h3 | h3
  · left; intro t _; exact QS_huge h h3 _
  have hm : (⟨0, 116823110451, 0, GT⟩ : Rect).Mem β γ := by
    refine ⟨by push_cast; positivity, ?_, by push_cast; positivity, ?_⟩
    · norm_num; linarith
    · norm_num [GT]; linarith
  rcases covered β γ hm with h4 | ⟨j, L, hj, r, hr, hrm⟩
  · exact Or.inl h4
  · right
    have hlt : j < 39 := by
      have := (List.getElem?_eq_some_iff.1 hj).1
      exact this
    refine ⟨⟨j, hlt⟩, r, ?_, hrm⟩
    simp only [List.getD_eq_getElem?_getD, hj, Option.getD_some]; exact hr

/-- **Main theorem.** There are one `1`-smooth, `1/1000`-strongly convex function `F` (condition number 1000) with minimum `F 0 = 0` and one start `x₀`
at distance 1 from the minimiser such that
* heavy ball started at rest at `x₀` with ANY real momentum `β` and step `γ` still has `F > F x₀ / 1000` after every number `t ≤ 290` of gradient steps
  (`hb … (t+1)` is the iterate after `t` gradient steps), and
* Nesterov's method with its usual constant momentum has reached `F ≤ F x₀ / 1000` after 180 gradient steps, from the same start. -/
theorem heavy_ball_needs_more_than_290 :
    ∃ (F : PiLp 2 (fun _ : Fin 5 ⊕ Fin 39 => E9) → ℝ) (G : PiLp 2 (fun _ : Fin 5 ⊕ Fin 39 => E9) → PiLp 2 (fun _ : Fin 5 ⊕ Fin 39 => E9)) (x₀ : PiLp 2 (fun _ : Fin 5 ⊕ Fin 39 => E9)),
      IsClass (1 / 1000) 1 F G ∧ F 0 = 0 ∧ G 0 = 0 ∧ (∀ x, 0 ≤ F x) ∧ ‖x₀‖ = 1 ∧
      (∀ β γ : ℝ, ∀ t ≤ 290, F x₀ / 1000 < F (hb G β γ x₀ x₀ (t + 1))) ∧
      F (nes G ((1 - √(1 / 1000)) / (1 + √(1 / 1000))) x₀ 180) ≤ F x₀ / 1000 := by
  refine combine (fun j : Fin 39 => 1000 / 999 * (((WV.getD j (0, 0)).1 : ℝ) / ((WV.getD j (0, 0)).2 : ℝ))) (fun j => Ls.getD j []) (fun j => pieces j j.2) ?_ all_settings
  rw [Fin.sum_univ_eq_sum_range (fun j => 1000 / 999 * (((WV.getD j (0, 0)).1 : ℝ) / ((WV.getD j (0, 0)).2 : ℝ))) 39]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, WV, List.getD_cons_zero, List.getD_cons_succ]
  norm_num

end Tuning

#print axioms Tuning.heavy_ball_needs_more_than_290
