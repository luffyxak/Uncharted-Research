import Gen

/-! The block theorem of Mission III once more, now also reporting `μ/2 ‖x₀‖²`. -/

namespace Tuning
open Finset

/-- `Piece` of Mission III with one more output: a bound for the distance of the start -/
def PieceN (len : ℕ) (s n : ℝ) (L : List Rect) : Prop :=
  ∃ (f : EuclideanSpace ℝ (Fin 9) → ℝ) (g : EuclideanSpace ℝ (Fin 9) → EuclideanSpace ℝ (Fin 9)) (x0 : EuclideanSpace ℝ (Fin 9)), IsClass (1 / 1000) 1 f g ∧ f 0 = 0 ∧ g 0 = 0 ∧
    (∀ x, 0 ≤ f x) ∧ f x0 ≤ s ∧ 1 / 1000 / 2 * ‖x0‖ ^ 2 ≤ n ∧ ∀ β γ : ℝ, (∃ r ∈ L, Rect.Mem r β γ) → ∀ t < len, 1 ≤ f (hb g β γ x0 x0 (t + 1))

theorem block_pieceN {b : BData} {c : Cst} {ph : List (ℕ × ℕ × ℕ)} {Y0 b1 b2 : ℕ} {L : List Rect} (hD : b.D = 9) (hs : c.s = 40) (hV : 0 < b.V)
    (h1 : goodB c b.q = true) (h2 : okB b c = true) (h3 : ph = (List.range b.N).map (b.phase c)) (h4 : Y0 = pk c.w (lane c (init b.y0)) c.L)
    (h5 : bB c b.q b1 b2 = true) (hne : L ≠ []) (hc : ∀ r ∈ L, cellC b c b1 b2 Y0 (b.lst ph) r = true) : PieceN b.len (1000 / 999 * (b.W / b.V)) (1000 / 999 * (dot b.X0 b.X0 / (2000 * b.V))) L := by
  obtain ⟨D, cb, S, t0, m, HF, V, W, len, P, A, X0, qe⟩ := b
  obtain rfl : D = 9 := hD
  have good := good_of_B h1
  obtain ⟨e1, e2⟩ := b_of_B h5
  obtain ⟨f, g, hf, f0, g0, fnn, hx0, hval⟩ := blk_sound good (ok_of_B h2) h3 h4 (cells := L.map (Rect.bc HF)) (by simpa using hne) (by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    have := hc r hr
    rw [cellC, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [OkCell, e1, e2]
    exact this)
  have hV' : (0 : ℝ) < V := by exact_mod_cast hV
  have h4p : (0 : ℝ) < 4 ^ cb := by positivity
  have hw0 : (0 : ℝ) < 1000 / 999 * 4 ^ cb / V := by positivity
  set w := √(1000 / 999 * 4 ^ cb / V) with hw
  have hwp : 0 < w := Real.sqrt_pos.2 hw0
  have hsq : w ^ 2 = 1000 / 999 * 4 ^ cb / V := Real.sq_sqrt hw0.le
  refine ⟨fun x => w ^ 2 * f (w⁻¹ • x), fun x => w • g (w⁻¹ • x), w • vec 9 cb X0, isClass_scale hwp hf, by simp [f0], by simp [g0],
    fun x => mul_nonneg (sq_nonneg _) (fnn _), ?_, ?_, ?_⟩
  · simp only [inv_smul_smul₀ hwp.ne']
    calc w ^ 2 * f (vec 9 cb X0) ≤ w ^ 2 * (W / 4 ^ cb) := mul_le_mul_of_nonneg_left hx0 (sq_nonneg _)
      _ = 1000 / 999 * (W / V) := by rw [hsq]; field_simp; ring
  · have hx := (ok_of_B h2).hX
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hsq, ← real_inner_self_eq_norm_sq, inner_vec _ hx]
    refine le_of_eq ?_
    field_simp; ring
  · rintro β γ ⟨r, hr, hm⟩ t ht
    simp only [hb_scale hwp.ne', inv_smul_smul₀ hwp.ne']
    have h := hval β γ ⟨r.bc HF, List.mem_map_of_mem hr, r.inCell hs hm⟩ t ht
    calc (1 : ℝ) = w ^ 2 * (999 / 1000 * (V / 4 ^ cb)) := by rw [hsq]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)

end Tuning
