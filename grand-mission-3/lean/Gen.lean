import Cover
import Scale

/-! Boolean versions of the one-time checks, so that the data files only contain numbers and `decide +kernel`. -/

namespace Tuning
open Finset

def goodB (c : Cst) (qe : ℕ → ℕ) : Bool :=
  Nat.blt 0 c.n && Nat.blt 0 c.D1 && Nat.blt 0 c.D2 && Nat.ble (c.s + c.r + 8) c.w && (List.range (c.I * c.J)).all (fun e => Nat.ble (qe e) c.r) &&
  Nat.ble (c.I * c.J) (2 ^ c.s) &&
  Nat.beq c.ones (pk c.w (fun _ => 1) c.L) &&
  Nat.beq c.I1 (pk c.w (fun x => if x < c.n * c.J then 0 else 1) c.L) &&
  Nat.beq c.J1 (pk c.w (fun x => if x / c.n % c.J = 0 then 0 else 1) c.L) &&
  Nat.beq c.R0 (pk c.w (fun x => if x < c.n then 1 else 0) c.L) &&
  Nat.beq c.R1 (pk c.w (fun x => if x / c.n = 1 then 1 else 0) c.L) &&
  Nat.beq c.Jm (pk c.w (fun x => if x / c.n % c.J < c.D2 then 2 ^ c.w - 1 else 0) c.L) &&
  Nat.beq c.msk (pk c.w (fun _ => 2 ^ (c.w - c.s) - 1) c.L) &&
  Nat.beq c.K1 (pk c.w (fun x => 2 ^ qe (x / c.n)) c.L) &&
  Nat.beq c.K2 (pk c.w (fun x => 2 ^ c.w - 2 ^ (qe (x / c.n) + 1)) c.L) &&
  Nat.beq c.E0 (pk c.w (fun x => if x % c.n = 0 then 2 ^ c.w - 1 else 0) c.L)

theorem good_of_B {c : Cst} {qe : ℕ → ℕ} (h : goodB c qe = true) : Good c qe := by
  simp only [goodB, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩, e10⟩ := h
  constructor <;> first | assumption | exact Nat.eq_of_beq_eq_true (by assumption)

/-- the two sums of truncated ranges, by plain recursion -/
def sumR (f : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | n + 1 => sumR f n + f n
lemma sumR_eq (f : ℕ → ℕ) (n : ℕ) : sumR f n = ∑ i ∈ range n, f i := by
  induction n with | zero => rfl | succ n ih => rw [sum_range_succ, ← ih]; rfl

def bB (c : Cst) (qe : ℕ → ℕ) (b1 b2 : ℕ) : Bool :=
  Nat.beq (sumR (fun j => 2 ^ qe (c.D1 * c.J + j)) (c.D2 + 1)) b1 && Nat.beq (sumR (fun i => 2 ^ qe (i * c.J + c.D2)) (c.D1 + 1)) b2
lemma b_of_B {c : Cst} {qe : ℕ → ℕ} {b1 b2 : ℕ} (h : bB c qe b1 b2 = true) : B1 c qe = b1 ∧ B2 c qe = b2 := by
  simp only [bB, Bool.and_eq_true, sumR_eq] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩

def qparB (p : QPar) : Bool := goodB p.c p.q && Nat.beq p.c.n 1 && bB p.c p.q p.b1 p.b2
theorem qpar_of_B {p : QPar} (h : qparB p = true) : p.Ok := by
  simp only [qparB, Bool.and_eq_true] at h
  exact ⟨good_of_B h.1.1, Nat.eq_of_beq_eq_true h.1.2, (b_of_B h.2).1, (b_of_B h.2).2⟩

def okB (b : BData) (c : Cst) : Bool :=
  decide (c.n = b.N + 1) && decide (2 * b.cb ≤ b.S) && decide (b.t0 + b.m = b.N) && decide (0 < b.m) && decide (0 < b.t0) && decide (0 < b.len) &&
  (List.range b.N).all (fun k => decide ((b.p k).length ≤ b.D)) && decide (b.X0.length ≤ b.D) &&
  (List.range b.N).all (fun k => (List.range c.n).all fun l => decide (-(b.HF : ℤ) ≤ b.frc k l ∧ b.frc k l ≤ b.HF)) &&
  (List.range b.N).all (fun k => (List.range c.n).all fun l => decide (-(c.H : ℤ) ≤ b.C c k l ∧ (c.H : ℤ) + b.C c k l < 2 ^ (c.w - 1))) &&
  (List.range c.n).all (fun l => decide (-(2 ^ b.q 0 : ℤ) ≤ b.y0 l ∧ b.y0 l ≤ 2 ^ b.q 0)) &&
  decide (dot b.X0 b.X0 + 999 * (2 * dot b.X0 (b.p 0) - dot (b.p 0) (b.p 0) - 2 * b.h 0) ≤ 2000 * b.W)

theorem ok_of_B {b : BData} {c : Cst} (h : okB b c = true) : b.Ok c := by
  simp only [okB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun k hk l hl => abs_le.2 (h9 k hk l hl), h10, fun l hl => abs_le.2 (h11 l hl), h12⟩

instance (b : BData) (c : Cst) (a : Cell) (b1 b2 : ℕ) : Decidable (a.p = 2 ^ c.s + a.q ∧ a.p1 = a.q1 ∧ a.HF = b.HF ∧ a.q1 ≤ a.q ∧ a.h ≤ a.g ∧ a.g + a.h ≤ 2 ^ c.s ∧ a.q + a.q1 < 2 ^ c.s ∧
    2 * 2 ^ c.s ≤ a.U * (2 ^ c.s - a.q - a.q1) ∧ Fits c a ∧ 2 * (ulps c a b1 b2 * b.len * a.U) * 8 ≤ 2 ^ c.w) := by infer_instance

/-- the test of one block cell -/
def cellC (b : BData) (c : Cst) (b1 b2 Y0 : ℕ) (l : List (ℕ × ℕ × ℕ)) (r : Rect) : Bool :=
  decide ((r.bc b.HF).p = 2 ^ c.s + (r.bc b.HF).q ∧ (r.bc b.HF).p1 = (r.bc b.HF).q1 ∧ (r.bc b.HF).HF = b.HF ∧ (r.bc b.HF).q1 ≤ (r.bc b.HF).q ∧ (r.bc b.HF).h ≤ (r.bc b.HF).g ∧
    (r.bc b.HF).g + (r.bc b.HF).h ≤ 2 ^ c.s ∧ (r.bc b.HF).q + (r.bc b.HF).q1 < 2 ^ c.s ∧
    2 * 2 ^ c.s ≤ (r.bc b.HF).U * (2 ^ c.s - (r.bc b.HF).q - (r.bc b.HF).q1) ∧ Fits c (r.bc b.HF) ∧ 2 * (ulps c (r.bc b.HF) b1 b2 * b.len * (r.bc b.HF).U) * 8 ≤ 2 ^ c.w) &&
  cellP c b1 b2 Y0 l (r.bc b.HF)

lemma all_chunks {α : Type*} {P : α → Bool} {L : List α} (n : ℕ) (hn : 0 < n) (I : List ℕ) (hI : ∀ i < L.length / n + 1, i ∈ I ∨ L.length ≤ i * n)
    (h : ∀ i ∈ I, ((L.drop (i * n)).take n).all P = true) : ∀ a ∈ L, P a = true := by
  intro a ha
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  have hd := Nat.div_add_mod k n
  have hm := Nat.mod_lt k hn
  have h1 : k / n < L.length / n + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hk.le)
  rcases hI _ h1 with h2 | h2
  · have h3 := List.all_eq_true.1 (h _ h2)
    apply h3
    rw [List.mem_iff_getElem]
    refine ⟨k % n, ?_, ?_⟩
    · rw [List.length_take, List.length_drop, lt_min_iff]; refine ⟨hm, ?_⟩
      rw [mul_comm] at hd; omega
    · rw [List.getElem_take, List.getElem_drop]; congr 1; rw [mul_comm] at hd; omega
  · exfalso; rw [mul_comm] at hd; omega

/-- what the final sum needs from one block: small start value, and value above one at all settings in its cells -/
def Piece (len : ℕ) (s : ℝ) (L : List Rect) : Prop :=
  ∃ (f : EuclideanSpace ℝ (Fin 9) → ℝ) (g : EuclideanSpace ℝ (Fin 9) → EuclideanSpace ℝ (Fin 9)) (x0 : EuclideanSpace ℝ (Fin 9)), IsClass (1 / 1000) 1 f g ∧ f 0 = 0 ∧ g 0 = 0 ∧
    (∀ x, 0 ≤ f x) ∧ f x0 ≤ s ∧ ∀ β γ : ℝ, (∃ r ∈ L, Rect.Mem r β γ) → ∀ t < len, 1 ≤ f (hb g β γ x0 x0 (t + 1))

theorem block_piece {b : BData} {c : Cst} {ph : List (ℕ × ℕ × ℕ)} {Y0 b1 b2 : ℕ} {L : List Rect} (hD : b.D = 9) (hs : c.s = 40) (hV : 0 < b.V)
    (h1 : goodB c b.q = true) (h2 : okB b c = true) (h3 : ph = (List.range b.N).map (b.phase c)) (h4 : Y0 = pk c.w (lane c (init b.y0)) c.L)
    (h5 : bB c b.q b1 b2 = true) (hne : L ≠ []) (hc : ∀ r ∈ L, cellC b c b1 b2 Y0 (b.lst ph) r = true) : Piece b.len (1000 / 999 * (b.W / b.V)) L := by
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
    fun x => mul_nonneg (sq_nonneg _) (fnn _), ?_, ?_⟩
  · simp only [inv_smul_smul₀ hwp.ne']
    calc w ^ 2 * f (vec 9 cb X0) ≤ w ^ 2 * (W / 4 ^ cb) := mul_le_mul_of_nonneg_left hx0 (sq_nonneg _)
      _ = 1000 / 999 * (W / V) := by rw [hsq]; field_simp; ring
  · rintro β γ ⟨r, hr, hm⟩ t ht
    simp only [hb_scale hwp.ne', inv_smul_smul₀ hwp.ne']
    have h := hval β γ ⟨r.bc HF, List.mem_map_of_mem hr, r.inCell hs hm⟩ t ht
    calc (1 : ℝ) = w ^ 2 * (999 / 1000 * (V / 4 ^ cb)) := by rw [hsq]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)

end Tuning
