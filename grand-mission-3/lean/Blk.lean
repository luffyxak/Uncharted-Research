import CellSound
import Imp
import Block

/-! From integer data to a block function: every setting in a certified cell keeps the block high at every counted time. -/

namespace Tuning
open Finset InnerProductSpace

def dot : List ℤ → List ℤ → ℤ
  | a :: u, b :: v => a * b + dot u v
  | _, _ => 0

/-- integer coordinates in units `2^-cb` -/
noncomputable def vec (D cb : ℕ) (u : List ℤ) : EuclideanSpace ℝ (Fin D) := (WithLp.equiv 2 (Fin D → ℝ)).symm fun i => (u.getD i 0 : ℝ) / 2 ^ cb

lemma dot_eq (u v : List ℤ) : ∀ D, u.length ≤ D → ((dot u v : ℤ) : ℝ) = ∑ i ∈ range D, (u.getD i 0 : ℝ) * (v.getD i 0 : ℝ) := by
  induction u generalizing v with
  | nil => intro D _; simp [dot]
  | cons a u ih =>
    intro D hD
    obtain ⟨D, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by simp at hD; omega⟩
    cases v with
    | nil => simp [dot]
    | cons b v =>
      rw [sum_range_succ']
      simp only [dot, List.getD_cons_succ, List.getD_cons_zero]
      push_cast
      rw [ih v D (by simpa using hD)]; ring

lemma inner_vec {D cb : ℕ} {u : List ℤ} (v : List ℤ) (hu : u.length ≤ D) : ⟪vec D cb u, vec D cb v⟫_ℝ = (dot u v : ℝ) / 4 ^ cb := by
  rw [dot_eq u v D hu, sum_div, ← Fin.sum_univ_eq_sum_range (fun i => (u.getD i 0 : ℝ) * (v.getD i 0 : ℝ) / 4 ^ cb), PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  have e : (4 : ℝ) ^ cb = 2 ^ cb * 2 ^ cb := by rw [← mul_pow]; norm_num
  simp only [vec, WithLp.equiv_symm_pi_apply, RCLike.inner_apply, conj_trivial, e]
  field_simp; ring

structure BData where
  (D cb S t0 m HF V W len : ℕ)
  (P : List (List ℤ)) (A : List ℕ) (X0 : List ℤ) (qe : List ℕ)

namespace BData
variable (b : BData)
def N : ℕ := b.P.length
def p (k : ℕ) : List ℤ := b.P.getD k []
def h (k : ℕ) : ℤ := (b.A.getD k 0 : ℤ)
def sc : ℤ := 2 ^ (b.S - 2 * b.cb)
def q (e : ℕ) : ℕ := b.qe.getD e 0
/-- which point is active at time `t`: a launch, then a repeating cycle -/
def ks (t : ℕ) : ℕ := if t < b.t0 then t else b.t0 + (t - b.t0) % b.m
def frc (k l : ℕ) : ℤ := 999 * b.sc * dot (b.p k) (b.p l)
def y0 (l : ℕ) : ℤ := b.sc * dot b.X0 (b.p l)
def C (c : Cst) (k l : ℕ) : ℤ :=
  if l = k then 2 ^ (c.r + 2) else
  if l = b.N then - (b.sc * (max (dot (b.p k) (b.p k)) (b.V + (dot (b.p k) (b.p k) + 1) / 2) + b.h k)) else
  b.sc * (dot (b.p k) (b.p l) - dot (b.p k) (b.p k) + b.h l - b.h k)
def cv (c : Cst) (k l : ℕ) : ℕ := ((c.H : ℤ) + 2 ^ (c.w - 1) + b.C c k l).toNat
def phase (c : Cst) (k : ℕ) : ℕ × ℕ × ℕ :=
  (k, pk c.w (fun l => ((b.HF : ℤ) + b.frc k l).toNat) c.n, pk c.w (b.cv c k) c.n)
def lst (ph : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) := (List.range b.len).map fun t => ph.getD (b.ks t) (0, 0, 0)

/-- everything about the data that is checked once -/
structure Ok (c : Cst) : Prop where
  hn : c.n = b.N + 1
  hS : 2 * b.cb ≤ b.S
  hN : b.t0 + b.m = b.N
  hm : 0 < b.m
  ht : 0 < b.t0
  hlen : 0 < b.len
  hP : ∀ k < b.N, (b.p k).length ≤ b.D
  hX : b.X0.length ≤ b.D
  frc : ∀ k < b.N, ∀ l < c.n, |b.frc k l| ≤ b.HF
  cv : ∀ k < b.N, ∀ l < c.n, -(c.H : ℤ) ≤ b.C c k l ∧ (c.H : ℤ) + b.C c k l < 2 ^ (c.w - 1)
  y0 : ∀ l < c.n, |b.y0 l| ≤ 2 ^ b.q 0
  W : dot b.X0 b.X0 + 999 * (2 * dot b.X0 (b.p 0) - dot (b.p 0) (b.p 0) - 2 * b.h 0) ≤ 2000 * b.W
end BData

/-- side conditions of one cell -/
def OkCell (b : BData) (c : Cst) (a : Cell) : Prop :=
  a.p = 2 ^ c.s + a.q ∧ a.p1 = a.q1 ∧ a.HF = b.HF ∧ a.q1 ≤ a.q ∧ a.h ≤ a.g ∧ a.g + a.h ≤ 2 ^ c.s ∧ a.q + a.q1 < 2 ^ c.s ∧
    2 * 2 ^ c.s ≤ a.U * (2 ^ c.s - a.q - a.q1) ∧ Fits c a ∧ 2 * (ulps c a (B1 c b.q) (B2 c b.q) * b.len * a.U) * 8 ≤ 2 ^ c.w

/-- the settings in a cell (`κ = 1000`) -/
def InCell (c : Cst) (a : Cell) (β γ : ℝ) : Prop := |2 ^ c.s * β - a.q| ≤ a.q1 ∧ |2 ^ c.s * (γ / 1000) - a.g| ≤ a.h

lemma scaled {v h : ℝ} (hh : 0 ≤ h) (hv : |v| ≤ h) : ∃ x : ℝ, |x| ≤ 1 ∧ h * x = v := by
  rcases hh.eq_or_lt with h0 | h0
  · subst h0; exact ⟨0, by simp, by have := abs_nonpos_iff.1 hv; simp [this]⟩
  · refine ⟨v / h, ?_, by field_simp⟩
    rw [abs_div, abs_of_pos h0, div_le_one h0]; exact hv

/-- the prescribed trajectory: heavy ball with the gradient sequence fixed in advance -/
noncomputable def pre {E : Type*} [AddCommGroup E] [Module ℝ E] (β γ : ℝ) (x0 : E) (p : ℕ → E) : ℕ → E
  | 0 => x0
  | 1 => x0
  | t + 2 => pre β γ x0 p (t + 1) + β • (pre β γ x0 p (t + 1) - pre β γ x0 p t) - γ • ((1 / 1000 : ℝ) • pre β γ x0 p (t + 1) + (1 - 1 / 1000 : ℝ) • p t)

set_option maxHeartbeats 1000000 in
/-- from integer data and certified cells to one block function -/
theorem blk_sound {b : BData} {c : Cst} (hc : Good c b.q) (ok : b.Ok c) {ph : List (ℕ × ℕ × ℕ)} (hph : ph = (List.range b.N).map (b.phase c))
    {Y0 : ℕ} (hY : Y0 = pk c.w (lane c (init b.y0)) c.L) {cells : List Cell} (hne : cells ≠ [])
    (hcells : ∀ a ∈ cells, OkCell b c a ∧ cellP c (B1 c b.q) (B2 c b.q) Y0 (b.lst ph) a = true) :
    ∃ (f : EuclideanSpace ℝ (Fin b.D) → ℝ) (g : EuclideanSpace ℝ (Fin b.D) → EuclideanSpace ℝ (Fin b.D)), IsClass (1 / 1000) 1 f g ∧ f 0 = 0 ∧ g 0 = 0 ∧
      (∀ x, 0 ≤ f x) ∧ f (vec b.D b.cb b.X0) ≤ b.W / 4 ^ b.cb ∧
      ∀ β γ : ℝ, (∃ a ∈ cells, InCell c a β γ) → ∀ t < b.len,
        999 / 1000 * (b.V / 4 ^ b.cb) ≤ f (hb g β γ (vec b.D b.cb b.X0) (vec b.D b.cb b.X0) (t + 1)) := by
  set E := EuclideanSpace ℝ (Fin b.D)
  set x0 : E := vec b.D b.cb b.X0 with hx0
  have h4 : (0 : ℝ) < 4 ^ b.cb := by positivity
  obtain ⟨f, g, hf, f0, g0, fnn, hver⟩ := exists_block (E := E) (μ := 1 / 1000) (by norm_num) (by norm_num) (fun j => vec b.D b.cb (b.p j))
    (fun j => (b.h j : ℝ) / 4 ^ b.cb) b.N (fun s _ => by have : (0 : ℝ) ≤ (b.h s : ℝ) := by simp [BData.h]
                                                         positivity)
  have hks : ∀ t, b.ks t < b.N := by
    intro t; unfold BData.ks; have := ok.hN; have := Nat.mod_lt (t - b.t0) ok.hm; split_ifs <;> omega
  have hpN : b.p b.N = [] := by simp [BData.p, BData.N]
  have hdN : ∀ u, dot u (b.p b.N) = 0 := by intro u; rw [hpN]; cases u <;> rfl
  have hsc : (b.sc : ℝ) * 4 ^ b.cb = 2 ^ b.S := by
    have h1 := ok.hS
    unfold BData.sc; push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
  have hsc0 : (0 : ℝ) < b.sc := by unfold BData.sc; push_cast; positivity
  have h2S : (0 : ℝ) < 2 ^ b.S := by positivity
  -- the main statement for the prescribed trajectory
  have key : ∀ β γ : ℝ, (∃ a ∈ cells, InCell c a β γ) → ∀ t < b.len, ∀ l < c.n, l ≠ b.ks t →
      2 ^ b.S * (⟪pre β γ x0 (fun t => vec b.D b.cb (b.p (b.ks t))) (t + 1), vec b.D b.cb (b.p l)⟫_ℝ
        - ⟪pre β γ x0 (fun t => vec b.D b.cb (b.p (b.ks t))) (t + 1), vec b.D b.cb (b.p (b.ks t))⟫_ℝ) ≤ b.C c (b.ks t) l := by
    rintro β γ ⟨a, ha, hin1, hin2⟩
    obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩, hchk⟩ := hcells a ha
    have hs : (0 : ℝ) < 2 ^ c.s := by positivity
    obtain ⟨x, hx, ex⟩ := scaled (Nat.cast_nonneg a.q1) hin1
    obtain ⟨y, hy, ey⟩ := scaled (Nat.cast_nonneg a.h) hin2
    have hβ : ((a.q : ℝ) + a.q1 * x) / 2 ^ c.s = β := by rw [ex]; field_simp
    have hγ : ((a.g : ℝ) + a.h * y) / 2 ^ c.s = γ / 1000 := by rw [ey]; field_simp; ring
    have hP : ((a.p : ℝ) + a.p1 * x - a.g - a.h * y) / 2 ^ c.s = 1 + β - γ / 1000 := by
      rw [← hβ, ← hγ, o1, o2]; push_cast; field_simp; ring
    have hlen : (b.lst ph).length = b.len := by simp [BData.lst]
    have q1 := (abs_le.1 hin1); have q2 := (abs_le.1 hin2)
    have o4' : (a.q1 : ℝ) ≤ a.q := by exact_mod_cast o4
    have o5' : (a.h : ℝ) ≤ a.g := by exact_mod_cast o5
    have o6' : (a.g : ℝ) + a.h ≤ 2 ^ c.s := by exact_mod_cast o6
    have o7' : (a.q : ℝ) + a.q1 < 2 ^ c.s := by exact_mod_cast o7
    have β0 : 0 ≤ β := le_of_not_gt fun h => by have := mul_neg_of_pos_of_neg hs h; linarith [q1.1]
    have β1 : β < 1 := lt_of_not_ge fun h => by have := mul_le_mul_of_nonneg_left h hs.le; linarith [q1.2]
    have γ0 : 0 ≤ γ / 1000 := le_of_not_gt fun h => by have := mul_neg_of_pos_of_neg hs h; linarith [q2.1]
    have γ1 : γ / 1000 ≤ 1 := le_of_not_gt fun h => by have := mul_lt_mul_of_pos_left h hs; linarith [q2.2]
    have hU : ∀ n ≤ (b.lst ph).length, |imp ((a.p + a.p1 * x - a.g - a.h * y) / 2 ^ c.s) ((a.q + a.q1 * x) / 2 ^ c.s) n| ≤ a.U := by
      intro n _
      rw [hP, hβ]
      refine (imp_damped β0 β1 γ0 γ1 n).trans ?_
      rw [div_le_iff₀ (by linarith)]
      have h1 : (2 : ℝ) * 2 ^ c.s ≤ a.U * (2 ^ c.s - a.q - a.q1) := by
        have h2 : a.q + a.q1 ≤ 2 ^ c.s := o7.le
        have h3 : ((2 ^ c.s - a.q - a.q1 : ℕ) : ℝ) = 2 ^ c.s - a.q - a.q1 := by
          rw [Nat.sub_sub, Nat.cast_sub h2]; push_cast; ring
        rw [← h3]; exact_mod_cast o8
      have h2 : (2 : ℝ) ^ c.s - a.q - a.q1 ≤ 2 ^ c.s * (1 - β) := by linarith [q1.2]
      have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) a.U)
      have h4 : 2 ^ c.s * 2 ≤ 2 ^ c.s * ((a.U : ℝ) * (1 - β)) := by linarith
      exact le_of_mul_le_mul_left h4 hs
    have hpks : ∀ t, dot (b.p (b.ks t)) (b.p (b.ks t)) = dot (b.p (b.ks t)) (b.p (b.ks t)) := fun _ => rfl
    rw [hY] at hchk
    have main := cell_sound hc o9 (l := b.lst ph) (y0 := b.y0) (fs := fun t => b.frc (b.ks t)) (ks := b.ks) (cv := fun t => b.cv c (b.ks t))
      (by
        intro t ht
        have h1 : ph.getD (b.ks t) (0, 0, 0) = b.phase c (b.ks t) := by
          rw [hph]; simp [List.getD_eq_getElem?_getD, hks t]
        simp only [BData.lst, List.getElem_map, List.getElem_range]
        rw [h1]
        have h2 : pk c.w (forc c a (b.frc (b.ks t))) c.L = pk c.w (fun l => ((b.HF : ℤ) + b.frc (b.ks t) l).toNat) c.n := by
          have hL : c.L = c.n + (c.n * c.D2 + c.n * c.J * c.D1) := by simp only [Cst.L, Cst.J]; ring
          rw [hL, pk_drop]
          · apply pk_congr; intro i hi; unfold forc; rw [if_pos hi, o3]
          · intro i h3 _; unfold forc; rw [if_neg (by omega)]
        rw [h2]; rfl)
      (by
        intro t _
        refine ⟨by rw [ok.hn]; have := hks t; omega, fun i hi => by rw [o3]; exact ok.frc _ (hks t) i hi, fun i hi => ?_⟩
        obtain ⟨h1, h2⟩ := ok.cv _ (hks t) i hi
        have h3 : (((c.H : ℤ) + 2 ^ (c.w - 1) + b.C c (b.ks t) i).toNat : ℤ) = (c.H : ℤ) + 2 ^ (c.w - 1) + b.C c (b.ks t) i :=
          Int.toNat_of_nonneg (by have : (0 : ℤ) < 2 ^ (c.w - 1) := by positivity
                                  linarith)
        have hw := hc.hw
        have h4 : (2 : ℤ) ^ c.w = 2 ^ (c.w - 1) + 2 ^ (c.w - 1) := by rw [← two_mul, ← pow_succ']; congr 1; omega
        constructor
        · zify; simp only [BData.cv]; rw [h3]; linarith
        · zify; simp only [BData.cv]; rw [h3, h4]; linarith)
      ok.y0 (by rw [hlen]; exact o10) hchk hx hy hU
      (z := fun t l => 2 ^ b.S * ⟪pre β γ x0 (fun t => vec b.D b.cb (b.p (b.ks t))) t, vec b.D b.cb (b.p l)⟫_ℝ)
      (by intro i _; simp only [pre, hx0]; rw [inner_vec _ ok.hX]; unfold BData.y0; push_cast; rw [← hsc]; field_simp; ring)
      (by intro i _; simp only [pre, hx0]; rw [inner_vec _ ok.hX]; unfold BData.y0; push_cast; rw [← hsc]; field_simp; ring)
      (by
        intro i _ t _
        rw [hP, hβ, hγ]
        simp only [pre, inner_add_left, inner_sub_left, inner_smul_left, conj_trivial]
        rw [inner_vec (u := b.p (b.ks t)) _ (ok.hP _ (hks t))]
        unfold BData.frc; push_cast
        have e : (b.sc : ℝ) = 2 ^ b.S / 4 ^ b.cb := by rw [← hsc]; field_simp
        rw [e]; ring)
    intro t ht l hl hlk
    have h1 := main t (by rw [hlen]; exact ht) l hl
    obtain ⟨h5, h6⟩ := ok.cv _ (hks t) l hl
    have h3 : ((b.cv c (b.ks t) l : ℕ) : ℤ) = (c.H : ℤ) + 2 ^ (c.w - 1) + b.C c (b.ks t) l :=
      Int.toNat_of_nonneg (by have : (0 : ℤ) < 2 ^ (c.w - 1) := by positivity
                              linarith)
    have h4 : ((b.cv c (b.ks t) l : ℕ) : ℝ) = 2 ^ (c.r + 3) + 2 ^ (c.w - 1) + (b.C c (b.ks t) l : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) h3
      simp only [Cst.H] at this; push_cast at this ⊢; exact this
    simp only at h1
    rw [h4] at h1
    linarith
  -- the vertex condition on the prescribed trajectory
  have hvert : ∀ β γ : ℝ, (∃ a ∈ cells, InCell c a β γ) → ∀ t < b.len,
      let X := pre β γ x0 (fun t => vec b.D b.cb (b.p (b.ks t))) (t + 1)
      g X = (1 / 1000 : ℝ) • X + (1 - 1 / 1000 : ℝ) • vec b.D b.cb (b.p (b.ks t)) ∧
        f X = 1 / 1000 / 2 * ‖X‖ ^ 2 + (1 - 1 / 1000) * (⟪X, vec b.D b.cb (b.p (b.ks t))⟫_ℝ - ‖vec b.D b.cb (b.p (b.ks t))‖ ^ 2 / 2 - b.h (b.ks t) / 4 ^ b.cb) ∧
        b.V / 4 ^ b.cb ≤ ⟪X, vec b.D b.cb (b.p (b.ks t))⟫_ℝ - ‖vec b.D b.cb (b.p (b.ks t))‖ ^ 2 / 2 - b.h (b.ks t) / 4 ^ b.cb := by
    intro β γ hin t ht X
    have hk := hks t
    set k := b.ks t with hkdef
    have kk : ⟪vec b.D b.cb (b.p k), vec b.D b.cb (b.p k)⟫_ℝ = (dot (b.p k) (b.p k) : ℝ) / 4 ^ b.cb := inner_vec _ (ok.hP _ hk)
    have zr := key β γ hin t ht b.N (by rw [ok.hn]; omega) (by omega)
    have z0 : ⟪X, vec b.D b.cb (b.p b.N)⟫_ℝ = 0 := by
      have : vec b.D b.cb (b.p b.N) = 0 := by rw [hpN]; ext i; simp [vec]
      rw [this, inner_zero_right]
    have e : (b.sc : ℝ) = 2 ^ b.S / 4 ^ b.cb := by rw [← hsc]; field_simp
    have hC : (b.C c k b.N : ℝ) = -(b.sc * (max (dot (b.p k) (b.p k) : ℝ) (b.V + (((dot (b.p k) (b.p k) + 1) / 2 : ℤ) : ℝ)) + b.h k)) := by
      unfold BData.C; rw [if_neg (by omega), if_pos rfl]; push_cast; rfl
    rw [← hkdef] at zr
    have zr2 : (max (dot (b.p k) (b.p k) : ℝ) (b.V + (((dot (b.p k) (b.p k) + 1) / 2 : ℤ) : ℝ)) + b.h k) / 4 ^ b.cb ≤ ⟪X, vec b.D b.cb (b.p k)⟫_ℝ := by
      have h1 : 2 ^ b.S * (⟪X, vec b.D b.cb (b.p b.N)⟫_ℝ - ⟪X, vec b.D b.cb (b.p k)⟫_ℝ) ≤ (b.C c k b.N : ℝ) := zr
      rw [z0, hC, e] at h1
      have h2 : 2 ^ b.S * ((max (dot (b.p k) (b.p k) : ℝ) (b.V + (((dot (b.p k) (b.p k) + 1) / 2 : ℤ) : ℝ)) + b.h k) / 4 ^ b.cb) ≤ 2 ^ b.S * ⟪X, vec b.D b.cb (b.p k)⟫_ℝ := by
        have : 2 ^ b.S / 4 ^ b.cb * (max (dot (b.p k) (b.p k) : ℝ) (b.V + (((dot (b.p k) (b.p k) + 1) / 2 : ℤ) : ℝ)) + b.h k)
          = 2 ^ b.S * ((max (dot (b.p k) (b.p k) : ℝ) (b.V + (((dot (b.p k) (b.p k) + 1) / 2 : ℤ) : ℝ)) + b.h k) / 4 ^ b.cb) := by ring
        linarith
      exact le_of_mul_le_mul_left h2 h2S
    have m1 := div_le_div_of_nonneg_right (add_le_add_right (le_max_left (dot (b.p k) (b.p k) : ℝ) (b.V + (((dot (b.p k) (b.p k) + 1) / 2 : ℤ) : ℝ))) (b.h k : ℝ)) h4.le
    have m2 := div_le_div_of_nonneg_right (add_le_add_right (le_max_right (dot (b.p k) (b.p k) : ℝ) (b.V + (((dot (b.p k) (b.p k) + 1) / 2 : ℤ) : ℝ))) (b.h k : ℝ)) h4.le
    have hv := hver k hk X (by
      intro j hj
      simp only [inner_sub_left]
      rw [kk]
      by_cases hjk : j = k
      · subst hjk; rw [kk]
      · have h1 := key β γ hin t ht j (by rw [ok.hn]; omega) hjk
        rw [← hkdef] at h1
        have hC2 : (b.C c k j : ℝ) = b.sc * ((dot (b.p k) (b.p j) : ℝ) - dot (b.p k) (b.p k) + b.h j - b.h k) := by
          unfold BData.C; rw [if_neg hjk, if_neg (by omega)]; push_cast; rfl
        have h1' : 2 ^ b.S * (⟪X, vec b.D b.cb (b.p j)⟫_ℝ - ⟪X, vec b.D b.cb (b.p k)⟫_ℝ) ≤ (b.C c k j : ℝ) := h1
        rw [hC2, e] at h1'
        have h2 : 2 ^ b.S * (⟪X, vec b.D b.cb (b.p j)⟫_ℝ - ⟪X, vec b.D b.cb (b.p k)⟫_ℝ)
            ≤ 2 ^ b.S * (((dot (b.p k) (b.p j) : ℝ) - dot (b.p k) (b.p k) + b.h j - b.h k) / 4 ^ b.cb) := by
          refine h1'.trans (le_of_eq ?_); ring
        have h3 := le_of_mul_le_mul_left h2 h2S
        rw [inner_vec (u := b.p k) (b.p j) (ok.hP _ hk)]
        have h5 : ((dot (b.p k) (b.p j) : ℝ) - dot (b.p k) (b.p k) + b.h j - b.h k) / 4 ^ b.cb
          = (dot (b.p k) (b.p j) : ℝ) / 4 ^ b.cb - (dot (b.p k) (b.p k) : ℝ) / 4 ^ b.cb + b.h j / 4 ^ b.cb - b.h k / 4 ^ b.cb := by ring
        rw [h5] at h3; linarith) (by
      simp only [inner_sub_left]
      rw [kk]
      rw [add_div] at m1; linarith)
    refine ⟨hv.1, hv.2, ?_⟩
    rw [← real_inner_self_eq_norm_sq, kk]
    have h7 : (dot (b.p k) (b.p k) : ℝ) / 2 ≤ (((dot (b.p k) (b.p k) + 1) / 2 : ℤ) : ℝ) := by
      have h8 : dot (b.p k) (b.p k) ≤ 2 * ((dot (b.p k) (b.p k) + 1) / 2) := by omega
      have h9 : (dot (b.p k) (b.p k) : ℝ) ≤ 2 * (((dot (b.p k) (b.p k) + 1) / 2 : ℤ) : ℝ) := by exact_mod_cast h8
      linarith
    have h10 := div_le_div_of_nonneg_right h7 h4.le
    rw [add_div, add_div] at m2
    have h11 : (dot (b.p k) (b.p k) : ℝ) / 4 ^ b.cb / 2 = (dot (b.p k) (b.p k) : ℝ) / 2 / 4 ^ b.cb := by ring
    rw [h11]; linarith
  -- heavy ball follows the prescribed trajectory
  have hfol : ∀ β γ : ℝ, (∃ a ∈ cells, InCell c a β γ) → ∀ t ≤ b.len, hb g β γ x0 x0 t = pre β γ x0 (fun t => vec b.D b.cb (b.p (b.ks t))) t ∧
      (t < b.len → hb g β γ x0 x0 (t + 1) = pre β γ x0 (fun t => vec b.D b.cb (b.p (b.ks t))) (t + 1)) := by
    intro β γ hin t
    induction t with
    | zero => intro _; exact ⟨rfl, fun _ => rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨i1, i2⟩ := ih (by omega)
      refine ⟨i2 (by omega), fun _ => ?_⟩
      show hb g β γ x0 x0 (t + 2) = _
      simp only [hb, pre]
      rw [i1, i2 (by omega), (hvert β γ hin t (by omega)).1]
  refine ⟨f, g, hf, f0, g0, fnn, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    have hs : (0 : ℝ) < 2 ^ c.s := by positivity
    have hin : ∃ a' ∈ cells, InCell c a' (a.q / 2 ^ c.s) (a.g / 2 ^ c.s * 1000) :=
      ⟨a, ha, by rw [mul_div_cancel₀ _ hs.ne', sub_self, abs_zero]; positivity,
        by rw [mul_div_assoc, div_self (by norm_num), mul_one, mul_div_cancel₀ _ hs.ne', sub_self, abs_zero]; positivity⟩
    have h1 := (hvert _ _ hin 0 ok.hlen).2.1
    have hk0 : b.ks 0 = 0 := by unfold BData.ks; rw [if_pos ok.ht]
    have h2 : pre (a.q / 2 ^ c.s : ℝ) (a.g / 2 ^ c.s * 1000) x0 (fun t => vec b.D b.cb (b.p (b.ks t))) (0 + 1) = x0 := rfl
    simp only [h2, hk0] at h1
    rw [h1, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hx0, inner_vec _ ok.hX, inner_vec _ ok.hX,
      inner_vec _ (ok.hP 0 (by have := ok.hN; have := ok.ht; omega))]
    have h3 : ((dot b.X0 b.X0 + 999 * (2 * dot b.X0 (b.p 0) - dot (b.p 0) (b.p 0) - 2 * b.h 0) : ℤ) : ℝ) ≤ ((2000 * b.W : ℤ) : ℝ) := by exact_mod_cast ok.W
    push_cast at h3
    rw [le_div_iff₀ h4]
    have h5 : (1 / 1000 / 2 * ((dot b.X0 b.X0 : ℝ) / 4 ^ b.cb) + (1 - 1 / 1000) * ((dot b.X0 (b.p 0) : ℝ) / 4 ^ b.cb - (dot (b.p 0) (b.p 0) : ℝ) / 4 ^ b.cb / 2 - b.h 0 / 4 ^ b.cb)) * 4 ^ b.cb
        = 1 / 1000 / 2 * (dot b.X0 b.X0 : ℝ) + (1 - 1 / 1000) * ((dot b.X0 (b.p 0) : ℝ) - (dot (b.p 0) (b.p 0) : ℝ) / 2 - b.h 0) := by field_simp; ring
    rw [h5]; linarith
  · intro β γ hin t ht
    rw [(hfol β γ hin t ht.le).2 ht]
    obtain ⟨_, h1, h2⟩ := hvert β γ hin t ht
    simp only at h1 h2
    rw [h1]
    have h3 := sq_nonneg ‖pre β γ x0 (fun t => vec b.D b.cb (b.p (b.ks t))) (t + 1)‖
    linarith

end Tuning
