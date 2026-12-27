import Qd
import Blk
import Outer

/-! The cover of the middle region: a tree of rectangles in (momentum, step). -/

namespace Tuning

/-- one precision class for the quadratic cells -/
structure QPar where
  (c : Cst) (qe : List ℕ) (b1 b2 e : ℕ)

def QPar.q (p : QPar) (i : ℕ) : ℕ := p.qe.getD i 0
structure QPar.Ok (p : QPar) : Prop where
  good : Good p.c p.q
  n1 : p.c.n = 1
  b1 : B1 p.c p.q = p.b1
  b2 : B2 p.c p.q = p.b2

/-- a rectangle `b1 ≤ 2^36 β ≤ b2`, `g1 ≤ 2^36 γ/1000 ≤ g2` -/
structure Rect where
  (b1 b2 g1 g2 : ℕ)

def Rect.Mem (r : Rect) (β γ : ℝ) : Prop :=
  (r.b1 : ℝ) ≤ 2 ^ 36 * β ∧ 2 ^ 36 * β ≤ r.b2 ∧ (r.g1 : ℝ) ≤ 2 ^ 36 * (γ / 1000) ∧ 2 ^ 36 * (γ / 1000) ≤ r.g2

inductive Tr where
  | big | early | slow | pair
  | q (i : ℕ)
  | b (j i : ℕ)
  | B (m : ℕ) (l r : Tr)
  | G (m : ℕ) (lo hi : Tr)

def Rect.qc (r : Rect) (kp : ℕ) : QCell := ⟨(r.b1 + r.b2) / 2, r.b2 - (r.b1 + r.b2) / 2, (r.g1 + r.g2) / 2, r.g2 - (r.g1 + r.g2) / 2, kp⟩

/-- the block cell of a rectangle, units `2^-40` -/
def Rect.bc (HF : ℕ) (r : Rect) : Cell where
  p := 2 ^ 40 + 16 * ((r.b1 + r.b2) / 2)
  p1 := 16 * (r.b2 - (r.b1 + r.b2) / 2)
  q := 16 * ((r.b1 + r.b2) / 2)
  q1 := 16 * (r.b2 - (r.b1 + r.b2) / 2)
  g := 16 * ((r.g1 + r.g2) / 2)
  h := 16 * (r.g2 - (r.g1 + r.g2) / 2)
  HF := HF
  U := 2 ^ 41 / (2 ^ 40 - 16 * r.b2) + 1

def Rect.eqb (r s : Rect) : Bool := Nat.beq r.b1 s.b1 && Nat.beq r.b2 s.b2 && Nat.beq r.g1 s.g1 && Nat.beq r.g2 s.g2

lemma Rect.eq_of_eqb {r s : Rect} (h : r.eqb s = true) : r = s := by
  simp only [Rect.eqb, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  cases r; cases s
  simp only at h1 h2 h3 h4
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4]

def leafQ (ps : List QPar) (r : Rect) (kp k : ℕ) (third : Bool) : Bool :=
  match ps[k]? with
  | some p => Nat.blt 0 kp && quadC p.c p.b1 p.b2 (p.qe.getD 0 0) 36 p.e 291 third (r.qc kp)
  | none => false

/-- a cell for the quadratics: rectangle, normalisation, precision class, whether the third curvature is used -/
structure QLeaf where
  (r : Rect) (kp k : ℕ) (third : Bool)

def QLeaf.ok (ps : List QPar) (x : QLeaf) : Bool := leafQ ps x.r x.kp x.k x.third

def leafI (Qs : List QLeaf) (r : Rect) (i : ℕ) : Bool :=
  match Qs[i]? with
  | some x => x.r.eqb r
  | none => false

def leafB (Ls : List (List Rect)) (r : Rect) (j i : ℕ) : Bool :=
  match Ls[j]? with
  | some L => match L[i]? with
    | some s => s.eqb r
    | none => false
  | none => false

def chk (Qs : List QLeaf) (Ls : List (List Rect)) : Tr → Rect → Bool
  | .big, r => Nat.ble (2 * 2 ^ 36 + 2 * r.b2) (1000 * r.g1)
  | .early, r => Nat.ble (10000 * r.b2) (10036 * 2 ^ 36) && Nat.ble (10000000 * r.g2) (35 * 2 ^ 36)
  | .slow, r => Nat.ble (98970000 * r.g2 + 1030000 * r.b2) (1019391 * 2 ^ 36)
  | .pair, r => Nat.blt (2 ^ 36) r.b1 && Nat.ble (32 * r.g2 * (2 ^ 36 + r.b2)) ((r.b1 - 2 ^ 36) ^ 2)
  | .q i, r => leafI Qs r i
  | .b j i, r => leafB Ls r j i
  | .B m l t, r => chk Qs Ls l ⟨r.b1, m, r.g1, r.g2⟩ && chk Qs Ls t ⟨m, r.b2, r.g1, r.g2⟩
  | .G m l t, r => chk Qs Ls l ⟨r.b1, r.b2, r.g1, m⟩ && chk Qs Ls t ⟨r.b1, r.b2, m, r.g2⟩

/-- what we want at a setting: the quadratics are enough, or it lies in a certified cell of a block -/
def Safe (Ls : List (List Rect)) (β γ : ℝ) : Prop :=
  (∀ t < 291, 1 < QS β γ (t + 1)) ∨ ∃ j : ℕ, ∃ L : List Rect, Ls[j]? = some L ∧ ∃ r ∈ L, Rect.Mem r β γ

lemma mid_abs {b1 b2 : ℕ} {x : ℝ} (h1 : (b1 : ℝ) ≤ x) (h2 : x ≤ b2) : |x - ((b1 + b2) / 2 : ℕ)| ≤ (b2 - (b1 + b2) / 2 : ℕ) := by
  have h3 : b1 ≤ b2 := by exact_mod_cast h1.trans h2
  have h4 : (b1 + b2) / 2 ≤ b2 := by omega
  have h5 : 2 * ((b1 + b2) / 2) ≤ b1 + b2 := by omega
  have h6 : (2 : ℝ) * ((b1 + b2) / 2 : ℕ) ≤ b1 + b2 := by exact_mod_cast h5
  rw [Nat.cast_sub h4, abs_le]
  constructor <;> linarith

theorem chk_sound {ps : List QPar} (hps : ∀ p ∈ ps, p.Ok) {Qs : List QLeaf} (hQs : ∀ x ∈ Qs, x.ok ps = true) {Ls : List (List Rect)} :
    ∀ (t : Tr) (r : Rect), chk Qs Ls t r = true → ∀ β γ : ℝ, r.Mem β γ → Safe Ls β γ := by
  have P : (0 : ℝ) < 2 ^ 36 := by positivity
  intro t
  induction t with
  | big =>
    intro r h β γ hr
    left; intro t _
    have h1 := Nat.le_of_ble_eq_true h
    have h2 : (2 * 2 ^ 36 + 2 * r.b2 : ℝ) ≤ 1000 * r.g1 := by exact_mod_cast h1
    have b0 : (0 : ℝ) ≤ r.b1 := Nat.cast_nonneg _
    refine QS_huge ?_ ?_ _
    · by_contra hc; push_neg at hc
      have := mul_neg_of_pos_of_neg P hc; linarith [hr.1]
    · have : (2 : ℝ) ^ 36 * (2 + 2 * β) ≤ 2 ^ 36 * γ := by linarith [hr.2.1, hr.2.2.1]
      exact le_of_mul_le_mul_left this P
  | early =>
    intro r h β γ hr
    left; intro t ht
    simp only [chk, Bool.and_eq_true] at h
    have h1 : (10000 * r.b2 : ℝ) ≤ 10036 * 2 ^ 36 := by exact_mod_cast Nat.le_of_ble_eq_true h.1
    have h2 : (10000000 * r.g2 : ℝ) ≤ 35 * 2 ^ 36 := by exact_mod_cast Nat.le_of_ble_eq_true h.2
    have b0 : (0 : ℝ) ≤ r.b1 := Nat.cast_nonneg _
    have g0 : (0 : ℝ) ≤ r.g1 := Nat.cast_nonneg _
    refine QS_early ?_ ?_ ?_ ?_ (by omega)
    · by_contra hc; push_neg at hc
      have := mul_neg_of_pos_of_neg P hc; linarith [hr.1]
    · exact le_of_mul_le_mul_left (by linarith [hr.2.1] : (2 : ℝ) ^ 36 * β ≤ 2 ^ 36 * (1 + 36 / 10000)) P
    · by_contra hc; push_neg at hc
      have := mul_neg_of_pos_of_neg P hc; linarith [hr.2.2.1]
    · exact le_of_mul_le_mul_left (by linarith [hr.2.2.2] : (2 : ℝ) ^ 36 * γ ≤ 2 ^ 36 * (35 / 10000)) P
  | slow =>
    intro r h β γ hr
    left; intro t ht
    have h1 : (98970000 * r.g2 + 1030000 * r.b2 : ℝ) ≤ 1019391 * 2 ^ 36 := by exact_mod_cast Nat.le_of_ble_eq_true h
    have b0 : (0 : ℝ) ≤ r.b1 := Nat.cast_nonneg _
    have g0 : (0 : ℝ) ≤ r.g1 := Nat.cast_nonneg _
    refine QS_slow ?_ ?_ ?_ (by omega)
    · by_contra hc; push_neg at hc
      have := mul_neg_of_pos_of_neg P hc; linarith [hr.1]
    · by_contra hc; push_neg at hc
      have := mul_neg_of_pos_of_neg P hc; linarith [hr.2.2.1]
    · exact le_of_mul_le_mul_left (by linarith [hr.2.2.2, hr.2.1] : (2 : ℝ) ^ 36 * (9897 * γ) ≤ 2 ^ 36 * (103000 * (9897 / 10000 - β))) P
  | pair =>
    intro r h β γ hr
    left; intro t _
    simp only [chk, Bool.and_eq_true] at h
    have h0 : 2 ^ 36 < r.b1 := by have := h.1; rw [Nat.blt_eq] at this; exact this
    have h1 : (2 ^ 36 : ℝ) < r.b1 := by exact_mod_cast h0
    have h2 : 32 * (r.g2 : ℝ) * (2 ^ 36 + r.b2) ≤ (r.b1 - 2 ^ 36) ^ 2 := by
      have := Nat.le_of_ble_eq_true h.2
      have h3 : ((32 * r.g2 * (2 ^ 36 + r.b2) : ℕ) : ℝ) ≤ (((r.b1 - 2 ^ 36) ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_pow, Nat.cast_sub h0.le] at h3
      push_cast at h3
      norm_num at h3 ⊢
      exact h3
    have g0 : (0 : ℝ) ≤ r.g1 := Nat.cast_nonneg _
    have g2 : (0 : ℝ) ≤ r.g2 := Nat.cast_nonneg _
    have hβ : 1 < β := lt_of_mul_lt_mul_left (by linarith [hr.1] : (2 : ℝ) ^ 36 * 1 < 2 ^ 36 * β) P.le
    have hγ : 0 ≤ γ := by
      rcases le_or_lt 0 γ with hc | hc
      · exact hc
      · have := mul_neg_of_pos_of_neg P hc; linarith [hr.2.2.1]
    refine QS_pair hβ hγ ?_ _
    have e1 : 32 * (2 ^ 36 * (γ / 1000)) * (2 ^ 36 + 2 ^ 36 * β) ≤ 32 * (r.g2 : ℝ) * (2 ^ 36 + r.b2) :=
      mul_le_mul (by linarith [hr.2.2.2]) (by linarith [hr.2.1]) (by positivity) (by positivity)
    have e2 : ((r.b1 : ℝ) - 2 ^ 36) ^ 2 ≤ (2 ^ 36 * β - 2 ^ 36) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith [hr.1]) 2
    have e3 : ((2 : ℝ) ^ 36 * 2 ^ 36) * (32 * (γ / 1000) * (1 + β)) ≤ (2 ^ 36 * 2 ^ 36) * (β - 1) ^ 2 := by linarith
    exact le_of_mul_le_mul_left e3 (by positivity)
  | q i =>
    intro r h β γ hr
    left; intro t ht
    simp only [chk, leafI] at h
    split at h
    swap
    · simp at h
    rename_i x hx
    have hx' := hQs x (List.mem_of_getElem? hx)
    obtain ⟨r', kp, k, third⟩ := x
    obtain rfl : r' = r := Rect.eq_of_eqb h
    clear h
    have h := hx'
    simp only [QLeaf.ok, leafQ] at h
    split at h
    · rename_i p hp
      have ok := hps p (List.mem_of_getElem? hp)
      rw [Bool.and_eq_true] at h
      have hk : 0 < kp := by have := h.1; rw [Nat.blt_eq] at this; exact this
      have := quad_sound ok.good ok.n1 ok.b1 ok.b2 hk h.2 (β := β) (g := γ / 1000)
        ⟨mid_abs hr.1 hr.2.1, mid_abs hr.2.2.1 hr.2.2.2⟩ t ht
      have h4 := sq_nonneg (q β (16 * (γ / 1000)) (t + 1))
      have h5 := sq_nonneg (q β γ (t + 1))
      unfold QS; linarith
    · simp at h
  | b j i =>
    intro r h β γ hr
    right
    simp only [chk, leafB] at h
    split at h
    · rename_i L hL
      split at h
      · rename_i s hs
        obtain rfl := Rect.eq_of_eqb h
        exact ⟨j, L, hL, s, List.mem_of_getElem? hs, hr⟩
      · simp at h
    · simp at h
  | B m l t ih1 ih2 =>
    intro r h β γ hr
    simp only [chk, Bool.and_eq_true] at h
    rcases le_total (2 ^ 36 * β) (m : ℝ) with h1 | h1
    · exact ih1 _ h.1 β γ ⟨hr.1, h1, hr.2.2⟩
    · exact ih2 _ h.2 β γ ⟨h1, hr.2.1, hr.2.2⟩
  | G m l t ih1 ih2 =>
    intro r h β γ hr
    simp only [chk, Bool.and_eq_true] at h
    rcases le_total (2 ^ 36 * (γ / 1000)) (m : ℝ) with h1 | h1
    · exact ih1 _ h.1 β γ ⟨hr.1, hr.2.1, hr.2.2.1, h1⟩
    · exact ih2 _ h.2 β γ ⟨hr.1, hr.2.1, h1, hr.2.2.2⟩

lemma Rect.inCell {c : Cst} (hs : c.s = 40) {HF : ℕ} {r : Rect} {β γ : ℝ} (hr : r.Mem β γ) : InCell c (r.bc HF) β γ := by
  have h1 := mid_abs hr.1 hr.2.1
  have h2 := mid_abs hr.2.2.1 hr.2.2.2
  have e : (2 : ℝ) ^ 40 = 16 * 2 ^ 36 := by norm_num
  unfold InCell Rect.bc
  rw [hs, e]
  constructor
  · push_cast
    rw [show (16 : ℝ) * 2 ^ 36 * β - 16 * ((r.b1 + r.b2) / 2 : ℕ) = 16 * (2 ^ 36 * β - ((r.b1 + r.b2) / 2 : ℕ)) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  · push_cast
    rw [show (16 : ℝ) * 2 ^ 36 * (γ / 1000) - 16 * ((r.g1 + r.g2) / 2 : ℕ) = 16 * (2 ^ 36 * (γ / 1000) - ((r.g1 + r.g2) / 2 : ℕ)) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith

end Tuning
