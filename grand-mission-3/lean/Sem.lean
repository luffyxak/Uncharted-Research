import Checker
import Scalar

/-! What the packed step computes, lane by lane. -/

namespace Tuning
open Finset

namespace Cst
variable (c : Cst)
abbrev I : ℕ := c.D1 + 1
abbrev L : ℕ := c.n * c.J + c.n * c.J * c.D1
end Cst

/-- range exponents of the monomials are part of the shape -/
structure Good (c : Cst) (qe : ℕ → ℕ) : Prop where
  hn : 0 < c.n
  hD1 : 0 < c.D1
  hD2 : 0 < c.D2
  hw : c.s + c.r + 8 ≤ c.w
  hq : ∀ e < c.I * c.J, qe e ≤ c.r
  hM : c.I * c.J ≤ 2 ^ c.s
  ones : c.ones = pk c.w (fun _ => 1) c.L
  I1 : c.I1 = pk c.w (fun x => if x < c.n * c.J then 0 else 1) c.L
  J1 : c.J1 = pk c.w (fun x => if x / c.n % c.J = 0 then 0 else 1) c.L
  R0 : c.R0 = pk c.w (fun x => if x < c.n then 1 else 0) c.L
  R1 : c.R1 = pk c.w (fun x => if x / c.n = 1 then 1 else 0) c.L
  Jm : c.Jm = pk c.w (fun x => if x / c.n % c.J < c.D2 then 2 ^ c.w - 1 else 0) c.L
  msk : c.msk = pk c.w (fun _ => 2 ^ (c.w - c.s) - 1) c.L
  K1 : c.K1 = pk c.w (fun x => 2 ^ qe (x / c.n)) c.L
  K2 : c.K2 = pk c.w (fun x => 2 ^ c.w - 2 ^ (qe (x / c.n) + 1)) c.L
  E0 : c.E0 = pk c.w (fun x => if x % c.n = 0 then 2 ^ c.w - 1 else 0) c.L

section index
variable {n J : ℕ}

lemma idx_div {i j l : ℕ} (hl : l < n) : ((i * J + j) * n + l) / n = i * J + j := by
  rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl, add_zero]
lemma idx_mod {i j l : ℕ} (hl : l < n) : ((i * J + j) * n + l) % n = l := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
lemma idx_i {i j : ℕ} (hj : j < J) : (i * J + j) / J = i := by
  rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
lemma idx_j {i j : ℕ} (hj : j < J) : (i * J + j) % J = j := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

lemma lane_cases {D : ℕ} (hn : 0 < n) (hJ : 0 < J) {P : ℕ → Prop}
    (h : ∀ i ≤ D, ∀ j < J, ∀ l < n, P ((i * J + j) * n + l)) : ∀ x < n * J + n * J * D, P x := by
  intro x hx
  have e1 := Nat.div_add_mod x n
  have e2 := Nat.div_add_mod (x / n) J
  have h1 : x / n < J * (D + 1) := by
    rw [Nat.div_lt_iff_lt_mul hn]; calc x < _ := hx
      _ = _ := by ring
  have h2 : x / n / J < D + 1 := by rw [Nat.div_lt_iff_lt_mul hJ, mul_comm]; exact h1
  have := h (x / n / J) (by omega) (x / n % J) (Nat.mod_lt _ hJ) (x % n) (Nat.mod_lt _ hn)
  have e : (x / n / J * J + x / n % J) * n + x % n = x := by
    rw [mul_comm (x / n / J) J, e2, mul_comm (x / n) n, e1]
  rwa [e] at this

lemma lane_repr {c : Cst} (hn : 0 < c.n) {x : ℕ} (hx : x < c.L) :
    ∃ i j l, i ≤ c.D1 ∧ j < c.J ∧ l < c.n ∧ x = (i * c.J + j) * c.n + l := by
  refine lane_cases (P := fun x => ∃ i j l, i ≤ c.D1 ∧ j < c.J ∧ l < c.n ∧ x = (i * c.J + j) * c.n + l) hn (Nat.succ_pos _) ?_ x hx
  intro i hi j hj l hl
  exact ⟨i, j, l, hi, hj, hl, rfl⟩

lemma idx_lt {D i j l : ℕ} (hi : i ≤ D) (hj : j < J) (hl : l < n) : (i * J + j) * n + l < n * J + n * J * D := by
  have h1 : i * J + j + 1 ≤ D * J + J := by
    have := Nat.mul_le_mul_right J hi; omega
  have h2 := Nat.mul_le_mul_right n h1
  calc (i * J + j) * n + l < (i * J + j + 1) * n := by rw [Nat.succ_mul]; omega
    _ ≤ _ := h2
    _ = _ := by ring
end index

/-- shift by one power of `ε₁` -/
lemma shift1 (c : Cst) {f : ℕ → ℕ} (hf : ∀ x < c.L, f x < 2 ^ c.w) :
    pk c.w f c.L % 2 ^ (c.w * (c.n * c.J * c.D1)) * 2 ^ (c.w * (c.n * c.J))
      = pk c.w (fun x => if x < c.n * c.J then 0 else f (x - c.n * c.J)) c.L := by
  have h1 : c.L = c.n * c.J * c.D1 + c.n * c.J := add_comm _ _
  rw [h1, pk_mod _ fun i hi => hf i (by rw [h1]; omega), pk_shl, add_comm]

/-- shift by one power of `ε₂` -/
lemma shift2 {c : Cst} {qe : ℕ → ℕ} (hc : Good c qe) {f : ℕ → ℕ} (hf : ∀ x < c.L, f x < 2 ^ c.w) :
    Nat.land (pk c.w f c.L) c.Jm * 2 ^ (c.w * c.n)
      = pk c.w (fun x => if x < c.n then 0 else if (x - c.n) / c.n % c.J < c.D2 then f (x - c.n) else 0) c.L := by
  have hw : 0 < c.w := by have := hc.hw; omega
  have hJ : 0 < c.J := Nat.succ_pos _
  have h2 : 0 < 2 ^ c.w := by positivity
  have e1 : Nat.land (pk c.w f c.L) c.Jm = pk c.w (fun x => if x / c.n % c.J < c.D2 then f x else 0) c.L := by
    show pk c.w f c.L &&& c.Jm = _
    rw [hc.Jm, pk_land hw hf]
    · apply pk_congr; intro x hx
      dsimp only
      split_ifs with h
      · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hf x hx)]
      · simp
    · intro x _; dsimp only; split_ifs <;> omega
  rw [e1, pk_shl]
  -- the top block is empty
  have e2 : c.n + c.L = c.L + c.n := add_comm _ _
  rw [e2, pk_split]
  have e3 : pk c.w (fun i => (fun x => if x < c.n then 0 else if (x - c.n) / c.n % c.J < c.D2 then f (x - c.n) else 0) (c.L + i)) c.n = 0 := by
    have : pk c.w (fun i => (fun x => if x < c.n then 0 else if (x - c.n) / c.n % c.J < c.D2 then f (x - c.n) else 0) (c.L + i)) c.n
        = pk c.w (fun _ => 0 * 0) c.n := by
      apply pk_congr; intro i hi
      have hn := hc.hn
      have h3 : c.L + i - c.n = (c.D1 * c.J + c.D2) * c.n + i := by
        have : c.L = (c.D1 * c.J + c.D2) * c.n + c.n := by simp only [Cst.L, Cst.J]; ring
        omega
      have h4 : ¬ c.L + i < c.n := by
        have : c.L = (c.D1 * c.J + c.D2) * c.n + c.n := by simp only [Cst.L, Cst.J]; ring
        omega
      simp only [h4, if_false, h3]
      rw [idx_div hi, idx_j (by simp [Cst.J])]
      simp
    rw [this, ← pk_mul, zero_mul]
  rw [e3, mul_zero, add_zero]

/-- biased lanes of a table of integer coefficients -/
def lane (c : Cst) (u : ℕ → ℕ → ℕ → ℤ) (x : ℕ) : ℕ := ((c.H : ℤ) + u (x / c.n / c.J) (x / c.n % c.J) (x % c.n)).toNat

/-- `|u| ≤ 2^r` on the table -/
def Bdd (c : Cst) (u : ℕ → ℕ → ℕ → ℤ) : Prop := ∀ i ≤ c.D1, ∀ j < c.J, ∀ l < c.n, |u i j l| ≤ 2 ^ c.r

/-- exact numerator of the step -/
def num (a : Cell) (u up : ℕ → ℕ → ℕ → ℤ) (f : ℕ → ℤ) (i j l : ℕ) : ℤ :=
  a.p * u i j l + a.p1 * (if i = 0 then 0 else u (i - 1) j l)
    - (a.q * up i j l + a.q1 * (if i = 0 then 0 else up (i - 1) j l)
      + a.g * (u i j l + if i = 0 ∧ j = 0 then f l else 0)
      + a.h * (if j = 0 then 0 else u i (j - 1) l + if i = 0 ∧ j = 1 then f l else 0))

def next (c : Cst) (a : Cell) (u up : ℕ → ℕ → ℕ → ℤ) (f : ℕ → ℤ) (i j l : ℕ) : ℤ := num a u up f i j l / 2 ^ c.s

/-- sizes that keep every lane inside its box -/
def Fits (c : Cst) (a : Cell) : Prop :=
  (a.p + a.p1 + a.q + a.q1 + a.g + a.h) * 2 ^ c.r + (a.g + a.h) * a.HF ≤ 2 ^ c.s * 2 ^ (c.r + 2) ∧ a.HF * 8 ≤ 2 ^ c.w

lemma num_bound {c : Cst} {a : Cell} (hfit : Fits c a) {u up : ℕ → ℕ → ℕ → ℤ} {f : ℕ → ℤ} (hu : Bdd c u) (hup : Bdd c up)
    (hf : ∀ l < c.n, |f l| ≤ a.HF) {i j l : ℕ} (hi : i ≤ c.D1) (hj : j < c.J) (hl : l < c.n) :
    |num a u up f i j l| ≤ 2 ^ c.s * 2 ^ (c.r + 2) := by
  have b1 := abs_le.1 (hu i hi j hj l hl)
  have b2 := abs_le.1 (hup i hi j hj l hl)
  have b3 : |(if i = 0 then 0 else u (i - 1) j l)| ≤ 2 ^ c.r := by
    split_ifs; · simp
    · exact hu _ (by omega) j hj l hl
  have b4 : |(if i = 0 then 0 else up (i - 1) j l)| ≤ 2 ^ c.r := by
    split_ifs; · simp
    · exact hup _ (by omega) j hj l hl
  have b5 : |(if i = 0 ∧ j = 0 then f l else 0)| ≤ a.HF := by
    split_ifs; · exact hf l hl
    · simp
  have b6 : |(if j = 0 then 0 else u i (j - 1) l + if i = 0 ∧ j = 1 then f l else 0)| ≤ 2 ^ c.r + a.HF := by
    split_ifs
    · simp; positivity
    · exact (abs_add_le _ _).trans (add_le_add (hu i hi _ (by omega) l hl) (hf l hl))
    · rw [add_zero]; exact (hu i hi _ (by omega) l hl).trans (by simp)
  have hf' : (((a.p + a.p1 + a.q + a.q1 + a.g + a.h) * 2 ^ c.r + (a.g + a.h) * a.HF : ℕ) : ℤ) ≤ ((2 ^ c.s * 2 ^ (c.r + 2) : ℕ) : ℤ) := by
    exact_mod_cast hfit.1
  push_cast at hf'
  unfold num
  set v3 := (if i = 0 then 0 else u (i - 1) j l)
  set v4 := (if i = 0 then 0 else up (i - 1) j l)
  set v5 := (if i = 0 ∧ j = 0 then f l else 0)
  set v6 := (if j = 0 then 0 else u i (j - 1) l + if i = 0 ∧ j = 1 then f l else 0)
  have m1 : |(a.p : ℤ) * u i j l| ≤ a.p * 2 ^ c.r := by rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left (hu i hi j hj l hl) (by positivity)
  have m2 : |(a.q : ℤ) * up i j l| ≤ a.q * 2 ^ c.r := by rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left (hup i hi j hj l hl) (by positivity)
  have m3 : |(a.p1 : ℤ) * v3| ≤ a.p1 * 2 ^ c.r := by rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left b3 (by positivity)
  have m4 : |(a.q1 : ℤ) * v4| ≤ a.q1 * 2 ^ c.r := by rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left b4 (by positivity)
  have m5 : |(a.g : ℤ) * (u i j l + v5)| ≤ a.g * (2 ^ c.r + a.HF) := by
    rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hu i hi j hj l hl) b5)) (by positivity)
  have m6 : |(a.h : ℤ) * v6| ≤ a.h * (2 ^ c.r + a.HF) := by rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left b6 (by positivity)
  rw [abs_le] at *
  constructor <;> linarith

lemma lane_cast {c : Cst} {u : ℕ → ℕ → ℕ → ℤ} (hu : Bdd c u) {i j l : ℕ} (hi : i ≤ c.D1) (hj : j < c.J) (hl : l < c.n) :
    (lane c u ((i * c.J + j) * c.n + l) : ℤ) = 2 ^ (c.r + 3) + u i j l := by
  unfold lane
  rw [idx_div hl, idx_mod hl, idx_i hj, idx_j hj]
  have h1 := abs_le.1 (hu i hi j hj l hl)
  have h2 : (0 : ℤ) < 2 ^ c.r := by positivity
  have h3 : (2 : ℤ) ^ (c.r + 3) = 8 * 2 ^ c.r := by ring
  rw [Int.toNat_of_nonneg]
  · simp [Cst.H]
  · simp only [Cst.H]; push_cast; rw [h3]; linarith

lemma lane_lt {c : Cst} {qe : ℕ → ℕ} (hc : Good c qe) {u : ℕ → ℕ → ℕ → ℤ} (hu : Bdd c u) : ∀ x < c.L, lane c u x * 8 < 2 ^ c.w := by
  intro x hx
  obtain ⟨i, j, l, hi, hj, hl, rfl⟩ := lane_repr hc.hn hx
  have h1 := lane_cast hu hi hj hl
  have h2 := abs_le.1 (hu i hi j hj l hl)
  have h3 : (2 : ℤ) ^ (c.r + 3) = 8 * 2 ^ c.r := by ring
  have h4 : 2 ^ (c.r + 8) ≤ 2 ^ c.w := Nat.pow_le_pow_right (by norm_num) (by have := hc.hw; omega)
  have h5 : 2 ^ (c.r + 8) = 256 * 2 ^ c.r := by ring
  have h6 : 0 < 2 ^ c.r := by positivity
  have h7 : ((lane c u ((i * c.J + j) * c.n + l) : ℕ) : ℤ) ≤ ((9 * 2 ^ c.r : ℕ) : ℤ) := by push_cast; rw [h1, h3]; linarith
  have h8 : lane c u ((i * c.J + j) * c.n + l) ≤ 9 * 2 ^ c.r := by exact_mod_cast h7
  omega

/-- packed forcing: biased by `HF` in the first `n` lanes -/
def forc (c : Cst) (a : Cell) (f : ℕ → ℤ) (x : ℕ) : ℕ := if x < c.n then ((a.HF : ℤ) + f x).toNat else 0

theorem stepP_eq {c : Cst} {qe : ℕ → ℕ} (hc : Good c qe) {a : Cell} (hfit : Fits c a) {u up : ℕ → ℕ → ℕ → ℤ} {f : ℕ → ℤ}
    (hu : Bdd c u) (hup : Bdd c up) (hf : ∀ l < c.n, |f l| ≤ a.HF) :
    stepP c a (2 ^ (c.w * (c.n * c.J * c.D1))) (2 ^ (c.w * (c.n * c.J))) (2 ^ (c.w * c.n)) (2 ^ c.s) (cst0 c a) (cst1 c a)
      (pk c.w (lane c u) c.L) (pk c.w (lane c up) c.L) (pk c.w (forc c a f) c.L) = pk c.w (lane c (next c a u up f)) c.L := by
  have hJ : 0 < c.J := Nat.succ_pos _
  have hn := hc.hn
  have lu := lane_lt hc hu
  have lup := lane_lt hc hup
  have hZ : ∀ x < c.L, lane c u x + forc c a f x < 2 ^ c.w := by
    intro x hx
    have h1 := lu x hx
    have h2 := hfit.2
    have h3 : forc c a f x ≤ 2 * a.HF := by
      unfold forc; split_ifs with h
      · have := abs_le.1 (hf x h); omega
      · omega
    omega
  unfold stepP cst0 cst1
  rw [shift1 c fun x hx => by have := lu x hx; omega, shift1 c fun x hx => by have := lup x hx; omega, pk_add (lane c u) (forc c a f),
    shift2 hc hZ, hc.ones, hc.I1, hc.J1, hc.R0, hc.R1]
  simp only [pk_mul, pk_add]
  -- the identity in one lane
  have key : ∀ x < c.L,
      a.p * lane c u x + a.p1 * (if x < c.n * c.J then 0 else lane c u (x - c.n * c.J)) +
        ((2 ^ c.s * c.H + a.q * c.H + a.g * c.H) * 1 + a.q1 * c.H * (if x < c.n * c.J then 0 else 1)
          + a.h * c.H * (if x / c.n % c.J = 0 then 0 else 1) + a.g * a.HF * (if x < c.n then 1 else 0)
          + a.h * a.HF * (if x / c.n = 1 then 1 else 0))
      = (a.q * lane c up x + a.q1 * (if x < c.n * c.J then 0 else lane c up (x - c.n * c.J)) + a.g * (lane c u x + forc c a f x)
          + a.h * (if x < c.n then 0 else if (x - c.n) / c.n % c.J < c.D2 then lane c u (x - c.n) + forc c a f (x - c.n) else 0)
          + (a.p * c.H * 1 + a.p1 * c.H * (if x < c.n * c.J then 0 else 1)))
        + ((2 ^ c.s * c.H : ℤ) + num a u up f (x / c.n / c.J) (x / c.n % c.J) (x % c.n)).toNat ∧
      0 ≤ (2 ^ c.s * c.H : ℤ) + num a u up f (x / c.n / c.J) (x / c.n % c.J) (x % c.n) := by
    intro x hx
    obtain ⟨i, j, l, hi, hj, hl, rfl⟩ := lane_repr hn hx
    have hb := abs_le.1 (num_bound hfit hu hup hf hi hj hl)
    have h0 : (0 : ℤ) ≤ (2 ^ c.s * c.H : ℤ) + num a u up f i j l := by
      have h3 : (2 : ℤ) ^ (c.r + 3) = 2 * 2 ^ (c.r + 2) := by ring
      have h4 : (0 : ℤ) < 2 ^ c.s * 2 ^ (c.r + 2) := by positivity
      simp only [Cst.H]; push_cast; rw [h3]; linarith
    have eL : (i * c.J + j) * c.n + l < c.n * c.J ↔ i = 0 := by
      constructor
      · intro h
        by_contra h1
        have h2 : c.J * c.n ≤ (i * c.J + j) * c.n := Nat.mul_le_mul_right _ (by have := Nat.le_mul_of_pos_left c.J (by omega : 0 < i); omega)
        rw [mul_comm c.J] at h2; omega
      · rintro rfl
        have h2 := Nat.mul_le_mul_right c.n (show j + 1 ≤ c.J from hj)
        rw [mul_comm c.J, Nat.succ_mul] at h2
        rw [zero_mul, zero_add]; omega
    have en : (i * c.J + j) * c.n + l < c.n ↔ i = 0 ∧ j = 0 := by
      constructor
      · intro h
        have h1 : i * c.J + j = 0 := by
          by_contra h1
          have := Nat.le_mul_of_pos_left c.n (Nat.pos_of_ne_zero h1); omega
        have h2 : i * c.J = 0 := by omega
        rcases Nat.mul_eq_zero.1 h2 with h3 | h3
        · exact ⟨h3, by omega⟩
        · omega
      · rintro ⟨rfl, rfl⟩; simpa using hl
    have e1 : i * c.J + j = 1 ↔ i = 0 ∧ j = 1 := by
      constructor
      · intro h
        have hJ2 : 2 ≤ c.J := by have := hc.hD2; simp only [Cst.J]; omega
        have h1 : i = 0 := by
          by_contra h1
          have := Nat.le_mul_of_pos_left c.J (Nat.pos_of_ne_zero h1); omega
        subst h1; exact ⟨rfl, by omega⟩
      · rintro ⟨rfl, rfl⟩; simp
    rw [idx_div hl, idx_mod hl, idx_i hj, idx_j hj]
    refine ⟨?_, h0⟩
    have hT := Int.toNat_of_nonneg h0
    have cu := lane_cast hu hi hj hl
    have cup := lane_cast hup hi hj hl
    have v3 : ((if (i * c.J + j) * c.n + l < c.n * c.J then 0 else lane c u ((i * c.J + j) * c.n + l - c.n * c.J) : ℕ) : ℤ)
        = if i = 0 then 0 else 2 ^ (c.r + 3) + u (i - 1) j l := by
      simp only [eL]
      by_cases h : i = 0
      · simp [h]
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have e : ((k + 1) * c.J + j) * c.n + l - c.n * c.J = (k * c.J + j) * c.n + l := by
          have : ((k + 1) * c.J + j) * c.n + l = (k * c.J + j) * c.n + l + c.n * c.J := by ring
          omega
        rw [if_neg h, if_neg h, e, lane_cast hu (by omega) hj hl]; simp
    have v4 : ((if (i * c.J + j) * c.n + l < c.n * c.J then 0 else lane c up ((i * c.J + j) * c.n + l - c.n * c.J) : ℕ) : ℤ)
        = if i = 0 then 0 else 2 ^ (c.r + 3) + up (i - 1) j l := by
      simp only [eL]
      by_cases h : i = 0
      · simp [h]
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have e : ((k + 1) * c.J + j) * c.n + l - c.n * c.J = (k * c.J + j) * c.n + l := by
          have : ((k + 1) * c.J + j) * c.n + l = (k * c.J + j) * c.n + l + c.n * c.J := by ring
          omega
        rw [if_neg h, if_neg h, e, lane_cast hup (by omega) hj hl]; simp
    have v5 : (forc c a f ((i * c.J + j) * c.n + l) : ℤ) = if i = 0 ∧ j = 0 then (a.HF : ℤ) + f l else 0 := by
      unfold forc
      simp only [en]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        have := abs_le.1 (hf l hl)
        rw [zero_mul, zero_add, zero_mul, zero_add, Int.toNat_of_nonneg (by linarith)]
      · rfl
    have v6 : ((if (i * c.J + j) * c.n + l < c.n then 0 else if ((i * c.J + j) * c.n + l - c.n) / c.n % c.J < c.D2 then
          lane c u ((i * c.J + j) * c.n + l - c.n) + forc c a f ((i * c.J + j) * c.n + l - c.n) else 0 : ℕ) : ℤ)
        = if j = 0 then 0 else 2 ^ (c.r + 3) + u i (j - 1) l + if i = 0 ∧ j = 1 then (a.HF : ℤ) + f l else 0 := by
      by_cases h : j = 0
      · subst h
        rw [if_pos rfl]
        split_ifs with h1 h2
        · rfl
        · exfalso
          rw [en] at h1
          obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
          have e : ((k + 1) * c.J + 0) * c.n + l - c.n = (k * c.J + c.D2) * c.n + l := by
            have : ((k + 1) * c.J + 0) * c.n + l = (k * c.J + c.D2) * c.n + l + c.n := by simp only [Cst.J]; ring
            omega
          rw [e, idx_div hl, idx_j (by simp [Cst.J])] at h2
          omega
        · rfl
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have e : (i * c.J + (k + 1)) * c.n + l - c.n = (i * c.J + k) * c.n + l := by
          have : (i * c.J + (k + 1)) * c.n + l = (i * c.J + k) * c.n + l + c.n := by ring
          omega
        have h1 : ¬ (i * c.J + (k + 1)) * c.n + l < c.n := by rw [en]; omega
        have hk : k < c.J := by omega
        have hk2 : k < c.D2 := by simp only [Cst.J] at hj; omega
        rw [if_neg h1, if_neg h, e, idx_div hl, idx_j hk, if_pos hk2]
        push_cast
        rw [lane_cast hu hi hk hl]
        have en2 : (i * c.J + k) * c.n + l < c.n ↔ i = 0 ∧ k = 0 := by
          constructor
          · intro h
            have h1 : i * c.J + k = 0 := by
              by_contra h1
              have := Nat.le_mul_of_pos_left c.n (Nat.pos_of_ne_zero h1); omega
            have h2 : i * c.J = 0 := by omega
            rcases Nat.mul_eq_zero.1 h2 with h3 | h3
            · exact ⟨h3, by omega⟩
            · omega
          · rintro ⟨rfl, rfl⟩; simpa using hl
        have v : (forc c a f ((i * c.J + k) * c.n + l) : ℤ) = if i = 0 ∧ k + 1 = 1 then (a.HF : ℤ) + f l else 0 := by
          unfold forc
          simp only [en2]
          split_ifs with h h' h'
          · obtain ⟨rfl, rfl⟩ := h
            have := abs_le.1 (hf l hl)
            rw [zero_mul, zero_add, zero_mul, zero_add, Int.toNat_of_nonneg (by linarith)]
          · exact absurd ⟨h.1, by omega⟩ h'
          · exact absurd ⟨h'.1, by omega⟩ h
          · rfl
        rw [v]; simp
    generalize (if (i * c.J + j) * c.n + l < c.n * c.J then 0 else lane c u ((i * c.J + j) * c.n + l - c.n * c.J)) = A3 at v3 ⊢
    generalize (if (i * c.J + j) * c.n + l < c.n * c.J then 0 else lane c up ((i * c.J + j) * c.n + l - c.n * c.J)) = A4 at v4 ⊢
    generalize (if (i * c.J + j) * c.n + l < c.n then 0 else if ((i * c.J + j) * c.n + l - c.n) / c.n % c.J < c.D2 then
          lane c u ((i * c.J + j) * c.n + l - c.n) + forc c a f ((i * c.J + j) * c.n + l - c.n) else 0) = A6 at v6 ⊢
    generalize forc c a f ((i * c.J + j) * c.n + l) = A5 at v5 ⊢
    generalize lane c u ((i * c.J + j) * c.n + l) = A1 at cu ⊢
    generalize lane c up ((i * c.J + j) * c.n + l) = A2 at cup ⊢
    generalize ((2 ^ c.s * c.H : ℤ) + num a u up f i j l).toNat = A0 at hT ⊢
    simp only [eL, en, e1]
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [v3, v4, v5, v6, cu, cup, hT]
    simp only [num, Cst.H]
    push_cast
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;> simp [hi0, hj0, hj1] <;> ring
  rw [pk_sub fun x hx => by rw [(key x hx).1]; exact Nat.le_add_right _ _]
  rw [hc.msk]
  have hs : c.s < c.w := by have := hc.hw; omega
  have e5 : ∀ x < c.L, ((2 ^ c.s * c.H : ℤ) + num a u up f (x / c.n / c.J) (x / c.n % c.J) (x % c.n)).toNat < 2 ^ c.w := by
    intro x hx
    obtain ⟨i, j, l, hi, hj, hl, rfl⟩ := lane_repr hn hx
    rw [idx_div hl, idx_mod hl, idx_i hj, idx_j hj]
    have hb := abs_le.1 (num_bound hfit hu hup hf hi hj hl)
    have h1 : (2 : ℤ) ^ (c.s + c.r + 8) ≤ 2 ^ c.w := pow_le_pow_right₀ (by norm_num) hc.hw
    have h2 : (2 : ℤ) ^ (c.s + c.r + 8) = 64 * (2 ^ c.s * 2 ^ (c.r + 2)) := by ring
    have h3 : (2 : ℤ) ^ (c.r + 3) = 2 * 2 ^ (c.r + 2) := by ring
    have h4 : (0 : ℤ) < 2 ^ c.s * 2 ^ (c.r + 2) := by positivity
    rw [Int.toNat_lt' (by positivity)]
    simp only [Cst.H]; push_cast; rw [h3]; linarith
  rw [pk_congr (g := fun x => ((2 ^ c.s * c.H : ℤ) + num a u up f (x / c.n / c.J) (x / c.n % c.J) (x % c.n)).toNat)
    fun x hx => by dsimp only; rw [(key x hx).1, Nat.add_sub_cancel_left]]
  refine Eq.trans (pk_shr hs e5) ?_
  apply pk_congr
  intro x hx
  have h0 := (key x hx).2
  unfold lane next
  generalize num a u up f (x / c.n / c.J) (x / c.n % c.J) (x % c.n) = N at h0 ⊢
  have h1 : ((c.H : ℤ) + N / 2 ^ c.s) = (2 ^ c.s * c.H + N) / 2 ^ c.s := by
    rw [Int.add_ediv_of_dvd_left (Dvd.intro _ rfl), Int.mul_ediv_cancel_left _ (by positivity)]
  rw [h1]
  obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hM, Int.toNat_natCast]
  norm_cast

end Tuning
