import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.ModEq

/-! Packed lanes: `pk w f n = ∑ i<n, f i * 2^(w i)`. Arithmetic on many small numbers at once with a single big `Nat`. -/

namespace Tuning
open Finset

def pk (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pk w f n + f n * 2 ^ (w * n)

variable {w : ℕ}

lemma pk_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) : pk w f n = pk w g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pk]; rw [ih fun i hi => h i (by omega), h n (by omega)]

lemma pk_add (f g : ℕ → ℕ) (n : ℕ) : pk w f n + pk w g n = pk w (fun i => f i + g i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pk]; rw [← ih]; ring

lemma pk_mul (c : ℕ) (f : ℕ → ℕ) (n : ℕ) : c * pk w f n = pk w (fun i => c * f i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pk]; rw [← ih]; ring

lemma pk_sub {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, g i ≤ f i) : pk w f n - pk w g n = pk w (fun i => f i - g i) n := by
  have : pk w (fun i => f i - g i) n + pk w g n = pk w f n := by
    rw [pk_add]; exact pk_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega

lemma pk_lt {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2 ^ w) : pk w f n < 2 ^ (w * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    simp only [pk]
    have h1 := ih fun i hi => h i (by omega)
    have h2 : f n + 1 ≤ 2 ^ w := h n (by omega)
    have h3 := Nat.mul_le_mul_right (2 ^ (w * n)) h2
    rw [Nat.mul_succ, pow_add]
    nlinarith

lemma pk_split (f : ℕ → ℕ) (a b : ℕ) : pk w f (a + b) = pk w f a + 2 ^ (w * a) * pk w (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [pk]
  | succ b ih => rw [← add_assoc]; simp only [pk]; rw [ih, mul_add w a b, pow_add]; ring

lemma pk_mod {f : ℕ → ℕ} {a : ℕ} (b : ℕ) (h : ∀ i < a, f i < 2 ^ w) : pk w f (a + b) % 2 ^ (w * a) = pk w f a := by
  rw [pk_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pk_lt h)]

lemma pk_div {f : ℕ → ℕ} {a : ℕ} (b : ℕ) (h : ∀ i < a, f i < 2 ^ w) :
    pk w f (a + b) / 2 ^ (w * a) = pk w (fun i => f (a + i)) b := by
  rw [pk_split, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (pk_lt h), zero_add]

lemma pk_shl (f : ℕ → ℕ) (a b : ℕ) : pk w f b * 2 ^ (w * a) = pk w (fun i => if i < a then 0 else f (i - a)) (a + b) := by
  rw [pk_split]
  have h0 : pk w (fun i => if i < a then 0 else f (i - a)) a = 0 := by
    have : pk w (fun i => if i < a then 0 else f (i - a)) a = pk w (fun i => 0 * 0) a := pk_congr fun i hi => by simp [hi]
    rw [this, ← pk_mul, zero_mul]
  rw [h0, zero_add, mul_comm]
  congr 1
  exact pk_congr fun i _ => by simp

lemma pk_inj {f g : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) (h : pk w f n = pk w g n) :
    ∀ i < n, f i = g i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h1 := pk_mod (f := f) (a := n) 1 fun i hi => hf i (by omega : i < n + 1)
    have h2 := pk_mod (f := g) (a := n) 1 fun i hi => hg i (by omega : i < n + 1)
    rw [h, h2] at h1
    have h3 := ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega)) h1.symm
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h4 | rfl
    · exact h3 i h4
    · simp only [pk] at h
      rw [h1] at h
      exact Nat.eq_of_mul_eq_mul_right (by positivity) (Nat.add_left_cancel h)

lemma pk_testBit (hw : 0 < w) {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2 ^ w) (i : ℕ) :
    (pk w f n).testBit i = (decide (i < w * n) && (f (i / w)).testBit (i % w)) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have h1 := pk_lt (n := n) fun i hi => h i (by omega : i < n + 1)
    have hs : pk w f (n + 1) = 2 ^ (w * n) * f n + pk w f n := by simp only [pk]; ring
    rw [hs, Nat.testBit_two_pow_mul_add _ h1, ih fun i hi => h i (by omega)]
    split_ifs with h2
    · have : i < w * (n + 1) := by rw [Nat.mul_succ]; omega
      simp [h2, this]
    · by_cases h3 : i < w * (n + 1)
      · rw [Nat.mul_succ] at h3
        have h4 : i / w = n := by
          rw [Nat.div_eq_iff hw]; constructor
          · rw [mul_comm]; omega
          · rw [mul_comm]; omega
        have h5 : i % w = i - w * n := by
          have := Nat.div_add_mod i w; rw [h4] at this; omega
        rw [h4, h5]; simp [Nat.mul_succ, h3]
      · have h4 : f n < 2 ^ (i - w * n) := (h n (by omega)).trans_le (Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_succ] at h3; omega))
        simp [h3, Nat.testBit_lt_two_pow h4]

lemma land_lt {a b : ℕ} (h : a < 2 ^ w) : a &&& b < 2 ^ w := lt_of_le_of_lt Nat.and_le_left h

lemma pk_land (hw : 0 < w) {f g : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) :
    pk w f n &&& pk w g n = pk w (fun i => f i &&& g i) n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, pk_testBit hw hf, pk_testBit hw hg, pk_testBit hw fun i hi => land_lt (hf i hi), Nat.testBit_and]
  cases decide (i < w * n) <;> simp

/-- shift right inside every lane -/
lemma pk_shr {s : ℕ} (hs : s < w) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ w) :
    (pk w f n / 2 ^ s) &&& pk w (fun _ => 2 ^ (w - s) - 1) n = pk w (fun i => f i / 2 ^ s) n := by
  have hw : 0 < w := by omega
  have hm : ∀ i < n, (fun _ => 2 ^ (w - s) - 1) i < 2 ^ w := fun i _ => by
    have h1 : 2 ^ (w - s) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 0 < 2 ^ (w - s) := by positivity
    show 2 ^ (w - s) - 1 < 2 ^ w
    omega
  apply Nat.eq_of_testBit_eq
  intro i
  have hd : ∀ i < n, f i / 2 ^ s < 2 ^ w := fun i hi => (Nat.div_le_self _ _).trans_lt (hf i hi)
  rw [Nat.testBit_and, pk_testBit hw hm, pk_testBit hw hd, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, pk_testBit hw hf,
    Nat.testBit_two_pow_sub_one]
  have e1 := Nat.div_add_mod i w
  have e2 := Nat.mod_lt i hw
  by_cases h1 : i % w < w - s
  · have h2 : (i + s) / w = i / w := by
      rw [Nat.div_eq_iff hw]; rw [mul_comm]; constructor <;> omega
    have h3 : (i + s) % w = i % w + s := by
      have := Nat.div_add_mod (i + s) w; rw [h2] at this; omega
    rw [h2, h3]
    by_cases h4 : i < w * n
    · have h5 : i + s < w * n := by
        have h6 : i / w < n := by rw [Nat.div_lt_iff_lt_mul hw, mul_comm]; exact h4
        have h7 := Nat.mul_le_mul_left w h6
        rw [Nat.succ_eq_add_one, mul_add] at h7
        omega
      simp [h1, h4, h5]
    · simp [h4]
  · by_cases h4 : i < w * n
    · have h6 : i / w < n := by rw [Nat.div_lt_iff_lt_mul hw, mul_comm]; exact h4
      have h7 : f (i / w) < 2 ^ (i % w + s) := (hf _ h6).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [h1, Nat.testBit_lt_two_pow h7]
    · simp [h1, h4]

/-- `pk` in blocks of `n` lanes; reducing modulo `2^(w n) - 1` adds the blocks up. -/
lemma pk_hsum {f : ℕ → ℕ} {n m : ℕ} (hn : 0 < n) (hw : 0 < w)
    (h : ∀ l < n, ∑ e ∈ range m, f (e * n + l) + 1 < 2 ^ w) :
    pk w f (m * n) % (2 ^ (w * n) - 1) = pk w (fun l => ∑ e ∈ range m, f (e * n + l)) n := by
  have h0 : 2 ≤ 2 ^ (w * n) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_pos hw hn)
  have key : ∀ k, pk w f (k * n) ≡ pk w (fun l => ∑ e ∈ range k, f (e * n + l)) n [MOD 2 ^ (w * n) - 1] := by
    intro k
    induction k with
    | zero =>
      simp only [zero_mul, range_zero, sum_empty, pk]
      have : pk w (fun _ => 0) n = 0 := by
        have := pk_mul (w := w) 0 (fun _ => 0) n; simpa using this.symm
      rw [this]
    | succ k ih =>
      rw [Nat.succ_mul, pk_split]
      have e : pk w (fun l => ∑ e ∈ range (k + 1), f (e * n + l)) n
          = pk w (fun l => ∑ e ∈ range k, f (e * n + l)) n + 1 * pk w (fun l => f (k * n + l)) n := by
        rw [one_mul, pk_add]; exact pk_congr fun i _ => by rw [sum_range_succ]
      rw [e]
      refine ih.add (Nat.ModEq.mul_right _ ?_)
      have e2 : 2 ^ (w * (k * n)) = (2 ^ (w * n)) ^ k := by rw [← pow_mul]; congr 1; ring
      rw [e2]
      have h1 : 2 ^ (w * n) ≡ 1 [MOD 2 ^ (w * n) - 1] := by
        have : 2 ^ (w * n) = 1 + (2 ^ (w * n) - 1) := by omega
        conv_lhs => rw [this]
        simp [Nat.ModEq]
      simpa using h1.pow k
  rw [key m]
  apply Nat.mod_eq_of_lt
  -- every lane is at most `2^w - 2`
  have h2 : pk w (fun l => ∑ e ∈ range m, f (e * n + l)) n + pk w (fun _ => 1) n ≤ 2 ^ (w * n) - 1 := by
    rw [pk_add]
    have := pk_lt (w := w) (n := n) (f := fun l => ∑ e ∈ range m, f (e * n + l) + 1) h
    omega
  have h3 : 0 < pk w (fun _ => 1) n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = 1 + k := ⟨n - 1, by omega⟩
    rw [pk_split]; simp [pk]
  omega

end Tuning
