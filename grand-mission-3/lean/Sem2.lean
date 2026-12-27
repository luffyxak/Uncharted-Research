import Sem

/-! What the packed tests mean. -/

namespace Tuning
open Finset

variable {w : ℕ}

lemma pk_zero (n : ℕ) : pk w (fun _ => 0) n = 0 := by
  have := pk_mul (w := w) 0 (fun _ => 0) n; simpa using this.symm

/-- lanes beyond `n` that are zero can be dropped -/
lemma pk_drop {f : ℕ → ℕ} {n : ℕ} (m : ℕ) (h : ∀ i, n ≤ i → i < n + m → f i = 0) : pk w f (n + m) = pk w f n := by
  rw [pk_split, pk_congr (g := fun _ => 0) fun i hi => h (n + i) (by omega) (by omega), pk_zero, mul_zero, add_zero]

/-- broadcast: copy lane `0` of every block of `n` lanes to the whole block -/
lemma pk_bcast {f : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (hf : ∀ x, x % n ≠ 0 → f x = 0) (m : ℕ) :
    pk w f (m * n) * pk w (fun _ => 1) n = pk w (fun x => f (x / n * n)) (m * n) := by
  induction m with
  | zero => simp [pk]
  | succ m ih =>
    rw [Nat.succ_mul, pk_split, pk_split, add_mul, ih]
    congr 1
    rw [mul_assoc]
    congr 1
    have h1 : pk w (fun i => f (m * n + i)) n = f (m * n) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = 1 + k := ⟨n - 1, by omega⟩
      rw [pk_drop k]
      · simp [pk]
      · intro i h1 h2
        apply hf
        rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1, pk_mul]
    apply pk_congr
    intro i hi
    dsimp only
    rw [mul_one]
    congr 1
    have : (m * n + i) / n = m := by rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hi, add_zero]
    rw [this]

/-- masking away the low `m` bits -/
lemma land_high {x m : ℕ} (hx : x < 2 ^ w) (hm : m ≤ w) : x &&& (2 ^ w - 2 ^ m) = 2 ^ m * (x / 2 ^ m) := by
  have e : 2 ^ w - 2 ^ m = 2 ^ m * (2 ^ (w - m) - 1) := by
    rw [Nat.mul_sub, ← pow_add, mul_one]; congr 2; omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [e, Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h1 : m ≤ i
  · by_cases h2 : i < w
    · simp [h1, show i - m < w - m by omega, Nat.sub_add_cancel h1]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h1, this, Nat.sub_add_cancel h1]
  · simp [h1]

lemma pk_shr' {s : ℕ} (hs : s < w) {f g : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ (w - s)) :
    (pk w f n / 2 ^ s) &&& pk w g n = pk w (fun i => f i / 2 ^ s &&& g i) n := by
  have hw : 0 < w := by omega
  have h1 : 2 ^ (w - s) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 0 < 2 ^ (w - s) := by positivity
  have hg' : ∀ i < n, g i < 2 ^ w := fun i hi => (hg i hi).trans_le h1
  have e : pk w g n = pk w (fun _ => 2 ^ (w - s) - 1) n &&& pk w g n := by
    rw [pk_land hw (fun i _ => by omega) hg']
    apply pk_congr; intro i hi
    dsimp only
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hg i hi)]
  rw [e, ← Nat.and_assoc, pk_shr hs hf, pk_land hw (fun i hi => (Nat.div_le_self _ _).trans_lt (hf i hi)) hg']

/-- **range test** -/
lemma rngP_sound {c : Cst} {qe : ℕ → ℕ} (hc : Good c qe) {u : ℕ → ℕ → ℕ → ℤ}
    (hu : ∀ i ≤ c.D1, ∀ j < c.J, ∀ l < c.n, |u i j l| ≤ 2 ^ (c.r + 2))
    (h : rngP c (c.H * c.ones) (pk c.w (lane c u) c.L) = true) :
    ∀ i ≤ c.D1, ∀ j < c.J, ∀ l < c.n, |u i j l| ≤ 2 ^ qe (i * c.J + j) := by
  have hw := hc.hw
  have hn := hc.hn
  have hlen : c.L = c.I * c.J * c.n := by simp only [Cst.L, Cst.I]; ring
  have lc' : ∀ i ≤ c.D1, ∀ j < c.J, ∀ l < c.n, (lane c u ((i * c.J + j) * c.n + l) : ℤ) = 2 ^ (c.r + 3) + u i j l := by
    intro i hi j hj l hl
    unfold lane
    rw [idx_div hl, idx_mod hl, idx_i hj, idx_j hj]
    have h1 := abs_le.1 (hu i hi j hj l hl)
    have h3 : (2 : ℤ) ^ (c.r + 3) = 2 * 2 ^ (c.r + 2) := by ring
    have h4 : (0 : ℤ) < 2 ^ (c.r + 2) := by positivity
    rw [Int.toNat_of_nonneg]
    · simp [Cst.H]
    · simp only [Cst.H]; push_cast; rw [h3]; linarith
  have h2p : ∀ x < c.L, qe (x / c.n) ≤ c.r := by
    intro x hx
    apply hc.hq
    rw [Nat.div_lt_iff_lt_mul hn, ← hlen]; exact hx
  have hlt : ∀ x < c.L, lane c u x + 2 ^ qe (x / c.n) < 2 ^ c.w := by
    intro x hx
    have h5 : 2 ^ qe (x / c.n) ≤ 2 ^ c.r := Nat.pow_le_pow_right (by norm_num) (h2p x hx)
    obtain ⟨i, j, l, hi, hj, hl, rfl⟩ := lane_repr hn hx
    have h1 := lc' i hi j hj l hl
    have h3 := abs_le.1 (hu i hi j hj l hl)
    have h4 : 2 ^ (c.r + 8) ≤ 2 ^ c.w := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e1 : 2 ^ (c.r + 8) = 256 * 2 ^ c.r := by ring
    have e2 : (2 : ℤ) ^ (c.r + 3) = 8 * 2 ^ c.r := by ring
    have e3 : (2 : ℤ) ^ (c.r + 2) = 4 * 2 ^ c.r := by ring
    have h6 : 0 < 2 ^ c.r := by positivity
    have h7 : ((lane c u ((i * c.J + j) * c.n + l) : ℕ) : ℤ) ≤ ((12 * 2 ^ c.r : ℕ) : ℤ) := by push_cast; rw [h1, e2]; linarith
    have h8 : lane c u ((i * c.J + j) * c.n + l) ≤ 12 * 2 ^ c.r := by exact_mod_cast h7
    omega
  unfold rngP at h
  have h := Nat.eq_of_beq_eq_true h
  have hw0 : 0 < c.w := by omega
  have hK2 : ∀ x < c.L, 2 ^ c.w - 2 ^ (qe (x / c.n) + 1) < 2 ^ c.w := fun x _ => by
    have : 0 < 2 ^ (qe (x / c.n) + 1) := by positivity
    have : 0 < 2 ^ c.w := by positivity
    omega
  rw [hc.K1, hc.K2, hc.ones, pk_add, pk_mul] at h
  have h9 := pk_inj (fun x hx => land_lt (hlt x hx)) (fun x _ => by
      show c.H * 1 < 2 ^ c.w
      rw [mul_one]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)) ((pk_land hw0 hlt hK2).symm.trans h)
  intro i hi j hj l hl
  have h10 := h9 _ (idx_lt hi hj hl)
  rw [mul_one, land_high (hlt _ (idx_lt hi hj hl)) (by have := h2p _ (idx_lt hi hj hl); omega), idx_div hl] at h10
  have h1 := lc' i hi j hj l hl
  generalize lane c u ((i * c.J + j) * c.n + l) = A at h1 h10
  generalize qe (i * c.J + j) = m at h10 ⊢
  have h11 := Nat.div_add_mod (A + 2 ^ m) (2 ^ (m + 1))
  have h12 := Nat.mod_lt (A + 2 ^ m) (show 0 < 2 ^ (m + 1) by positivity)
  rw [h10] at h11
  have e4 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  rw [abs_le]
  zify at h11 h12
  have e6 : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by ring
  have h13 : (0 : ℤ) ≤ ((A : ℤ) + 2 ^ m) % 2 ^ (m + 1) := Int.emod_nonneg _ (by positivity)
  constructor <;> linarith

end Tuning
