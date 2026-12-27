import Sem2

namespace Tuning
open Finset

/-- coefficient number `e` -/
def co (c : Cst) (u : ℕ → ℕ → ℕ → ℤ) (e l : ℕ) : ℤ := u (e / c.J) (e % c.J) l

lemma co_bdd {c : Cst} {u : ℕ → ℕ → ℕ → ℤ} (hu : Bdd c u) {e l : ℕ} (he : e < c.I * c.J) (hl : l < c.n) : |co c u e l| ≤ 2 ^ c.r := by
  have hJ : 0 < c.J := Nat.succ_pos _
  have h1 : e / c.J < c.I := by rw [Nat.div_lt_iff_lt_mul hJ]; exact he
  exact hu _ (by simp only [Cst.I] at h1; omega) _ (Nat.mod_lt _ hJ) l hl

/-- lanes `H + d` -/
def bl (c : Cst) (d : ℕ → ℤ) (x : ℕ) : ℕ := ((c.H : ℤ) + d x).toNat

lemma bl_cast {c : Cst} {d : ℕ → ℤ} {x : ℕ} (h : |d x| ≤ 2 ^ (c.r + 1)) : (bl c d x : ℤ) = 8 * ((2 ^ c.r : ℕ) : ℤ) + d x ∧ bl c d x ≤ 10 * 2 ^ c.r := by
  have h1 := abs_le.1 h
  have e1 : (2 : ℤ) ^ (c.r + 1) = 2 * 2 ^ c.r := by ring
  have e2 : ((c.H : ℕ) : ℤ) = 8 * 2 ^ c.r := by simp only [Cst.H]; push_cast; ring
  have h2 : (0 : ℤ) < 2 ^ c.r := by positivity
  have h3 : (bl c d x : ℤ) = 8 * 2 ^ c.r + d x := by
    unfold bl; rw [e2, Int.toNat_of_nonneg (by linarith)]
  refine ⟨by push_cast; exact h3, ?_⟩
  have : ((bl c d x : ℕ) : ℤ) ≤ ((10 * 2 ^ c.r : ℕ) : ℤ) := by push_cast; rw [h3]; linarith
  exact_mod_cast this

lemma absP_eq {c : Cst} {qe : ℕ → ℕ} (hc : Good c qe) {d : ℕ → ℤ} (hd : ∀ x < c.L, |d x| ≤ 2 ^ (c.r + 1)) :
    absP c (c.H * c.ones) (2 * c.H) (pk c.w (bl c d) c.L) = pk c.w (fun x => (d x).natAbs) c.L := by
  have hw := hc.hw
  have hw0 : 0 < c.w := by omega
  have e8 : 2 ^ (c.r + 8) ≤ 2 ^ c.w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e9 : 2 ^ (c.r + 8) = 256 * 2 ^ c.r := by ring
  have eH : c.H = 8 * 2 ^ c.r := by simp only [Cst.H]; ring
  have h2 : 0 < 2 ^ c.r := by positivity
  have hb := fun x hx => bl_cast (c := c) (hd x hx)
  have hlt : ∀ x < c.L, bl c d x < 2 ^ c.w := fun x hx => by have := (hb x hx).2; omega
  have e1 : Nat.land (pk c.w (bl c d) c.L / 2 ^ (c.r + 3)) c.ones = pk c.w (fun x => if 0 ≤ d x then 1 else 0) c.L := by
    rw [hc.ones]
    refine Eq.trans (pk_shr' (by omega) hlt fun _ _ => Nat.one_lt_pow (by omega) (by norm_num)) ?_
    apply pk_congr; intro x hx
    have h3 := hb x hx
    rw [Nat.and_one_is_mod]
    have eH' : 2 ^ (c.r + 3) = 8 * 2 ^ c.r := by ring
    split_ifs with h
    · have : bl c d x / 2 ^ (c.r + 3) = 1 := by
        rw [eH', Nat.div_eq_iff (by omega)]; omega
      rw [this]
    · have : bl c d x / 2 ^ (c.r + 3) = 0 := by
        rw [eH', Nat.div_eq_of_lt]; omega
      rw [this]
  unfold absP
  simp only [e1]
  rw [hc.ones]
  have e2 : pk c.w (fun x => if 0 ≤ d x then 1 else 0) c.L * (2 * c.H - 1) = pk c.w (fun x => if 0 ≤ d x then 2 * c.H - 1 else 0) c.L := by
    rw [mul_comm, pk_mul]; apply pk_congr; intro x _; dsimp only; split_ifs <;> simp
  have e3 : Nat.land (pk c.w (bl c d) c.L) (pk c.w (fun x => if 0 ≤ d x then 2 * c.H - 1 else 0) c.L)
      = pk c.w (fun x => if 0 ≤ d x then bl c d x else 0) c.L := by
    refine Eq.trans (pk_land hw0 hlt fun x _ => ?_) ?_
    · dsimp only; split_ifs <;> omega
    · apply pk_congr; intro x hx
      dsimp only
      have h3 := hb x hx
      split_ifs with h
      · have e : 2 * c.H - 1 = 2 ^ (c.r + 4) - 1 := by simp only [Cst.H]; congr 1; ring
        rw [e, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
        have : 2 ^ (c.r + 4) = 16 * 2 ^ c.r := by ring
        omega
      · simp
  rw [e2, e3]
  simp only [pk_mul, pk_add]
  have key : ∀ x < c.L, 2 * (if 0 ≤ d x then bl c d x else 0) + c.H * 1 = (d x).natAbs + (bl c d x + 2 * c.H * (if 0 ≤ d x then 1 else 0)) := by
    intro x hx
    have h3 := hb x hx
    split_ifs with h <;> omega
  rw [pk_sub fun x hx => by rw [key x hx]; exact Nat.le_add_left _ _]
  apply pk_congr; intro x hx
  dsimp only; rw [key x hx, Nat.add_sub_cancel]

/-- **block test** -/
lemma conP_sound {c : Cst} {qe : ℕ → ℕ} (hc : Good c qe) {u : ℕ → ℕ → ℕ → ℤ} (hu : Bdd c u) {k : ℕ} (hk : k < c.n) {cv : ℕ → ℕ}
    (hcv : ∀ l < c.n, 2 ^ (c.w - 1) ≤ cv l ∧ cv l < 2 ^ c.w) {R2 : ℕ} (hR : R2 * 8 ≤ 2 ^ c.w)
    (h : conP c (c.H * c.ones) (2 ^ (c.w * c.n)) (2 ^ (c.w - 1) * c.R0) (R2 * c.R0) k (pk c.w cv c.n) (pk c.w (lane c u) c.L) = true) :
    ∀ l < c.n, (c.H : ℤ) + (co c u 0 l - co c u 0 k) + ∑ e ∈ range (c.I * c.J - 1), |co c u (e + 1) l - co c u (e + 1) k| + R2 + 2 ^ (c.w - 1) ≤ cv l := by
  have hw := hc.hw
  have hn := hc.hn
  have hw0 : 0 < c.w := by omega
  have hJ : 0 < c.J := Nat.succ_pos _
  set m := c.I * c.J with hm
  have hm1 : 1 ≤ m := Nat.mul_pos (Nat.succ_pos _) hJ
  have hlen : c.L = m * c.n := by simp only [Cst.L, hm, Cst.I]; ring
  have hlen2 : c.L = c.n + (m - 1) * c.n := by
    rw [hlen]; obtain ⟨t, ht⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    rw [ht, Nat.add_sub_cancel]; ring
  have e8 : 2 ^ (c.r + 8) ≤ 2 ^ c.w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e9 : 2 ^ (c.r + 8) = 256 * 2 ^ c.r := by ring
  have h2p : 0 < 2 ^ c.r := by positivity
  have eH : c.H = 8 * 2 ^ c.r := by simp only [Cst.H]; ring
  have ew : 2 ^ c.w = 2 * 2 ^ (c.w - 1) := by rw [← pow_succ']; congr 1; omega
  -- the lanes of `Y`
  have hxe : ∀ x < c.L, x / c.n < m := fun x hx => by rw [Nat.div_lt_iff_lt_mul hn, ← hlen]; exact hx
  have hlaneco : ∀ x, lane c u x = ((c.H : ℤ) + co c u (x / c.n) (x % c.n)).toNat := fun x => rfl
  have hY : ∀ e < m, ∀ l < c.n, ((((c.H : ℤ) + co c u e l).toNat : ℕ) : ℤ) = 8 * 2 ^ c.r + co c u e l ∧ ((c.H : ℤ) + co c u e l).toNat ≤ 9 * 2 ^ c.r := by
    intro e he l hl
    have h1 := abs_le.1 (co_bdd hu he hl)
    have e2 : ((c.H : ℕ) : ℤ) = 8 * 2 ^ c.r := by rw [eH]; push_cast; ring
    have h2 : (0 : ℤ) < 2 ^ c.r := by positivity
    have h3 : ((((c.H : ℤ) + co c u e l).toNat : ℕ) : ℤ) = 8 * 2 ^ c.r + co c u e l := by rw [e2, Int.toNat_of_nonneg (by linarith)]
    refine ⟨h3, ?_⟩
    generalize ((c.H : ℤ) + co c u e l).toNat = A at h3
    have : ((A : ℕ) : ℤ) ≤ ((9 * 2 ^ c.r : ℕ) : ℤ) := by push_cast; rw [h3]; linarith
    exact_mod_cast this
  have hlt : ∀ x < c.L, lane c u x < 2 ^ c.w := by
    intro x hx
    have := (hY _ (hxe x hx) _ (Nat.mod_lt x hn)).2
    rw [hlaneco]; omega
  have hR0n : c.R0 = pk c.w (fun _ => 1) c.n := by
    rw [hc.R0, hlen2, pk_drop]
    · apply pk_congr; intro i hi; simp [hi]
    · intro i h1 _; simp [Nat.not_lt.2 h1]
  -- the difference `y_l - y_k`
  set d : ℕ → ℤ := fun x => co c u (x / c.n) (x % c.n) - co c u (x / c.n) k with hd
  have hdb : ∀ x < c.L, |d x| ≤ 2 ^ (c.r + 1) := by
    intro x hx
    have h1 := co_bdd hu (hxe x hx) (Nat.mod_lt x hn)
    have h2 := co_bdd hu (hxe x hx) hk
    calc |d x| ≤ _ := abs_sub _ _
      _ ≤ 2 ^ c.r + 2 ^ c.r := add_le_add h1 h2
      _ = _ := by ring
  have hD : pk c.w (lane c u) c.L + c.H * c.ones - Nat.land (pk c.w (lane c u) c.L / 2 ^ (c.w * k)) c.E0 * c.R0 = pk c.w (bl c d) c.L := by
    have hkL : k ≤ c.L := by rw [hlen2]; omega
    have s1 : pk c.w (lane c u) c.L / 2 ^ (c.w * k) = pk c.w (fun x => if x < c.L - k then lane c u (k + x) else 0) c.L := by
      conv_lhs => rw [show c.L = k + (c.L - k) by omega]
      rw [pk_div _ fun i hi => hlt i (by omega)]
      conv_rhs => rw [show c.L = (c.L - k) + k by omega]
      rw [pk_drop k fun i h1 _ => by simp only [Nat.add_sub_cancel]; rw [if_neg (by omega)]]
      apply pk_congr; intro i hi; simp only [Nat.add_sub_cancel]; rw [if_pos hi]
    have s2 : Nat.land (pk c.w (lane c u) c.L / 2 ^ (c.w * k)) c.E0 = pk c.w (fun x => if x % c.n = 0 then lane c u (x + k) else 0) c.L := by
      rw [s1, hc.E0]
      have hp : 0 < 2 ^ c.w := by positivity
      refine Eq.trans (pk_land hw0 (fun x hx => ?_) fun x _ => ?_) ?_
      · dsimp only; split_ifs with h1
        · exact hlt _ (by omega)
        · exact hp
      · dsimp only; split_ifs <;> omega
      · apply pk_congr; intro x hx
        dsimp only
        by_cases h1 : x % c.n = 0
        · have h3 : x < c.L - k := by
            have h4 := hxe x hx
            have h5 := Nat.div_add_mod x c.n
            have h6 : (x / c.n + 1) * c.n ≤ m * c.n := Nat.mul_le_mul_right _ h4
            rw [← hlen, Nat.succ_mul, mul_comm] at h6
            omega
          rw [if_pos h1, if_pos h1, if_pos h3, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hlt _ (by omega)), add_comm]
        · rw [if_neg h1, if_neg h1]; simp
    rw [s2, hR0n]
    conv_lhs => rw [hlen]
    rw [pk_bcast hn (fun x hx => by rw [if_neg hx]) m, hc.ones, hlen]
    simp only [pk_mul, pk_add]
    have key : ∀ x < m * c.n, lane c u x + c.H * 1 = bl c d x + (if x / c.n * c.n % c.n = 0 then lane c u (x / c.n * c.n + k) else 0) := by
      intro x hx
      rw [← hlen] at hx
      rw [if_pos (Nat.mul_mod_left _ _), hlaneco, hlaneco]
      have i1 : (x / c.n * c.n + k) / c.n = x / c.n := by rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hk, add_zero]
      have i2 : (x / c.n * c.n + k) % c.n = k := by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hk]
      rw [i1, i2]
      have a1 := (hY _ (hxe x hx) _ (Nat.mod_lt x hn)).1
      have a2 := (hY _ (hxe x hx) _ hk).1
      have a3 := (bl_cast (c := c) (hdb x hx)).1
      have a4 : d x = co c u (x / c.n) (x % c.n) - co c u (x / c.n) k := rfl
      have a5 : ((c.H : ℕ) : ℤ) = 8 * 2 ^ c.r := by rw [eH]; push_cast; ring
      apply Nat.cast_injective (R := ℤ)
      push_cast [Nat.cast_add] at a1 a2 a3 a5 ⊢
      linarith
    rw [pk_sub fun x hx => by rw [key x hx]; exact Nat.le_add_left _ _]
    apply pk_congr; intro x hx
    dsimp only; rw [key x hx, Nat.add_sub_cancel]
  unfold conP at h
  simp only [hD, absP_eq hc hdb] at h
  have h := Nat.eq_of_beq_eq_true h
  -- first block and the rest
  have hblt : ∀ x < c.L, bl c d x < 2 ^ c.w := fun x hx => by have := (bl_cast (c := c) (hdb x hx)).2; omega
  have hna : ∀ x < c.L, (d x).natAbs ≤ 2 * 2 ^ c.r := by
    intro x hx
    have h1 := hdb x hx
    zify; rw [show (2 : ℤ) * 2 ^ c.r = 2 ^ (c.r + 1) by ring]; exact h1
  have t1 : pk c.w (bl c d) c.L % 2 ^ (c.w * c.n) = pk c.w (bl c d) c.n := by
    rw [hlen2]; exact pk_mod _ fun i hi => hblt i (by rw [hlen2]; omega)
  have t2 : pk c.w (fun x => (d x).natAbs) c.L / 2 ^ (c.w * c.n) = pk c.w (fun x => (d (c.n + x)).natAbs) ((m - 1) * c.n) := by
    rw [hlen2]; exact pk_div _ fun i hi => by have := hna i (by rw [hlen2]; omega); omega
  have hsum : ∀ l < c.n, ∑ e ∈ range (m - 1), (d (c.n + (e * c.n + l))).natAbs ≤ m * (2 * 2 ^ c.r) := by
    intro l hl
    calc _ ≤ ∑ e ∈ range (m - 1), 2 * 2 ^ c.r := by
          apply sum_le_sum; intro e he
          apply hna
          rw [mem_range] at he
          have h6 : (e + 1) * c.n ≤ (m - 1) * c.n := Nat.mul_le_mul_right _ he
          rw [Nat.succ_mul] at h6
          rw [hlen2]; omega
      _ = (m - 1) * (2 * 2 ^ c.r) := by rw [sum_const, card_range, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hbig : m * (2 * 2 ^ c.r) * 128 ≤ 2 ^ c.w := by
    calc m * (2 * 2 ^ c.r) * 128 ≤ 2 ^ c.s * (2 * 2 ^ c.r) * 128 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc.hM)
      _ = 2 ^ (c.s + c.r + 8) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hw
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = m * (2 * 2 ^ c.r) := ⟨_, rfl⟩
  rw [← hZ] at hbig
  simp only [← hZ] at hsum
  have t3 := pk_hsum (w := c.w) (m := m - 1) (f := fun x => (d (c.n + x)).natAbs) hn hw0 fun l hl => by
    have := hsum l hl; dsimp only; omega
  rw [t1, t2, t3, hR0n, pk_mul, pk_mul, pk_add, pk_add] at h
  -- compare lanes
  have hT : ∀ l < c.n, bl c d l + ∑ e ∈ range (m - 1), (d (c.n + (e * c.n + l))).natAbs + R2 * 1 ≤ 2 ^ (c.w - 1) := by
    intro l hl
    have h1 := (bl_cast (c := c) (hdb l (by rw [hlen2]; omega))).2
    have h2 := hsum l hl
    omega
  rw [pk_sub fun l hl => (hT l hl).trans (hcv l hl).1] at h
  have hp1 : ∀ l < c.n, (fun _ => 2 ^ (c.w - 1) * 1) l < 2 ^ c.w := fun _ _ => by dsimp only; rw [ew, mul_one]; have : 0 < 2 ^ (c.w - 1) := by positivity
                                                                                  omega
  have hp2 : ∀ l < c.n, cv l - (bl c d l + ∑ e ∈ range (m - 1), (d (c.n + (e * c.n + l))).natAbs + R2 * 1) < 2 ^ c.w := fun l hl => by
    have := (hcv l hl).2; omega
  have h3 := pk_inj (fun l hl => land_lt (hp2 l hl)) hp1 ((pk_land hw0 hp2 hp1).symm.trans h)
  intro l hl
  have h4 := h3 l hl
  have h5 : 2 ^ (c.w - 1) ≤ cv l - (bl c d l + ∑ e ∈ range (m - 1), (d (c.n + (e * c.n + l))).natAbs + R2 * 1) := by
    calc 2 ^ (c.w - 1) = _ := by rw [← mul_one (2 ^ (c.w - 1))]; exact h4.symm
      _ ≤ _ := Nat.and_le_left
  have h6 := hT l hl
  have h7 := (hcv l hl).1
  have h8 : 2 ^ (c.w - 1) + (bl c d l + ∑ e ∈ range (m - 1), (d (c.n + (e * c.n + l))).natAbs + R2 * 1) ≤ cv l := by omega
  have h9 := (bl_cast (c := c) (hdb l (by rw [hlen2]; omega))).1
  have h10 : d l = co c u 0 l - co c u 0 k := by simp only [hd]; rw [Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl]
  have h11 : ((∑ e ∈ range (m - 1), (d (c.n + (e * c.n + l))).natAbs : ℕ) : ℤ) = ∑ e ∈ range (m - 1), |co c u (e + 1) l - co c u (e + 1) k| := by
    rw [Nat.cast_sum]
    apply sum_congr rfl; intro e _
    rw [Int.natCast_natAbs]
    simp only [hd]
    have i0 : c.n + (e * c.n + l) = (e + 1) * c.n + l := by ring
    have i1 : ((e + 1) * c.n + l) / c.n = e + 1 := by rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hl, add_zero]
    have i2 : ((e + 1) * c.n + l) % c.n = l := by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hl]
    rw [i0, i1, i2]
  have h12 : ((2 ^ (c.w - 1) + (bl c d l + ∑ e ∈ range (m - 1), (d (c.n + (e * c.n + l))).natAbs + R2 * 1) : ℕ) : ℤ) ≤ cv l := by exact_mod_cast h8
  have a5 : ((c.H : ℕ) : ℤ) = 8 * 2 ^ c.r := by rw [eH]; push_cast; ring
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, h11, h9, h10] at h12
  push_cast at h12
  rw [a5]
  linarith

end Tuning
