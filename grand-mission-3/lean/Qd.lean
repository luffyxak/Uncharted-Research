import CellSound
import Imp
import Quad

/-! Cells for two one-variable quadratics: curvatures `1/1000` and `7/4000`. -/

namespace Tuning
open Finset

structure QCell where
  (b0 hb g0 hg kp : ℕ)

/-- parameters for curvature `l/4 · 1/1000`; units `2^-sb`, normalisation `kp/2^12` per step -/
def QCell.toCell (a : QCell) (sb l N : ℕ) : Cell where
  p := a.kp * 2 ^ 14 * (2 ^ sb + a.b0)
  p1 := a.kp * 2 ^ 14 * a.hb
  q := 4 * a.kp ^ 2 * a.b0
  q1 := 4 * a.kp ^ 2 * a.hb
  g := a.kp * 2 ^ 12 * l * a.g0
  h := a.kp * 2 ^ 12 * l * a.hg
  HF := 0
  U := N

/-- lower bound for `|value|` from one packed table (one row) -/
def lowP (c : Cst) (K3 H2 pw R Y : ℕ) : ℕ :=
  let A := absP c K3 H2 Y
  2 * (A % pw) - (A % (pw - 1) + R)

/-- lower bounds for the values of one curvature at the successive times; stops when a range check fails -/
def lowsP (c : Cst) (a : Cell) (K3 mI sI sJ sh pw R C0 C1 : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | t + 1, Y, Yp =>
    match rngP c K3 Y with
    | true => lowP c K3 (2 * c.H) pw R Y :: lowsP c a K3 mI sI sJ sh pw R C0 C1 t (stepP c a mI sI sJ sh C0 C1 Y Yp 0) Y
    | false => []

/-- the weighted sum of squares stays above a threshold that shrinks with the normalisation -/
def combP (kk : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | t + 1, thr, l1, l2, l3 =>
    Nat.ble thr (560 * l1.headD 0 ^ 2 + 326 * l2.headD 0 ^ 2 + 3 * l3.headD 0 ^ 2) && combP kk t (thr * kk / 2 ^ 24 + 1) l1.tail l2.tail l3.tail

def tab0 (c : Cst) (a : Cell) (u up : Tab) (t : ℕ) : Tab × Tab := tab c a u up (fun _ _ => 0) t

lemma forc_zero {c : Cst} {a : Cell} (ha : a.HF = 0) : pk c.w (forc c a fun _ => 0) c.L = 0 := by
  rw [← pk_zero (w := c.w) c.L]
  apply pk_congr; intro i _; unfold forc; simp [ha]

/-- absolute value of the constant coefficient minus everything else -/
def low (c : Cst) (u : Tab) (R : ℕ) : ℤ := 2 * |co c u 0 0| - (∑ e ∈ range (c.I * c.J), |co c u e 0| + R)

lemma lowP_sound {c : Cst} {qe : ℕ → ℕ} (hc : Good c qe) (h1 : c.n = 1) {u : Tab} (hu : Bdd c u) (R : ℕ) :
    ((lowP c (c.H * c.ones) (2 * c.H) (2 ^ (c.w * c.n)) R (pk c.w (lane c u) c.L) : ℕ) : ℤ) = max (low c u R) 0 := by
  have hw := hc.hw
  have hw0 : 0 < c.w := by omega
  have hJ : 0 < c.J := Nat.succ_pos _
  have hlen : c.L = c.I * c.J * c.n := by simp only [Cst.L, Cst.I]; ring
  have hm1 : 1 ≤ c.I * c.J := Nat.mul_pos (Nat.succ_pos _) hJ
  have hx : ∀ x < c.L, |co c u x 0| ≤ 2 ^ c.r := fun x hx => co_bdd hu (by rw [hlen, h1, mul_one] at hx; exact hx) (by omega)
  have e0 : pk c.w (lane c u) c.L = pk c.w (bl c fun x => co c u x 0) c.L := by
    apply pk_congr; intro x _
    unfold lane bl co; rw [h1, Nat.div_one, Nat.mod_one]
  have e1 := absP_eq hc (d := fun x => co c u x 0) fun x hx' => (hx x hx').trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hna : ∀ x < c.L, (co c u x 0).natAbs ≤ 2 ^ c.r := by
    intro x hx'; zify; exact hx x hx'
  have h2p : 0 < 2 ^ c.r := by positivity
  have hbig : c.I * c.J * 2 ^ c.r * 256 ≤ 2 ^ c.w := by
    calc c.I * c.J * 2 ^ c.r * 256 ≤ 2 ^ c.s * 2 ^ c.r * 256 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc.hM)
      _ = 2 ^ (c.s + c.r + 8) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hw
  have hlt : ∀ x < c.L, (co c u x 0).natAbs < 2 ^ c.w := fun x hx' => by
    have h3 := hna x hx'
    have : 2 ^ c.r ≤ c.I * c.J * 2 ^ c.r := Nat.le_mul_of_pos_left _ hm1
    omega
  have e2 : pk c.w (fun x => (co c u x 0).natAbs) c.L % 2 ^ (c.w * c.n) = (co c u 0 0).natAbs := by
    have : c.L = c.n + (c.L - c.n) := by rw [hlen]; have := Nat.le_mul_of_pos_left c.n hm1; omega
    rw [this, pk_mod _ fun i hi => hlt i (by omega), h1]; simp [pk]
  have hsum : ∑ e ∈ range (c.I * c.J), (co c u e 0).natAbs ≤ c.I * c.J * 2 ^ c.r := by
    calc _ ≤ ∑ e ∈ range (c.I * c.J), 2 ^ c.r := sum_le_sum fun e he => hna e (by rw [hlen, h1, mul_one]; exact mem_range.1 he)
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  have e3 : pk c.w (fun x => (co c u x 0).natAbs) c.L % (2 ^ (c.w * c.n) - 1) = ∑ e ∈ range (c.I * c.J), (co c u e 0).natAbs := by
    have h4 := pk_hsum (w := c.w) (f := fun x => (co c u x 0).natAbs) (n := c.n) (m := c.I * c.J) hc.hn hw0 (by
      intro l hl
      have hl0 : l = 0 := by omega
      subst hl0
      have h9 : 0 < c.I * c.J * 2 ^ c.r := Nat.mul_pos hm1 h2p
      simp only [h1, mul_one, add_zero]; omega)
    rw [hlen, h4, h1]; simp [pk]
  unfold lowP
  rw [e0]
  simp only [e1, e2, e3]
  unfold low
  have e4 : ((∑ e ∈ range (c.I * c.J), (co c u e 0).natAbs : ℕ) : ℤ) = ∑ e ∈ range (c.I * c.J), |co c u e 0| := by
    rw [Nat.cast_sum]; exact sum_congr rfl fun e _ => Int.natCast_natAbs _
  rw [← e4, ← Int.natCast_natAbs]
  omega

/-- the same quantity bounds the value of the polynomial -/
lemma low_le_ev {c : Cst} (u : Tab) {R : ℕ} {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) {v : ℝ} (hv : |v - ev c u x y 0| ≤ R) : ((low c u R : ℤ) : ℝ) ≤ |v| := by
  have hJ : 0 < c.D2 + 1 := Nat.succ_pos _
  have e1 : ev c u x y 0 = ∑ e ∈ range ((c.D1 + 1) * (c.D2 + 1)), (co c u e 0 : ℝ) * (x ^ (e / (c.D2 + 1)) * y ^ (e % (c.D2 + 1))) := by
    rw [← sum_flat]
    unfold ev
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    simp only [co, Cst.J]; rw [idx_i hj', idx_j hj']
  obtain ⟨m, hm⟩ : ∃ m, (c.D1 + 1) * (c.D2 + 1) = m + 1 := ⟨(c.D1 + 1) * (c.D2 + 1) - 1, by have := Nat.mul_pos (Nat.succ_pos c.D1) hJ; simp only [Nat.succ_eq_add_one] at this; omega⟩
  unfold low
  have hIJ : c.I * c.J = m + 1 := hm
  rw [hIJ, sum_range_succ']
  rw [hm, sum_range_succ'] at e1
  simp only [Nat.zero_div, pow_zero, Nat.zero_mod, mul_one] at e1
  have h2 : |∑ e ∈ range m, (co c u (e + 1) 0 : ℝ) * (x ^ ((e + 1) / (c.D2 + 1)) * y ^ ((e + 1) % (c.D2 + 1)))| ≤ ∑ e ∈ range m, |(co c u (e + 1) 0 : ℝ)| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
    rw [abs_mul]
    calc _ ≤ |(co c u (e + 1) 0 : ℝ)| * 1 := mul_le_mul_of_nonneg_left (mono_le_one hx hy _ _) (abs_nonneg _)
      _ = _ := mul_one _
  have h3 : |(co c u 0 0 : ℝ)| ≤ |v| + |v - ev c u x y 0| + |∑ e ∈ range m, (co c u (e + 1) 0 : ℝ) * (x ^ ((e + 1) / (c.D2 + 1)) * y ^ ((e + 1) % (c.D2 + 1)))| := by
    have : (co c u 0 0 : ℝ) = v - (v - ev c u x y 0) - ∑ e ∈ range m, (co c u (e + 1) 0 : ℝ) * (x ^ ((e + 1) / (c.D2 + 1)) * y ^ ((e + 1) % (c.D2 + 1))) := by rw [e1]; ring
    calc _ = |v - (v - ev c u x y 0) - ∑ e ∈ range m, (co c u (e + 1) 0 : ℝ) * (x ^ ((e + 1) / (c.D2 + 1)) * y ^ ((e + 1) % (c.D2 + 1)))| := by rw [← this]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _)
  push_cast
  linarith

theorem lows_sound {c : Cst} {qe : ℕ → ℕ} (hc : Good c qe) (h1 : c.n = 1) {a : Cell} (f : Fits c a) (z : a.HF = 0) {R : ℕ} :
    ∀ (N : ℕ) (u up : Tab), (∀ i ≤ c.D1, ∀ j < c.J, ∀ l < c.n, |u i j l| ≤ 2 ^ (c.r + 2)) → Rng c qe up → ∀ t,
      0 < (lowsP c a (c.H * c.ones) (2 ^ (c.w * (c.n * c.J * c.D1))) (2 ^ (c.w * (c.n * c.J))) (2 ^ (c.w * c.n)) (2 ^ c.s) (2 ^ (c.w * c.n)) R
        (cst0 c a) (cst1 c a) N (pk c.w (lane c u) c.L) (pk c.w (lane c up) c.L)).getD t 0 →
      t < N ∧ (∀ s ≤ t, Rng c qe (tab0 c a u up s).1 ∧ Rng c qe (tab0 c a u up s).2) ∧
      (((lowsP c a (c.H * c.ones) (2 ^ (c.w * (c.n * c.J * c.D1))) (2 ^ (c.w * (c.n * c.J))) (2 ^ (c.w * c.n)) (2 ^ c.s) (2 ^ (c.w * c.n)) R
        (cst0 c a) (cst1 c a) N (pk c.w (lane c u) c.L) (pk c.w (lane c up) c.L)).getD t 0 : ℕ) : ℤ) = max (low c (tab0 c a u up t).1 R) 0 := by
  intro N
  induction N with
  | zero => intro u up _ _ t h; simp [lowsP] at h
  | succ N ih =>
    intro u up hu hup t h
    rw [lowsP] at h ⊢
    cases hr : rngP c (c.H * c.ones) (pk c.w (lane c u) c.L) with
    | false => rw [hr] at h; simp at h
    | true =>
      rw [hr] at h
      have r1 : Rng c qe u := rngP_sound hc hu hr
      have b1 := r1.bdd hc
      have hz : ∀ l < c.n, |(fun _ : ℕ => (0 : ℤ)) l| ≤ a.HF := fun l _ => by simp
      have s1 := stepP_eq hc f b1 (hup.bdd hc) hz
      rw [forc_zero z] at s1
      rw [s1] at h ⊢
      have hn : ∀ i ≤ c.D1, ∀ j < c.J, ∀ l < c.n, |next c a u up (fun _ => 0) i j l| ≤ 2 ^ (c.r + 2) := by
        intro i hi j hj l hl
        have h4 := abs_le.1 (num_bound f b1 (hup.bdd hc) hz hi hj hl)
        have h5 : (0 : ℤ) < 2 ^ c.s := by positivity
        unfold next
        rw [abs_le]
        constructor
        · rw [Int.le_ediv_iff_mul_le h5]; linarith [h4.1]
        · apply Int.ediv_le_of_le_mul h5; linarith [h4.2]
      cases t with
      | zero =>
        refine ⟨by omega, fun s hs => ?_, ?_⟩
        · obtain rfl : s = 0 := by omega
          exact ⟨r1, hup⟩
        · exact lowP_sound hc h1 b1 R
      | succ t =>
        simp only [List.getD_cons_succ] at h ⊢
        have key := ih _ u hn r1 t h
        have sh : ∀ s, tab0 c a (next c a u up fun _ => 0) u s = tab0 c a u up (s + 1) := fun s => tab_shift c a u up (fun _ _ => 0) s
        rw [sh] at key
        refine ⟨by omega, fun s hs => ?_, key.2.2⟩
        cases s with
        | zero => exact ⟨r1, hup⟩
        | succ s => rw [← sh]; exact key.2.1 s (by omega)

lemma getD_tail (l : List ℕ) (t : ℕ) : l.tail.getD t 0 = l.getD (t + 1) 0 := by cases l <;> simp
lemma headD_getD (l : List ℕ) : l.headD 0 = l.getD 0 0 := by cases l <;> simp

lemma comb_sound {kk : ℕ} : ∀ (N thr : ℕ) (l1 l2 l3 : List ℕ), combP kk N thr l1 l2 l3 = true → ∀ t < N,
    (thr : ℝ) * (kk / 2 ^ 24) ^ t ≤ 560 * (l1.getD t 0 : ℝ) ^ 2 + 326 * (l2.getD t 0 : ℝ) ^ 2 + 3 * (l3.getD t 0 : ℝ) ^ 2 := by
  intro N
  induction N with
  | zero => intro _ _ _ _ _ t ht; omega
  | succ N ih =>
    intro thr l1 l2 l3 h t ht
    rw [combP, Bool.and_eq_true, headD_getD, headD_getD, headD_getD] at h
    cases t with
    | zero =>
      have g5 := Nat.le_of_ble_eq_true h.1
      rw [pow_zero, mul_one]; exact_mod_cast g5
    | succ t =>
      have h5 := ih _ _ _ _ h.2 t (by omega)
      simp only [getD_tail] at h5
      refine le_trans ?_ h5
      have h6 : (thr : ℝ) * (kk / 2 ^ 24) ≤ ((thr * kk / 2 ^ 24 + 1 : ℕ) : ℝ) := by
        have h7 := Nat.lt_div_mul_add (a := thr * kk) (show 0 < 2 ^ 24 by norm_num)
        have h8 : ((thr * kk : ℕ) : ℝ) ≤ ((thr * kk / 2 ^ 24 * 2 ^ 24 + 2 ^ 24 : ℕ) : ℝ) := by exact_mod_cast h7.le
        push_cast at h8 ⊢
        rw [mul_div_assoc', div_le_iff₀ (by norm_num)]; linarith
      calc (thr : ℝ) * (kk / 2 ^ 24) ^ (t + 1) = (thr : ℝ) * (kk / 2 ^ 24) * (kk / 2 ^ 24) ^ t := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h6 (by positivity)

instance (c : Cst) (a : Cell) : Decidable (Fits c a) := by unfold Fits; infer_instance

/-- side conditions of a cell for one curvature; `N` counted times -/
def OkL (c : Cst) (qe0 sb e N : ℕ) (a : QCell) (A : Cell) : Prop :=
  c.s = sb + 26 ∧ 0 < a.kp ∧ (a.kp * 2 ^ e ≤ 2 ^ qe0 ∧ 2 ^ (12 + e) ≤ 2 ^ qe0) ∧ a.hb ≤ a.b0 ∧ Fits c A ∧
    A.q + A.q1 ≤ 2 ^ c.s ∧
    A.p + A.p1 + A.h ≤ 2 * 2 ^ c.s + A.g ∧
    A.p1 + A.g + A.h ≤ A.p ∧
    A.p + A.p1 + A.h ≤ 2 ^ c.s + A.q + A.q1 + A.g ∧
    A.p + A.q1 + A.h ≤ 2 ^ c.s + A.q + A.p1 + A.g

instance (c : Cst) (qe0 sb e N : ℕ) (a : QCell) (A : Cell) : Decidable (OkL c qe0 sb e N a A) := by unfold OkL; infer_instance

/-- the certified lower bounds for one curvature -/
def rowsP (c : Cst) (b1 b2 qe0 sb e N : ℕ) (a : QCell) (A : Cell) : List ℕ :=
  match decide (OkL c qe0 sb e N a A) with
  | true => lowsP c A (c.H * c.ones) (2 ^ (c.w * (c.n * c.J * c.D1))) (2 ^ (c.w * (c.n * c.J))) (2 ^ (c.w * c.n)) (2 ^ c.s) (2 ^ (c.w * c.n))
      (ulps c A b1 b2 * N * N) (cst0 c A) (cst1 c A) N (c.H * c.ones + a.kp * 2 ^ e) (c.H * c.ones + 2 ^ (12 + e))
  | false => []

lemma pk_init {c : Cst} {qe : ℕ → ℕ} (hc : Good c qe) (h1 : c.n = 1) (v : ℕ) : pk c.w (lane c (init fun _ => (v : ℤ))) c.L = c.H * c.ones + v := by
  have hJ : 0 < c.J := Nat.succ_pos _
  have hL : 0 < c.L := by simp only [Cst.L, h1]; omega
  have e1 : pk c.w (lane c (init fun _ => (v : ℤ))) c.L = pk c.w (fun x => c.H * 1 + if x = 0 then v else 0) c.L := by
    apply pk_congr; intro x _
    unfold lane init; rw [h1, Nat.div_one]
    have : (x / c.J = 0 ∧ x % c.J = 0) ↔ x = 0 := by
      constructor
      · rintro ⟨h2, h3⟩; have := Nat.div_add_mod x c.J; rw [h2, h3] at this; omega
      · rintro rfl; simp
    by_cases hx : x = 0
    · rw [if_pos (this.2 hx), if_pos hx, mul_one, ← Nat.cast_add, Int.toNat_natCast]
    · rw [if_neg (fun h => hx (this.1 h)), if_neg hx, mul_one, add_zero, add_zero, Int.toNat_natCast]
  rw [e1, ← pk_add, ← pk_mul, ← hc.ones]
  congr 1
  obtain ⟨m, hm⟩ : ∃ m, c.L = m + 1 := ⟨c.L - 1, by omega⟩
  rw [hm]
  clear hm e1 hL
  induction m with
  | zero => simp [pk]
  | succ m ih => rw [pk, ih]; simp

/-- the settings in the cell; `g` stands for `γ/1000` -/
def InQ (sb : ℕ) (a : QCell) (β g : ℝ) : Prop := |2 ^ sb * β - a.b0| ≤ a.hb ∧ |2 ^ sb * g - a.g0| ≤ a.hg

lemma scaled' {v h : ℝ} (hh : 0 ≤ h) (hv : |v| ≤ h) : ∃ x : ℝ, |x| ≤ 1 ∧ h * x = v := by
  rcases hh.eq_or_lt with h0 | h0
  · subst h0; exact ⟨0, by simp, by have := abs_nonpos_iff.1 hv; simp [this]⟩
  · refine ⟨v / h, ?_, by field_simp⟩
    rw [abs_div, abs_of_pos h0, div_le_one h0]; exact hv

set_option maxHeartbeats 1000000 in
/-- one curvature: the tables bound the true scalar recursion -/
lemma quad_one {c : Cst} {qe : ℕ → ℕ} (hc : Good c qe) (h1 : c.n = 1) {sb e : ℕ} {a : QCell} {N M l : ℕ} (ok : OkL c (qe 0) sb e N a (a.toCell sb l N))
    (hM : M ≤ N) {β g : ℝ} (hin : InQ sb a β g)
    (hr : ∀ t < M, Rng c qe (tab0 c (a.toCell sb l N) (init fun _ => (a.kp * 2 ^ e : ℕ)) (init fun _ => (2 ^ (12 + e) : ℕ)) t).1 ∧
      Rng c qe (tab0 c (a.toCell sb l N) (init fun _ => (a.kp * 2 ^ e : ℕ)) (init fun _ => (2 ^ (12 + e) : ℕ)) t).2) {R : ℕ}
    (hR : ulps c (a.toCell sb l N) (B1 c qe) (B2 c qe) * N * N ≤ R) :
    ∀ t < M, ((low c (tab0 c (a.toCell sb l N) (init fun _ => (a.kp * 2 ^ e : ℕ)) (init fun _ => (2 ^ (12 + e) : ℕ)) t).1 R : ℤ) : ℝ)
      ≤ |(a.kp / 2 ^ 12 : ℝ) ^ t * (a.kp * 2 ^ e) * q β (l / 4 * g) (t + 1)| := by
  obtain ⟨hs, kp0, sz, dm, _, k2, k3, k4, k5, k6⟩ := ok
  obtain ⟨x, hx, ex⟩ := scaled' (Nat.cast_nonneg a.hb) hin.1
  obtain ⟨y, hy, ey⟩ := scaled' (Nat.cast_nonneg a.hg) hin.2
  have hs2 : (2 : ℝ) ^ c.s = 2 ^ sb * 2 ^ 26 := by rw [hs, pow_add]
  have h2 : (0 : ℝ) < 2 ^ sb := by positivity
  have hkp : (0 : ℝ) < a.kp := by exact_mod_cast kp0
  set κ : ℝ := a.kp / 2 ^ 12 with hκ
  have hκ0 : 0 < κ := by positivity
  set A := a.toCell sb l N with hA
  have eβ : (a.b0 : ℝ) + a.hb * x = 2 ^ sb * β := by rw [ex]; ring
  have eg : (a.g0 : ℝ) + a.hg * y = 2 ^ sb * g := by rw [ey]; ring
  have hP : ((A.p : ℝ) + A.p1 * x - A.g - A.h * y) / 2 ^ c.s = κ * (1 + β - l / 4 * g) := by
    rw [hs2, div_eq_iff (by positivity)]
    simp only [hA, QCell.toCell]; push_cast
    calc _ = (a.kp : ℝ) * 2 ^ 14 * (2 ^ sb + (a.b0 + a.hb * x)) - a.kp * 2 ^ 12 * l * (a.g0 + a.hg * y) := by ring
      _ = _ := by rw [eβ, eg, hκ]; ring
  have hQ : ((A.q : ℝ) + A.q1 * x) / 2 ^ c.s = κ ^ 2 * β := by
    rw [hs2, div_eq_iff (by positivity)]
    simp only [hA, QCell.toCell]; push_cast
    calc _ = 4 * (a.kp : ℝ) ^ 2 * (a.b0 + a.hb * x) := by ring
      _ = _ := by rw [eβ, hκ]; ring
  have hs0 : (0 : ℝ) < 2 ^ c.s := by positivity
  have hx' := abs_le.1 hx
  have hy' := abs_le.1 hy
  have m1 : |(A.h : ℝ) * y| ≤ A.h := by rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (by positivity) hy
  have m2 : |(A.p1 : ℝ) * x| ≤ A.p1 := by rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (by positivity) hx
  have m3 : |(A.q1 : ℝ) * x| ≤ A.q1 := by rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (by positivity) hx
  rw [abs_le] at m1 m2 m3
  have k2' : (A.q : ℝ) + A.q1 ≤ 2 ^ c.s := by exact_mod_cast k2
  have k3' : (A.p : ℝ) + A.p1 + A.h ≤ 2 * 2 ^ c.s + A.g := by exact_mod_cast k3
  have k4' : (A.p1 : ℝ) + A.g + A.h ≤ A.p := by exact_mod_cast k4
  have k5' : (A.p : ℝ) + A.p1 + A.h ≤ 2 ^ c.s + A.q + A.q1 + A.g := by exact_mod_cast k5
  have k6' : (A.p : ℝ) + A.q1 + A.h ≤ 2 ^ c.s + A.q + A.p1 + A.g := by exact_mod_cast k6
  have hq1 : (A.q1 : ℝ) ≤ A.q := by
    have : A.q1 ≤ A.q := by simp only [hA, QCell.toCell]; exact Nat.mul_le_mul_left _ dm
    exact_mod_cast this
  have hU : ∀ n ≤ N, |imp (((A.p : ℝ) + A.p1 * x - A.g - A.h * y) / 2 ^ c.s) (((A.q : ℝ) + A.q1 * x) / 2 ^ c.s) n| ≤ (N : ℕ) := by
    intro n hn
    have P0 : 0 ≤ ((A.p : ℝ) + A.p1 * x - A.g - A.h * y) / 2 ^ c.s := div_nonneg (by linarith [m1.2, m2.1]) hs0.le
    have Q0 : 0 ≤ ((A.q : ℝ) + A.q1 * x) / 2 ^ c.s := div_nonneg (by linarith [m3.1]) hs0.le
    have Q1 : ((A.q : ℝ) + A.q1 * x) / 2 ^ c.s ≤ 1 ^ 2 := by rw [one_pow, div_le_one hs0]; linarith [m3.2]
    have P1 : ((A.p : ℝ) + A.p1 * x - A.g - A.h * y) / 2 ^ c.s ≤ 2 * 1 := by rw [mul_one, div_le_iff₀ hs0]; linarith [m1.1, m2.2]
    have D : 0 ≤ (1 : ℝ) ^ 2 - ((A.p : ℝ) + A.p1 * x - A.g - A.h * y) / 2 ^ c.s * 1 + ((A.q : ℝ) + A.q1 * x) / 2 ^ c.s := by
      have : (1 : ℝ) ^ 2 - ((A.p : ℝ) + A.p1 * x - A.g - A.h * y) / 2 ^ c.s * 1 + ((A.q : ℝ) + A.q1 * x) / 2 ^ c.s
          = (2 ^ c.s - (A.p + A.p1 * x - A.g - A.h * y) + (A.q + A.q1 * x)) / 2 ^ c.s := by field_simp
      rw [this]
      apply div_nonneg _ hs0.le
      -- linear in `x`, so it is enough to look at `x = ±1`
      have c1 : 0 ≤ 2 ^ c.s + (A.q : ℝ) + A.g - A.h - A.p + (A.q1 - A.p1) * x := by
        rcases le_total (A.q1 : ℝ) A.p1 with h | h
        · have h8 := mul_nonneg (sub_nonneg.2 h) (by linarith [hx'.2] : (0 : ℝ) ≤ 1 - x)
          linarith
        · have h8 := mul_nonneg (sub_nonneg.2 h) (by linarith [hx'.1] : (0 : ℝ) ≤ 1 + x)
          linarith
      linarith [m1.1]
    refine (imp_growth P0 Q0 zero_le_one Q1 P1 D n).trans ?_
    rw [one_pow, mul_one]; exact_mod_cast hn
  -- the scaled trajectory
  set z : ℕ → ℝ := fun t => match t with
    | 0 => 2 ^ (12 + e)
    | t + 1 => κ ^ t * (a.kp * 2 ^ e) * q β (l / 4 * g) (t + 1) with hz
  have h0 : (0 : ℕ) < c.n := by omega
  have err := traj_err hc (a := A) (fs := fun _ _ => 0) hr hx hy (fun n hn => hU n (hn.trans hM)) h0 (z := z)
    (by simp only [hz]; rw [ev_init]; push_cast; rfl) (by simp only [hz]; rw [ev_init]; simp [q]) (by
      intro t _
      rw [hP, hQ]
      have hκ2 : κ * 2 ^ (12 + e) = a.kp * 2 ^ e := by rw [hκ, pow_add]; field_simp; ring
      cases t with
      | zero =>
        show κ ^ 1 * (a.kp * 2 ^ e) * q β (l / 4 * g) 2 = κ * (1 + β - l / 4 * g) * (κ ^ 0 * (a.kp * 2 ^ e) * q β (l / 4 * g) 1) - κ ^ 2 * β * 2 ^ (12 + e) - _ * ((0 : ℤ) : ℝ)
        have : κ ^ 2 * β * 2 ^ (12 + e) = κ * β * (κ * 2 ^ (12 + e)) := by ring
        rw [this, hκ2]; simp only [q]; push_cast; ring
      | succ t =>
        show κ ^ (t + 2) * (a.kp * 2 ^ e) * q β (l / 4 * g) (t + 3) = κ * (1 + β - l / 4 * g) * (κ ^ (t + 1) * (a.kp * 2 ^ e) * q β (l / 4 * g) (t + 2))
          - κ ^ 2 * β * (κ ^ t * (a.kp * 2 ^ e) * q β (l / 4 * g) (t + 1)) - _ * ((0 : ℤ) : ℝ)
        rw [q_two]; push_cast; ring)
  intro t ht
  refine low_le_ev _ hx hy ?_
  refine (err t ht).trans ?_
  have : ulps c A (B1 c qe) (B2 c qe) * M * N ≤ R := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)) hR
  exact_mod_cast this

lemma rows_sound {c : Cst} {qe : ℕ → ℕ} (hc : Good c qe) (h1 : c.n = 1) {b1 b2 : ℕ} (hb1 : B1 c qe = b1) (hb2 : B2 c qe = b2) {sb e N l : ℕ} {a : QCell}
    {β g : ℝ} (hin : InQ sb a β g) (t : ℕ) :
    ((rowsP c b1 b2 (qe 0) sb e N a (a.toCell sb l N)).getD t 0 : ℝ) ≤ |(a.kp / 2 ^ 12 : ℝ) ^ t * (a.kp * 2 ^ e) * q β (l / 4 * g) (t + 1)| := by
  rcases Nat.eq_zero_or_pos ((rowsP c b1 b2 (qe 0) sb e N a (a.toCell sb l N)).getD t 0) with h0 | h0
  · rw [h0, Nat.cast_zero]; exact abs_nonneg _
  unfold rowsP at h0 ⊢
  by_cases hok : OkL c (qe 0) sb e N a (a.toCell sb l N)
  swap
  · rw [decide_eq_false hok] at h0; simp at h0
  rw [decide_eq_true hok] at h0 ⊢
  simp only at h0 ⊢
  have e1 := pk_init hc h1 (a.kp * 2 ^ e)
  have e2 := pk_init hc h1 (2 ^ (12 + e))
  rw [← e1, ← e2] at h0 ⊢
  have ri : ∀ v : ℕ, v ≤ 2 ^ qe 0 → Rng c qe (init fun _ => (v : ℤ)) := by
    intro v hv i hi j hj l hl
    unfold init
    split_ifs with h1
    · obtain ⟨rfl, rfl⟩ := h1; simpa using (by exact_mod_cast hv : (v : ℤ) ≤ 2 ^ qe 0)
    · simp
  have rb : ∀ i ≤ c.D1, ∀ j < c.J, ∀ l < c.n, |init (fun _ => ((a.kp * 2 ^ e : ℕ) : ℤ)) i j l| ≤ 2 ^ (c.r + 2) := fun i hi j hj l hl =>
    ((ri _ hok.2.2.1.1).bdd hc i hi j hj l hl).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨htN, hr, hv⟩ := lows_sound hc h1 hok.2.2.2.2.1 rfl N _ _ rb (ri _ hok.2.2.1.2) t h0
  have key := quad_one hc h1 hok (M := t + 1) htN hin (fun s hs => hr s (by omega)) (R := ulps c (a.toCell sb l N) b1 b2 * N * N) (by rw [hb1, hb2]) t (by omega)
  refine le_trans ?_ key
  have fin : ∀ (n : ℕ) (x : ℤ), n > 0 → (n : ℤ) = max x 0 → (n : ℝ) ≤ (x : ℝ) := by
    intro n x h3 h4
    have h5 : (n : ℤ) ≤ x := by omega
    exact_mod_cast h5
  exact fin _ _ h0 hv

/-- a list or nothing -/
def opt (b : Bool) (l : List ℕ) : List ℕ := match b with | true => l | false => []

/-- the whole test of a cell: curvatures `1, 7/4` and, if asked for, `5/2` (all over `1000`) -/
def quadC (c : Cst) (b1 b2 qe0 sb e N : ℕ) (third : Bool) (a : QCell) : Bool :=
  combP (a.kp ^ 2) N (257 * (a.kp * 2 ^ e) ^ 2 / 256 + 1) (rowsP c b1 b2 qe0 sb e N a (a.toCell sb 4 N)) (rowsP c b1 b2 qe0 sb e N a (a.toCell sb 7 N))
    (opt third (rowsP c b1 b2 qe0 sb e N a (a.toCell sb 10 N)))

/-- **a certified cell for the quadratics** -/
theorem quad_sound {c : Cst} {qe : ℕ → ℕ} (hc : Good c qe) (h1 : c.n = 1) {b1 b2 : ℕ} (hb1 : B1 c qe = b1) (hb2 : B2 c qe = b2) {sb e N : ℕ} {third : Bool}
    {a : QCell} (hkp : 0 < a.kp) (h : quadC c b1 b2 (qe 0) sb e N third a = true)
    {β g : ℝ} (hin : InQ sb a β g) : ∀ t < N, 1 < 560 * q β g (t + 1) ^ 2 + 326 * q β (7 / 4 * g) (t + 1) ^ 2 + 3 * q β (5 / 2 * g) (t + 1) ^ 2 := by
  intro t ht
  have m3 := comb_sound _ _ _ _ _ h t ht
  have p1 := rows_sound hc h1 hb1 hb2 (e := e) (N := N) (l := 4) hin t
  have p2 := rows_sound hc h1 hb1 hb2 (e := e) (N := N) (l := 7) hin t
  have p3 : ((opt third (rowsP c b1 b2 (qe 0) sb e N a (a.toCell sb 10 N))).getD t 0 : ℝ) ≤
      |(a.kp / 2 ^ 12 : ℝ) ^ t * (a.kp * 2 ^ e) * q β ((10 : ℕ) / 4 * g) (t + 1)| := by
    cases third with
    | true => exact rows_sound hc h1 hb1 hb2 (e := e) (N := N) (l := 10) hin t
    | false => simp only [opt, List.getD_nil, Nat.cast_zero]; exact abs_nonneg _
  have hkp : (0 : ℝ) < a.kp := by exact_mod_cast hkp
  set F : ℝ := (a.kp / 2 ^ 12 : ℝ) ^ t * (a.kp * 2 ^ e) with hF
  have hF0 : 0 < F := by positivity
  have sq : ∀ (z : ℕ) (v : ℝ), (z : ℝ) ≤ |F * v| → (z : ℝ) ^ 2 ≤ F ^ 2 * v ^ 2 := by
    intro z v hz
    rw [← mul_pow, ← sq_abs (F * v)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg z) hz 2
  have s1 := sq _ _ p1
  have s2 := sq _ _ p2
  have s3 := sq _ _ p3
  rw [show ((4 : ℕ) : ℝ) / 4 * g = g by norm_num] at s1
  rw [show ((7 : ℕ) : ℝ) / 4 * g = 7 / 4 * g by norm_num] at s2
  rw [show ((10 : ℕ) : ℝ) / 4 * g = 5 / 2 * g by norm_num] at s3
  have h3 : (257 : ℝ) * (a.kp * 2 ^ e) ^ 2 ≤ 256 * (257 * (a.kp * 2 ^ e) ^ 2 / 256 + 1 : ℕ) := by
    have : 257 * (a.kp * 2 ^ e) ^ 2 ≤ 256 * (257 * (a.kp * 2 ^ e) ^ 2 / 256 + 1) := by omega
    exact_mod_cast this
  have h4 : F ^ 2 = (a.kp * 2 ^ e : ℝ) ^ 2 * (((a.kp ^ 2 : ℕ) : ℝ) / 2 ^ 24) ^ t := by
    rw [hF, mul_pow, ← pow_mul, mul_comm t 2, pow_mul, div_pow]; push_cast; ring
  have h5 : 0 ≤ (((a.kp ^ 2 : ℕ) : ℝ) / 2 ^ 24) ^ t := by positivity
  have h6 := mul_le_mul_of_nonneg_right h3 h5
  have h7 : F ^ 2 * (257 / 256) ≤ F ^ 2 * (560 * q β g (t + 1) ^ 2 + 326 * q β (7 / 4 * g) (t + 1) ^ 2 + 3 * q β (5 / 2 * g) (t + 1) ^ 2) := by
    calc F ^ 2 * (257 / 256) ≤ ((257 * (a.kp * 2 ^ e) ^ 2 / 256 + 1 : ℕ) : ℝ) * (((a.kp ^ 2 : ℕ) : ℝ) / 2 ^ 24) ^ t := by rw [h4]; linarith
      _ ≤ _ := m3
      _ ≤ _ := by linarith
  linarith [le_of_mul_le_mul_left h7 (by positivity)]

end Tuning
