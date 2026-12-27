import Sem3

/-! From integer tables to real trajectories: truncation, rounding and the impulse response. -/

namespace Tuning
open Finset

/-- value of the truncated polynomial -/
noncomputable def ev (c : Cst) (u : ℕ → ℕ → ℕ → ℤ) (x y : ℝ) (l : ℕ) : ℝ :=
  ∑ i ∈ range (c.D1 + 1), ∑ j ∈ range (c.D2 + 1), (u i j l : ℝ) * (x ^ i * y ^ j)

lemma sum_flat (f : ℕ → ℝ) (m n : ℕ) : ∑ i ∈ range m, ∑ j ∈ range n, f (i * n + j) = ∑ e ∈ range (m * n), f e := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

section shift
variable (D1 D2 : ℕ) (v : ℕ → ℕ → ℝ) (x y : ℝ)

lemma ev_shift1 : ∑ i ∈ range (D1 + 1), ∑ j ∈ range (D2 + 1), (if i = 0 then 0 else v (i - 1) j) * (x ^ i * y ^ j)
    = x * (∑ i ∈ range (D1 + 1), ∑ j ∈ range (D2 + 1), v i j * (x ^ i * y ^ j)) - x * ∑ j ∈ range (D2 + 1), v D1 j * (x ^ D1 * y ^ j) := by
  rw [sum_range_succ', sum_range_succ (fun i => ∑ j ∈ range (D2 + 1), v i j * (x ^ i * y ^ j))]
  simp only [if_true, zero_mul, sum_const_zero, add_zero, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  rw [mul_add, add_sub_cancel_right, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
  rw [pow_succ]; ring

lemma ev_shift2 : ∑ i ∈ range (D1 + 1), ∑ j ∈ range (D2 + 1), (if j = 0 then 0 else v i (j - 1)) * (x ^ i * y ^ j)
    = y * (∑ i ∈ range (D1 + 1), ∑ j ∈ range (D2 + 1), v i j * (x ^ i * y ^ j)) - y * ∑ i ∈ range (D1 + 1), v i D2 * (x ^ i * y ^ D2) := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range_succ', sum_range_succ (fun j => v i j * (x ^ i * y ^ j))]
  simp only [if_true, zero_mul, add_zero, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  rw [mul_add, add_sub_cancel_right, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ]; ring

lemma ev_const (z : ℝ) : ∑ i ∈ range (D1 + 1), ∑ j ∈ range (D2 + 1), (if i = 0 ∧ j = 0 then z else 0) * (x ^ i * y ^ j) = z := by
  rw [sum_eq_single 0, sum_eq_single 0]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; simp at h
  · intro i _ hi; apply sum_eq_zero; intro j _; simp [hi]
  · intro h; simp at h

lemma ev_lin (hD : 0 < D2) (z : ℝ) : ∑ i ∈ range (D1 + 1), ∑ j ∈ range (D2 + 1), (if i = 0 ∧ j = 1 then z else 0) * (x ^ i * y ^ j) = z * y := by
  rw [sum_eq_single 0, sum_eq_single 1]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; simp at h; omega
  · intro i _ hi; apply sum_eq_zero; intro j _; simp [hi]
  · intro h; simp at h
end shift

/-- the two bounds used for the truncation error -/
def B1 (c : Cst) (qe : ℕ → ℕ) : ℕ := ∑ j ∈ range (c.D2 + 1), 2 ^ qe (c.D1 * c.J + j)
def B2 (c : Cst) (qe : ℕ → ℕ) : ℕ := ∑ i ∈ range (c.D1 + 1), 2 ^ qe (i * c.J + c.D2)

def Rng (c : Cst) (qe : ℕ → ℕ) (u : ℕ → ℕ → ℕ → ℤ) : Prop := ∀ i ≤ c.D1, ∀ j < c.J, ∀ l < c.n, |u i j l| ≤ 2 ^ qe (i * c.J + j)

lemma Rng.bdd {c : Cst} {qe : ℕ → ℕ} (hc : Good c qe) {u : ℕ → ℕ → ℕ → ℤ} (h : Rng c qe u) : Bdd c u := fun i hi j hj l hl =>
  (h i hi j hj l hl).trans (pow_le_pow_right₀ (by norm_num) (hc.hq _ (by
    calc i * c.J + j < i * c.J + c.J := by omega
      _ = (i + 1) * c.J := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (show i + 1 ≤ c.D1 + 1 by omega))))

lemma mono_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (i j : ℕ) : |x ^ i * y ^ j| ≤ 1 := by
  rw [abs_mul, abs_pow, abs_pow]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) hx) (by positivity) (pow_le_one₀ (abs_nonneg _) hy)

/-- one step: what the table loses against the exact recursion -/
theorem ev_next {c : Cst} {qe : ℕ → ℕ} (hc : Good c qe) (a : Cell) {u up : ℕ → ℕ → ℕ → ℤ} (hu : Rng c qe u) (hup : Rng c qe up) (f : ℕ → ℤ)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) {l : ℕ} (hl : l < c.n) :
    |2 ^ c.s * ev c (next c a u up f) x y l - ((a.p + a.p1 * x - a.g - a.h * y) * ev c u x y l - (a.q + a.q1 * x) * ev c up x y l - (a.g + a.h * y) * f l)|
      ≤ (a.p1 + a.q1) * B1 c qe + a.h * B2 c qe + 2 ^ c.s * ((c.D1 + 1) * (c.D2 + 1)) := by
  -- the numerator exactly
  have e1 : ∑ i ∈ range (c.D1 + 1), ∑ j ∈ range (c.D2 + 1), (num a u up f i j l : ℝ) * (x ^ i * y ^ j)
      = (a.p + a.p1 * x - a.g - a.h * y) * ev c u x y l - (a.q + a.q1 * x) * ev c up x y l - (a.g + a.h * y) * f l
        - a.p1 * (x * ∑ j ∈ range (c.D2 + 1), (u c.D1 j l : ℝ) * (x ^ c.D1 * y ^ j))
        + a.q1 * (x * ∑ j ∈ range (c.D2 + 1), (up c.D1 j l : ℝ) * (x ^ c.D1 * y ^ j))
        + a.h * (y * ∑ i ∈ range (c.D1 + 1), (u i c.D2 l : ℝ) * (x ^ i * y ^ c.D2)) := by
    have s1 := ev_shift1 c.D1 c.D2 (fun i j => (u i j l : ℝ)) x y
    have s2 := ev_shift1 c.D1 c.D2 (fun i j => (up i j l : ℝ)) x y
    have s3 := ev_shift2 c.D1 c.D2 (fun i j => (u i j l : ℝ)) x y
    have s4 := ev_const c.D1 c.D2 x y (f l : ℝ)
    have s5 := ev_lin c.D1 c.D2 x y hc.hD2 (f l : ℝ)
    have e : ∀ i ∈ range (c.D1 + 1), ∀ j ∈ range (c.D2 + 1), (num a u up f i j l : ℝ) * (x ^ i * y ^ j)
        = a.p * ((u i j l : ℝ) * (x ^ i * y ^ j)) + a.p1 * ((if i = 0 then 0 else (u (i - 1) j l : ℝ)) * (x ^ i * y ^ j))
          - a.q * ((up i j l : ℝ) * (x ^ i * y ^ j)) - a.q1 * ((if i = 0 then 0 else (up (i - 1) j l : ℝ)) * (x ^ i * y ^ j))
          - a.g * ((u i j l : ℝ) * (x ^ i * y ^ j)) - a.g * ((if i = 0 ∧ j = 0 then (f l : ℝ) else 0) * (x ^ i * y ^ j))
          - a.h * ((if j = 0 then 0 else (u i (j - 1) l : ℝ)) * (x ^ i * y ^ j)) - a.h * ((if i = 0 ∧ j = 1 then (f l : ℝ) else 0) * (x ^ i * y ^ j)) := by
      intro i _ j _
      unfold num
      by_cases h1 : i = 0 <;> by_cases h2 : j = 0 <;> by_cases h3 : j = 1 <;> simp [h1, h2, h3] <;> ring
    rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => e i hi j hj]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    simp only at s1 s2 s3
    rw [s1, s2, s3, s4, s5]
    unfold ev; ring
  -- rounding
  have e2 : |2 ^ c.s * ev c (next c a u up f) x y l - ∑ i ∈ range (c.D1 + 1), ∑ j ∈ range (c.D2 + 1), (num a u up f i j l : ℝ) * (x ^ i * y ^ j)|
      ≤ 2 ^ c.s * ((c.D1 + 1) * (c.D2 + 1)) := by
    unfold ev
    rw [mul_sum, ← sum_sub_distrib]
    calc _ ≤ ∑ i ∈ range (c.D1 + 1), ∑ j ∈ range (c.D2 + 1), (2 : ℝ) ^ c.s := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
          rw [mul_sum, ← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
          have h1 : |(2 : ℝ) ^ c.s * (next c a u up f i j l : ℝ) - (num a u up f i j l : ℝ)| ≤ 2 ^ c.s := by
            unfold next
            have h2 := Int.emod_add_ediv (num a u up f i j l) (2 ^ c.s)
            have h3 := Int.emod_nonneg (num a u up f i j l) (show (2 : ℤ) ^ c.s ≠ 0 by positivity)
            have h4 := Int.emod_lt_of_pos (num a u up f i j l) (show (0 : ℤ) < 2 ^ c.s by positivity)
            have h5 : (2 : ℤ) ^ c.s * (num a u up f i j l / 2 ^ c.s) - num a u up f i j l = - (num a u up f i j l % 2 ^ c.s) := by linarith
            have h6 : |(2 : ℤ) ^ c.s * (num a u up f i j l / 2 ^ c.s) - num a u up f i j l| ≤ 2 ^ c.s := by
              rw [h5, abs_neg, abs_of_nonneg h3]; exact h4.le
            exact_mod_cast h6
          have h7 : (2 : ℝ) ^ c.s * ((next c a u up f i j l : ℝ) * (x ^ i * y ^ j)) - (num a u up f i j l : ℝ) * (x ^ i * y ^ j)
              = ((2 : ℝ) ^ c.s * (next c a u up f i j l : ℝ) - (num a u up f i j l : ℝ)) * (x ^ i * y ^ j) := by ring
          rw [h7, abs_mul]
          calc _ ≤ (2 : ℝ) ^ c.s * 1 := mul_le_mul h1 (mono_le_one hx hy i j) (abs_nonneg _) (by positivity)
            _ = _ := mul_one _
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have b1 : ∀ v : ℕ → ℕ → ℕ → ℤ, Rng c qe v → |x * ∑ j ∈ range (c.D2 + 1), (v c.D1 j l : ℝ) * (x ^ c.D1 * y ^ j)| ≤ B1 c qe := by
    intro v hv
    rw [abs_mul]
    calc _ ≤ 1 * |∑ j ∈ range (c.D2 + 1), (v c.D1 j l : ℝ) * (x ^ c.D1 * y ^ j)| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ ≤ ∑ j ∈ range (c.D2 + 1), (2 : ℝ) ^ qe (c.D1 * c.J + j) := by
          rw [one_mul]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
          rw [abs_mul]
          have h1 : |(v c.D1 j l : ℝ)| ≤ 2 ^ qe (c.D1 * c.J + j) := by exact_mod_cast hv c.D1 le_rfl j (by simpa using hj) l hl
          calc _ ≤ (2 : ℝ) ^ qe (c.D1 * c.J + j) * 1 := mul_le_mul h1 (mono_le_one hx hy _ j) (abs_nonneg _) (by positivity)
            _ = _ := mul_one _
      _ = _ := by unfold B1; push_cast; rfl
  have b2 : |y * ∑ i ∈ range (c.D1 + 1), (u i c.D2 l : ℝ) * (x ^ i * y ^ c.D2)| ≤ B2 c qe := by
    rw [abs_mul]
    calc _ ≤ 1 * |∑ i ∈ range (c.D1 + 1), (u i c.D2 l : ℝ) * (x ^ i * y ^ c.D2)| := mul_le_mul_of_nonneg_right hy (abs_nonneg _)
      _ ≤ ∑ i ∈ range (c.D1 + 1), (2 : ℝ) ^ qe (i * c.J + c.D2) := by
          rw [one_mul]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
          rw [abs_mul]
          have h1 : |(u i c.D2 l : ℝ)| ≤ 2 ^ qe (i * c.J + c.D2) := by exact_mod_cast hu i (by simpa [Nat.lt_succ_iff] using hi) c.D2 (by simp [Cst.J]) l hl
          calc _ ≤ (2 : ℝ) ^ qe (i * c.J + c.D2) * 1 := mul_le_mul h1 (mono_le_one hx hy i _) (abs_nonneg _) (by positivity)
            _ = _ := mul_one _
      _ = _ := by unfold B2; push_cast; rfl
  rw [e1] at e2
  have c1 := mul_le_mul_of_nonneg_left (b1 u hu) (Nat.cast_nonneg (α := ℝ) a.p1)
  have c2 := mul_le_mul_of_nonneg_left (b1 up hup) (Nat.cast_nonneg (α := ℝ) a.q1)
  have c3 := mul_le_mul_of_nonneg_left b2 (Nat.cast_nonneg (α := ℝ) a.h)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a.p1), ← abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a.p1)] at c1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a.q1), ← abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a.q1)] at c2
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a.h), ← abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a.h)] at c3
  rw [abs_le] at *
  constructor <;> linarith [e2.1, e2.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]

/-- impulse response of `e_{n+2} = P e_{n+1} - Q e_n` -/
def imp (P Q : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => P * imp P Q (n + 1) - Q * imp P Q n

/-- accumulated error -/
lemma err_bound {P Q Φ U : ℝ} {T : ℕ} (hU : ∀ n ≤ T, |imp P Q n| ≤ U) {e : ℕ → ℝ} (h0 : e 0 = 0) (h1 : e 1 = 0)
    (h : ∀ t < T, |e (t + 2) - (P * e (t + 1) - Q * e t)| ≤ Φ) : ∀ t ≤ T, |e (t + 1)| ≤ t * (U * Φ) := by
  set d : ℕ → ℝ := fun t => e (t + 2) - (P * e (t + 1) - Q * e t) with hd
  have key : ∀ t, e t = ∑ s ∈ range t, imp P Q (t - 1 - s) * d s ∧ e (t + 1) = ∑ s ∈ range (t + 1), imp P Q (t - s) * d s := by
    intro t
    induction t with
    | zero => constructor <;> simp [h0, h1, imp]
    | succ t ih =>
      refine ⟨by rw [ih.2]; simp, ?_⟩
      have e1 : e (t + 2) = P * e (t + 1) - Q * e t + d t := by simp only [hd]; ring
      rw [e1, sum_range_succ, sum_range_succ, ih.1, ih.2, sum_range_succ]
      have e2 : ∑ s ∈ range t, imp P Q (t + 1 - s) * d s = P * ∑ s ∈ range t, imp P Q (t - s) * d s - Q * ∑ s ∈ range t, imp P Q (t - 1 - s) * d s := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun s hs => ?_
        have h3 := mem_range.1 hs
        obtain ⟨k, hk⟩ : ∃ k, t = s + 1 + k := ⟨t - s - 1, by omega⟩
        have a1 : t + 1 - s = k + 2 := by omega
        have a2 : t - s = k + 1 := by omega
        have a3 : t - 1 - s = k := by omega
        rw [a1, a2, a3]; simp only [imp]; ring
      rw [e2]; simp [imp]
  intro t ht
  rw [(key t).2, sum_range_succ]
  simp only [Nat.sub_self, imp, zero_mul, add_zero]
  calc _ ≤ ∑ s ∈ range t, U * Φ := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
        have h3 := mem_range.1 hs
        rw [abs_mul]
        exact mul_le_mul (hU _ (by omega)) (h s (by omega)) (abs_nonneg _) ((abs_nonneg _).trans (hU 0 (Nat.zero_le _)))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end Tuning
