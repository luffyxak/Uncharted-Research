import NegC
import NegB

/-! The five plain quadratics of the function, and every setting where they need no computation. -/

namespace Tuning

/-- squared slopes of the five quadratics, with their weights (in thousandths of the starting gap) -/
noncomputable def QS (β γ : ℝ) (n : ℕ) : ℝ :=
  560 * q β (γ / 1000) n ^ 2 + 326 * q β (7 / 4 * (γ / 1000)) n ^ 2 + 3 * q β (5 / 2 * (γ / 1000)) n ^ 2 +
    17 * q β (16 * (γ / 1000)) n ^ 2 + 21 / 20 * q β γ n ^ 2

lemma sq_of_abs {x c : ℝ} (hc : 0 ≤ c) (h : c ≤ |x|) : c ^ 2 ≤ x ^ 2 := by
  rw [← sq_abs x]; exact pow_le_pow_left₀ hc h 2

lemma QS_big {β γ : ℝ} {n : ℕ} (h : 1 ≤ |q β γ n|) : 1 < QS β γ n := by
  have := sq_of_abs zero_le_one h
  have h2 := sq_nonneg (q β (γ / 1000) n)
  have h3 := sq_nonneg (q β (5 / 2 * (γ / 1000)) n)
  have h4 := sq_nonneg (q β (7 / 4 * (γ / 1000)) n)
  have h5 := sq_nonneg (q β (16 * (γ / 1000)) n)
  unfold QS; linarith

lemma QS_1 {β γ c : ℝ} {n : ℕ} (hc : 0 ≤ c) (h : c ≤ |q β (γ / 1000) n|) (h1 : 1 < 560 * c ^ 2) : 1 < QS β γ n := by
  have := sq_of_abs hc h
  have h2 := sq_nonneg (q β (7 / 4 * (γ / 1000)) n)
  have h3 := sq_nonneg (q β (5 / 2 * (γ / 1000)) n)
  have h4 := sq_nonneg (q β (16 * (γ / 1000)) n)
  have h5 := sq_nonneg (q β γ n)
  unfold QS; linarith

lemma QS_2 {β γ c : ℝ} {n : ℕ} (hc : 0 ≤ c) (h : c ≤ |q β (7 / 4 * (γ / 1000)) n|) (h1 : 1 < 326 * c ^ 2) : 1 < QS β γ n := by
  have := sq_of_abs hc h
  have h2 := sq_nonneg (q β (γ / 1000) n)
  have h3 := sq_nonneg (q β (5 / 2 * (γ / 1000)) n)
  have h4 := sq_nonneg (q β (16 * (γ / 1000)) n)
  have h5 := sq_nonneg (q β γ n)
  unfold QS; linarith

lemma QS_4 {β γ c : ℝ} {n : ℕ} (hc : 0 ≤ c) (h : c ≤ |q β (16 * (γ / 1000)) n|) (h1 : 1 < 17 * c ^ 2) : 1 < QS β γ n := by
  have := sq_of_abs hc h
  have h2 := sq_nonneg (q β (γ / 1000) n)
  have h3 := sq_nonneg (q β (5 / 2 * (γ / 1000)) n)
  have h4 := sq_nonneg (q β (7 / 4 * (γ / 1000)) n)
  have h5 := sq_nonneg (q β γ n)
  unfold QS; linarith

/-- all negative momenta -/
lemma QS_neg {B γ : ℝ} (hB : 0 < B) {n : ℕ} (hn0 : 1 ≤ n) (hn : n ≤ 301) : 1 < QS (-B) γ n := by
  rcases le_or_lt 2 γ with h1 | h1
  · refine QS_big (q_big ?_ n)
    rw [abs_neg, abs_of_pos hB, abs_of_neg (by linarith)]; linarith
  rcases le_or_lt γ (-(2 * B)) with h2 | h2
  · refine QS_big (q_big ?_ n)
    rw [abs_neg, abs_of_pos hB, abs_of_pos (by linarith)]; linarith
  rcases le_or_lt B 1 with h3 | h3
  · have := q_neg_small (g := γ / 1000) hB h3 (by linarith) (by linarith) hn0 hn
    exact QS_1 (c := 1 / 3) (by norm_num) (this.trans (le_abs_self _)) (by norm_num)
  rcases le_or_lt 0 γ with h4 | h4
  · rcases q_neg_pos (g := γ / 1000) h3 (by linarith) (by linarith) hn0 hn with h | h
    · exact QS_1 (by norm_num) h (by norm_num)
    · exact QS_2 (by norm_num) h (by norm_num)
  · have e : -(-γ / 1000) = γ / 1000 := by ring
    rcases q_neg_neg (h := -γ / 1000) h3 (by linarith) (by linarith) hn0 with h | h | h
    · rw [e] at h; exact QS_1 (by norm_num) h (by norm_num)
    · rw [e] at h; exact QS_2 (by norm_num) h (by norm_num)
    · rw [e] at h; exact QS_4 (by norm_num) h (by norm_num)

lemma QS_step_neg {β γ : ℝ} (hβ : 0 ≤ β) (hγ : γ ≤ 0) (n : ℕ) : 1 < QS β γ n :=
  QS_big ((q_neg_step hβ hγ n).trans (le_abs_self _))

lemma QS_huge {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 2 + 2 * β ≤ γ) (n : ℕ) : 1 < QS β γ n := by
  refine QS_big (q_big ?_ n)
  rw [abs_of_nonneg hβ, abs_of_neg (by linarith)]; linarith

lemma QS_pair {β γ : ℝ} (hβ : 1 < β) (hγ : 0 ≤ γ) (h : 32 * (γ / 1000) * (1 + β) ≤ (β - 1) ^ 2) (n : ℕ) : 1 < QS β γ n := by
  have := q_pair_big (b := β - 1) (g := γ / 1000) (by linarith) (by linarith) (by rw [show 2 + (β - 1) = 1 + β by ring]; exact h) n
  rw [show 1 + (β - 1) = β by ring] at this
  rcases this with h | h
  · exact QS_1 (c := 1 / 4) (by norm_num) h (by norm_num)
  · exact QS_4 (c := 1 / 4) (by norm_num) h (by norm_num)

/-- momentum far above one -/
lemma QS_far {β γ : ℝ} (hβ : 17 / 10 ≤ β) (n : ℕ) : 1 < QS β γ n := by
  rcases le_or_lt γ 0 with h | h
  · exact QS_step_neg (by linarith) h n
  rcases le_or_lt (2 + 2 * β) γ with h1 | h1
  · exact QS_huge (by linarith) h1 n
  refine QS_pair (by linarith) h.le ?_ n
  nlinarith

lemma QS_early {β γ : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 + 36 / 10000) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 35 / 10000) {n : ℕ} (hn : n ≤ 301) :
    1 < QS β γ n := by
  have := (q_early (g := γ / 1000) hβ (by linarith) (T := 301) (fun s hs => by
    calc β ^ s ≤ (1 + 36 / 10000) ^ s := pow_le_pow_left₀ hβ hβ1 s
      _ ≤ (1 + 36 / 10000) ^ 301 := pow_le_pow_right₀ (by norm_num) hs
      _ ≤ 3 := by norm_num) (by norm_num; linarith) n hn).1
  have hn' : (n : ℝ) ^ 2 ≤ 301 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hn) 2
  have h2 : 3 * (γ / 1000) * (n : ℝ) ^ 2 ≤ 3 * (35 / 10000 / 1000) * 301 ^ 2 := mul_le_mul (by linarith) hn' (by positivity) (by norm_num)
  exact QS_1 (c := 48 / 1000) (by norm_num) (le_trans (by linarith) (le_abs_self _)) (by norm_num)

lemma QS_slow {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h : 9897 * γ ≤ 103000 * (9897 / 10000 - β)) {n : ℕ} (hn : n ≤ 301) :
    1 < QS β γ n := by
  have := q_slow (β := β) (g := γ / 1000) (ρ := 9897 / 10000) hβ (by norm_num) (by norm_num) (by linarith) n
  have h1 : (443 / 10000 : ℝ) ≤ (9897 / 10000) ^ n :=
    le_trans (by norm_num) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
  exact QS_1 (c := 443 / 10000) (by norm_num) (h1.trans (this.trans (le_abs_self _))) (by norm_num)

end Tuning
