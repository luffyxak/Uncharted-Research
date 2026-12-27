import NegA

namespace Tuning

set_option maxHeartbeats 1000000 in
/-- momentum below `-1`, positive small step -/
lemma q_neg_pos {B g : ℝ} (hB : 1 < B) (hg : 0 ≤ g) (hg1 : g ≤ 1 / 500) {n : ℕ} (hn0 : 1 ≤ n) (hn : n ≤ 301) :
    1 / 20 ≤ |q (-B) g n| ∨ 1 / 10 ≤ |q (-B) (7 / 4 * g) n| := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨c1, c2⟩ := hcon
  obtain ⟨r, S, r0, S0, rS, rs, e⟩ := roots_neg (g := g) (by linarith : 0 < B)
  obtain ⟨r', S', r0', S0', rS', rs', e'⟩ := roots_neg (g := 7 / 4 * g) (by linarith : 0 < B)
  have F := q_formula' rs rS n
  have F' := q_formula' rs' rS' n
  have hnR : (n : ℝ) ≤ 301 := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have u0 : 0 ≤ 1 - r := by
    by_contra hh; push_neg at hh
    have := mul_neg_of_neg_of_pos hh (by linarith : 0 < 1 + S); linarith
  have u0' : 0 ≤ 1 - r' := by
    by_contra hh; push_neg at hh
    have := mul_neg_of_neg_of_pos hh (by linarith : 0 < 1 + S'); linarith
  have S1 : 1 ≤ S := by
    have := mul_le_mul_of_nonneg_right (by linarith : r ≤ 1) S0.le
    linarith
  have S1' : 1 ≤ S' := by
    have := mul_le_mul_of_nonneg_right (by linarith : r' ≤ 1) S0'.le
    linarith
  have u1 : 1 - r ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ 1 + S) u0
    linarith
  have u1' : 1 - r' ≤ 7 / 4000 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ 1 + S') u0'
    linarith
  -- monotone in the step
  have rr : r' ≤ r := by
    by_contra hh; push_neg at hh
    have hS : S' ≤ S := by
      by_contra h2; push_neg at h2
      have := mul_lt_mul'' hh h2 r0.le S0.le
      rw [rS, rS'] at this; exact lt_irrefl _ this
    linarith
  have p1 : 1 - n * (1 - r) ≤ r ^ n := by have := bern (u := 1 - r) (by linarith) n; simpa using this
  have p2 : (699 / 1000 : ℝ) ≤ r ^ n := by
    have := mul_le_mul hnR u1 u0 (by norm_num)
    linarith
  -- the alternating term has to cancel the slow one
  have hab := abs_lt.1 c1
  have k1 : (1 + S) * r ^ n - (r + S) * (1 / 20) < (-S) ^ n * (1 - r) := by
    have := mul_lt_mul_of_pos_left hab.2 (by linarith : 0 < r + S)
    rw [F] at this; linarith
  have hr1 : (r + S) * (1 / 20) ≤ (1 + S) * (1 / 20) := mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have k0 := mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ 1 + S)
  have k2 : 0 < (-S) ^ n * (1 - r) := by linarith
  have hev : Even n := by
    by_contra ho
    rw [Nat.not_even_iff_odd] at ho
    rw [ho.neg_pow] at k2
    have : 0 ≤ S ^ n * (1 - r) := by positivity
    linarith
  rw [hev.neg_pow] at k1 F'
  -- compare with the larger step
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hSS : S * r = S' * r' := by rw [mul_comm S, mul_comm S', rS, rS']
  have SS : S ≤ S' := by
    by_contra h2; push_neg at h2
    have := mul_lt_mul'' h2 (lt_of_le_of_ne rr (by rintro h3; rw [h3] at hSS; have := mul_right_cancel₀ r0.ne' hSS; linarith)) S0'.le r0'.le
    linarith
  -- `S'^(k+1) (1-r') ≥ 7/4 S^(k+1) (1-r)`
  have m1 : 7 / 4 * (S ^ (k + 1) * (1 - r)) ≤ S' ^ (k + 1) * (1 - r') := by
    have a1 : (1 - r') * (1 + S') = 7 / 4 * ((1 - r) * (1 + S)) := by rw [← e, ← e']
    have a2 : S ^ k ≤ S' ^ k := pow_le_pow_left₀ S0.le SS k
    have a3 : S * (1 + S') ≤ S' * (1 + S) := by linarith
    have a4 : 7 / 4 * (S * (1 - r)) ≤ S' * (1 - r') := by
      have : 7 / 4 * (S * (1 - r)) * (1 + S') ≤ S' * (1 - r') * (1 + S') := by
        calc 7 / 4 * (S * (1 - r)) * (1 + S') = 7 / 4 * (1 - r) * (S * (1 + S')) := by ring
          _ ≤ 7 / 4 * (1 - r) * (S' * (1 + S)) := mul_le_mul_of_nonneg_left a3 (by linarith)
          _ = S' * (7 / 4 * ((1 - r) * (1 + S))) := by ring
          _ = _ := by rw [← a1]; ring
      exact le_of_mul_le_mul_right this (by linarith)
    calc 7 / 4 * (S ^ (k + 1) * (1 - r)) = S ^ k * (7 / 4 * (S * (1 - r))) := by ring
      _ ≤ S' ^ k * (S' * (1 - r')) := mul_le_mul a2 a4 (by positivity) (by positivity)
      _ = _ := by ring
  have m2 : (1 + S') * r' ^ (k + 1) ≤ (1 + S) * r ^ (k + 1) := by
    have a1 : (1 + S') * r' ≤ (1 + S) * r := by linarith
    calc (1 + S') * r' ^ (k + 1) = ((1 + S') * r') * r' ^ k := by ring
      _ ≤ ((1 + S) * r) * r ^ k := mul_le_mul a1 (pow_le_pow_left₀ r0'.le rr k) (by positivity) (by positivity)
      _ = _ := by ring
  have hab' := (abs_lt.1 c2).1
  have k3 := mul_lt_mul_of_pos_left hab' (by linarith : 0 < r' + S')
  rw [F'] at k3
  have m3 : (r' + S') ≤ 2 * (1 + S) := by
    have h1 : 2 * r' - r = r' - (r - r') := by ring
    have h2 : 0 ≤ S * (2 * r' - r) := mul_nonneg S0.le (by linarith)
    have h3 : S' * r' ≤ (2 * S) * r' := by linarith
    have h4 := le_of_mul_le_mul_right h3 r0'
    linarith
  linarith

end Tuning
