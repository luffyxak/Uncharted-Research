import Cases
import SharpQuant

/-! Every setting and every iteration count: one of three quadratics is slow at step `t` or `t+1`, or the setting is in `region9`. -/

namespace Tuning

/-- The quadratic form that heavy ball multiplies by `β` at each step. -/
lemma q_form (β g : ℝ) (t : ℕ) :
    q β g (t + 1) ^ 2 - (1 + β - g) * q β g t * q β g (t + 1) + β * q β g t ^ 2 = g * β ^ t := by
  induction t with
  | zero => simp [q]; ring
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 from rfl, q_two, pow_succ β n, ← mul_assoc, ← ih]
    ring

/-- `t μ (1-μ)^t ≤ 1`. -/
lemma decay_beats {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (t : ℕ) : t * μ * (1 - μ) ^ t ≤ 1 := by
  have h2 : 1 + t * μ ≤ (1 + μ) ^ t := one_add_mul_le_pow (by linarith) t
  have h3 : (1 + μ) ^ t * (1 - μ) ^ t ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by linarith [sq_nonneg μ])
  have h4 : 0 ≤ (1 - μ) ^ t := pow_nonneg (by linarith) t
  have h5 := mul_le_mul_of_nonneg_right h2 h4
  linarith

/-- Momentum near one: the form cannot be small at two consecutive steps. -/
lemma form_case {μ β g : ℝ} (h0 : 0 < μ) (hμ : μ ≤ 1 / 1000) (hβ1 : (1 - 9 * μ) ^ 2 ≤ β) (hβ2 : β ≤ 2) (hg0 : 0 < g) (hg1 : g ≤ 1 / 100)
    {t : ℕ} (hT : 1 < 96 * g * (t : ℝ) ^ 2) :
    μ ^ 2 * (1 - 10 * μ) ^ t ≤ |q β g t| ∨ μ ^ 2 * (1 - 10 * μ) ^ t ≤ |q β g (t + 1)| := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hx, hy⟩ := hcon
  have hform := q_form β g t
  set x := q β g t
  set y := q β g (t + 1)
  clear_value x y
  obtain ⟨m, hm⟩ : ∃ m, m = μ ^ 2 * (1 - 10 * μ) ^ t := ⟨_, rfl⟩
  rw [← hm] at hx hy
  have ha : 0 < 1 - 9 * μ := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = (1 - 9 * μ) ^ t := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; exact pow_pos ha t
  have hβt : A ^ 2 ≤ β ^ t := by
    rw [hA, ← pow_mul, mul_comm t 2, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hβ1 t
  have hm0 : 0 ≤ m := (abs_nonneg x).trans hx.le
  -- the form is at most `7 m²`
  have hx2 : x ^ 2 ≤ m ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx.le 2
  have hy2 : y ^ 2 ≤ m ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg y) hy.le 2
  have hxy : |x * y| ≤ m ^ 2 := by
    rw [abs_mul, pow_two]; exact mul_le_mul hx.le hy.le (abs_nonneg y) hm0
  have hβ0 : 0 ≤ β := (sq_nonneg _).trans hβ1
  have h1 : g * β ^ t ≤ 7 * m ^ 2 := by
    have e1 : -((1 + β - g) * x * y) ≤ 3 * m ^ 2 := by
      have k1 : 0 ≤ 1 + β - g := by linarith
      have k2 := neg_abs_le (x * y)
      have k3 : (1 + β - g) * (-(x * y)) ≤ (1 + β - g) * m ^ 2 := mul_le_mul_of_nonneg_left (by linarith) k1
      have k4 : (1 + β - g) * m ^ 2 ≤ 3 * m ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg m)
      linarith
    have e2 : β * x ^ 2 ≤ 2 * m ^ 2 := mul_le_mul hβ2 hx2 (sq_nonneg x) (by norm_num)
    linarith [sq_nonneg m]
  have h2 : g * A ^ 2 ≤ 7 * m ^ 2 := (mul_le_mul_of_nonneg_left hβt hg0.le).trans h1
  -- `m` is much smaller
  obtain ⟨e, he⟩ : ∃ e, e = (1 - μ) ^ t := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; exact pow_nonneg (by linarith) t
  have hme : m ≤ μ ^ 2 * (A * e) := by
    rw [hm, hA, he, ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg μ)
    exact pow_le_pow_left₀ (by linarith) (by linarith [sq_nonneg μ]) t
  have hte : t * μ * e ≤ 1 := by rw [he]; exact decay_beats h0.le (by linarith) t
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h3 : t * m ≤ μ * A := by
    have k1 := mul_le_mul_of_nonneg_left hme ht0
    have k2 := mul_le_mul_of_nonneg_left hte (by positivity : 0 ≤ μ * A)
    linarith
  have h4 : (t * m) ^ 2 ≤ (μ * A) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have hA2 : 0 < A ^ 2 := by positivity
  have h5 : 1 * A ^ 2 < 96 * g * (t : ℝ) ^ 2 * A ^ 2 := mul_lt_mul_of_pos_right hT hA2
  have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 96 * (t : ℝ) ^ 2)
  have h7 : μ ^ 2 ≤ (1 / 1000) ^ 2 := pow_le_pow_left₀ h0.le hμ 2
  have h8 := mul_le_mul_of_nonneg_right h7 hA2.le
  linarith

set_option maxHeartbeats 1000000 in
/-- The case distinction for all iteration counts. -/
lemma all_cases {μ : ℝ} (h0 : 0 < μ) (hμ : μ ≤ 1 / 1000) (β γ : ℝ) (t : ℕ) :
    (∃ s, (s = t ∨ s = t + 1) ∧ (μ ^ 2 * (1 - 10 * μ) ^ t ≤ |q β (γ * μ) s| ∨ μ ^ 2 * (1 - 10 * μ) ^ t ≤ |q β (γ * (16 * μ)) s| ∨
      μ ^ 2 * (1 - 10 * μ) ^ t ≤ |q β (γ * 1) s|)) ∨ (β, γ) ∈ region9 μ := by
  have hm4 : μ ^ 2 * (1 - 10 * μ) ^ t ≤ 1 / 4 * (1 - 10 * μ) ^ t := by
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) t)
    have := pow_le_pow_left₀ h0.le hμ 2
    linarith
  have hr0 : 0 ≤ (1 - 10 * μ) ^ t := pow_nonneg (by linarith) t
  have hm5 : (1 - 10 * μ) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hm6 : μ ^ 2 * (1 - 10 * μ) ^ t ≤ 1 / 4 := by linarith
  have e16 : γ * (16 * μ) = 16 * (γ * μ) := by ring
  rcases lt_or_ge β 0 with hβ | hβ
  · left
    obtain ⟨B, rfl⟩ : ∃ B, β = -B := ⟨-β, by ring⟩
    have hB : 0 < B := by linarith
    rcases le_or_lt 2 γ with h2 | h2
    · refine ⟨t, Or.inl rfl, Or.inr (Or.inr ?_)⟩
      have := q_big (β := -B) (g := γ * 1) (by
        rw [abs_neg, abs_of_pos hB, mul_one, abs_of_nonpos (by linarith)]; linarith) t
      linarith
    rcases lt_or_ge γ (-(1 + B)) with h3 | h3
    · refine ⟨t, Or.inl rfl, Or.inr (Or.inr ?_)⟩
      have := q_pos (B := B) (c := 1 + -B - γ) (g := γ * 1) hB.le (by linarith) (by linarith) (by ring) t
      rw [abs_of_nonneg (by linarith)]; linarith
    have h4 : γ * μ ≤ 2 * μ := mul_le_mul_of_nonneg_right h2.le h0.le
    have h5 : -(1 + B) * μ ≤ γ * μ := mul_le_mul_of_nonneg_right (by linarith) h0.le
    have h6 : 0 ≤ (1 + B) * μ := by positivity
    obtain ⟨r, S, r0, S0, rS, rs, e, hr⟩ := neg_roots (g := γ * μ) (ε := 2 * μ) hB (by linarith) (by linarith) (by linarith) h4
    obtain ⟨a1, a2⟩ := abs_le.1 hr
    have key : ∀ s, (s = t ∨ s = t + 1) → (-S) ^ s * (1 - r) ≤ 0 → 1 / 4 * (1 - 10 * μ) ^ t ≤ q (-B) (γ * μ) s := by
      intro s hs hsgn
      have k1 := q_formula (β := -B) (g := γ * μ) rs (by linarith) s
      have k2 : (1 - 4 * μ) ^ s ≤ r ^ s := pow_le_pow_left₀ (by linarith) (by linarith) s
      have k3 : 1 / 2 * (1 - 10 * μ) ^ t ≤ (1 - 4 * μ) ^ s := by
        have k4 : (1 - 10 * μ) ^ t ≤ (1 - 4 * μ) ^ t := pow_le_pow_left₀ (by linarith) (by linarith) t
        rcases hs with rfl | rfl
        · linarith
        · rw [pow_succ]
          have := mul_le_mul k4 (by linarith : 1 / 2 ≤ 1 - 4 * μ) (by norm_num) (pow_nonneg (by linarith) t)
          linarith
      have k5 : (1 + S) * (1 / 2 * (1 - 10 * μ) ^ t) ≤ (r + S) * q (-B) (γ * μ) s := by
        rw [k1]
        have := mul_le_mul_of_nonneg_left (k3.trans k2) (by linarith : 0 ≤ 1 + S)
        linarith
      have k6 : (r + S) * (1 / 4 * (1 - 10 * μ) ^ t) ≤ (1 + S) * (1 / 2 * (1 - 10 * μ) ^ t) := by
        have := mul_le_mul_of_nonneg_right (by linarith : r + S ≤ 2 * (1 + S)) hr0
        linarith
      exact le_of_mul_le_mul_left (k6.trans k5) (by linarith)
    rcases le_total ((-S) ^ t * (1 - r)) 0 with h7 | h7
    · refine ⟨t, Or.inl rfl, Or.inl ?_⟩
      exact hm4.trans ((key t (Or.inl rfl) h7).trans (le_abs_self _))
    · refine ⟨t + 1, Or.inr rfl, Or.inl ?_⟩
      refine hm4.trans ((key (t + 1) (Or.inr rfl) ?_).trans (le_abs_self _))
      have := mul_nonneg S0.le h7
      rw [pow_succ]; linarith
  rcases le_or_lt γ 0 with hγ | hγ
  · left
    refine ⟨t, Or.inl rfl, Or.inl ?_⟩
    have := q_neg_step hβ (mul_nonpos_of_nonpos_of_nonneg hγ h0.le) t
    rw [abs_of_nonneg (by linarith)]; linarith
  rcases lt_or_ge (2 * (1 + β)) γ with hb | hb
  · left
    refine ⟨t, Or.inl rfl, Or.inr (Or.inr ?_)⟩
    have := q_big (β := β) (g := γ * 1) (by
      rw [abs_of_nonneg hβ, mul_one, abs_of_nonpos (by linarith)]; linarith) t
    linarith
  have hg0 : 0 < γ * μ := mul_pos hγ h0
  rcases le_or_lt β ((1 - 9 * μ) ^ 2) with hs | hs
  · rcases le_or_lt ((1 - 9 * μ) ^ 2 - (1 + β - γ * μ) * (1 - 9 * μ) + β) 0 with hp | hp
    · left
      refine ⟨t, Or.inl rfl, Or.inl ?_⟩
      have h1 := q_slow (β := β) (g := γ * μ) (ρ := 1 - 9 * μ) hβ (by linarith) (by linarith) hp t
      have h2 : (1 - 10 * μ) ^ t ≤ (1 - 9 * μ) ^ t := pow_le_pow_left₀ (by linarith) (by linarith) t
      exact hm4.trans ((by linarith : 1 / 4 * (1 - 10 * μ) ^ t ≤ q β (γ * μ) t).trans (le_abs_self _))
    · right; exact ⟨hβ, hs, hp.le, hb⟩
  left
  by_cases hhyp : 1 < β ∧ 32 * (γ * μ) * (2 + (β - 1)) ≤ (β - 1) ^ 2
  · have := q_pair_big (b := β - 1) (g := γ * μ) (by linarith [hhyp.1]) hg0.le hhyp.2 t
    rw [show 1 + (β - 1) = β by ring] at this
    rcases this with h | h
    · exact ⟨t, Or.inl rfl, Or.inl (hm6.trans h)⟩
    · refine ⟨t, Or.inl rfl, Or.inr (Or.inl ?_)⟩
      rw [e16]; exact hm6.trans h
  have hβ2 : β ≤ 2 ∧ (β ≤ 1 ∨ (β - 1) ^ 2 ≤ 96 * (γ * μ)) := by
    rcases le_or_lt β 1 with h | h
    · exact ⟨by linarith, Or.inl h⟩
    · have h2 : (β - 1) ^ 2 < 32 * (γ * μ) * (2 + (β - 1)) := lt_of_not_ge fun hh => hhyp ⟨h, hh⟩
      have h3 : β - 1 ≤ 1 := by
        refine le_of_not_lt fun hh => ?_
        have h4 : γ * μ ≤ 2 * (1 + β) * μ := mul_le_mul_of_nonneg_right hb h0.le
        have h5 : 32 * (γ * μ) * (2 + (β - 1)) ≤ 32 * (2 * (1 + β) * μ) * (2 + (β - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h6 : (1 + β) ^ 2 ≤ (3 * (β - 1)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h7 : 64 * μ * (1 + β) ^ 2 ≤ 64 * μ * (3 * (β - 1)) ^ 2 := mul_le_mul_of_nonneg_left h6 (by linarith)
        have h8 : 64 * μ * (3 * (β - 1)) ^ 2 ≤ (β - 1) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hμ (sq_nonneg (β - 1))
          linarith [sq_nonneg (β - 1)]
        linarith
      refine ⟨by linarith, Or.inr ?_⟩
      have := mul_le_mul_of_nonneg_left (by linarith : 2 + (β - 1) ≤ 3) (by linarith : 0 ≤ 32 * (γ * μ))
      linarith
  obtain ⟨hβ2, hsq⟩ := hβ2
  rcases le_or_lt (96 * (γ * μ) * (t : ℝ) ^ 2) 1 with hT | hT
  · refine ⟨t, Or.inl rfl, Or.inl (hm6.trans ?_)⟩
    have h1 : ∀ s ≤ t, β ^ s ≤ 3 := by
      intro s hst
      rcases le_or_lt β 1 with h | h
      · exact (pow_le_one₀ hβ h).trans (by norm_num)
      · have hb2 : (β - 1) ^ 2 ≤ 96 * (γ * μ) := by
          rcases hsq with h2 | h2
          · linarith
          · exact h2
        have hbj : (β - 1) * t ≤ 1 := by
          have h3 : ((β - 1) * t) ^ 2 ≤ 1 ^ 2 := by
            have := mul_le_mul_of_nonneg_right hb2 (sq_nonneg (t : ℝ))
            linarith
          exact le_of_sq_le_sq h3 (by norm_num)
        calc β ^ s ≤ β ^ t := pow_le_pow_right₀ h.le hst
          _ ≤ (Real.exp (β - 1)) ^ t := pow_le_pow_left₀ hβ (by linarith [Real.add_one_le_exp (β - 1)]) t
          _ = Real.exp ((β - 1) * t) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp 1 := Real.exp_le_exp.2 hbj
          _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have := (q_early hβ hg0.le h1 (by linarith) t le_rfl).1
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hg1 : γ * μ ≤ 1 / 100 := by
      have := mul_le_mul (by linarith : γ ≤ 6) hμ h0.le (by norm_num)
      linarith
    rcases form_case h0 hμ hs.le hβ2 hg0 hg1 hT with h | h
    · exact ⟨t, Or.inl rfl, Or.inl h⟩
    · exact ⟨t + 1, Or.inr rfl, Or.inl h⟩

end Tuning
