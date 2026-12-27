import OneStable
import OneFunction

/-! One function on the line that carries finitely many cycles at different scales, with a linear core at its minimiser. -/

namespace Tuning

/-- A window at a coarse scale `a` is compatible with every window at a much finer scale `b`. -/
lemma coarse_fine {a b X V r M' r' c' v' : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 < r) (hr' : 0 ≤ r') (hM' : 0 ≤ M')
    (hsep : b * (2 * M' + r') ≤ a * r) (hc : |c'| ≤ b * M') (hv : |v'| ≤ b * M')
    (hs : (0 < X ∧ r ≤ V ∧ V + 3 * r ≤ X) ∨ (X < 0 ∧ V ≤ -r ∧ X + 3 * r ≤ V)) :
    (∀ x, |x - c'| ≤ b * r' → v' ≤ a * V + max 0 (x - a * X - a * r)) ∧
      ∀ x, |x - a * X| ≤ a * r → a * V ≤ v' + max 0 (x - c' - b * r') := by
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  have har : 0 < a * r := mul_pos ha hr
  have hbM : 0 ≤ b * M' := mul_nonneg hb hM'
  have hbr : 0 ≤ b * r' := mul_nonneg hb hr'
  constructor
  · intro x hx
    obtain ⟨x1, x2⟩ := abs_le.1 hx
    rcases hs with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
    · have := mul_le_mul_of_nonneg_left h2 ha.le
      have := le_max_left 0 (x - a * X - a * r)
      linarith
    · have := mul_le_mul_of_nonneg_left h3 ha.le
      have := le_max_right 0 (x - a * X - a * r)
      linarith
  · intro x hx
    obtain ⟨x1, x2⟩ := abs_le.1 hx
    rcases hs with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
    · have := mul_le_mul_of_nonneg_left h3 ha.le
      have := le_max_right 0 (x - c' - b * r')
      linarith
    · have := mul_le_mul_of_nonneg_left h2 ha.le
      have := le_max_left 0 (x - c' - b * r')
      linarith

/-- Windows at the same scale. -/
lemma same_scale {a r Xs Xt Vs Vt : ℝ} (ha : 0 < a) (hr : 0 < r)
    (h1 : Xs < Xt → r ≤ Vt - Vs ∧ Vt - Vs + 3 * r ≤ Xt - Xs) (h2 : Xt < Xs → r ≤ Vs - Vt ∧ Vs - Vt + 3 * r ≤ Xs - Xt)
    (h3 : Xs = Xt → Vs = Vt) {x : ℝ} (hx : |x - a * Xt| ≤ a * r) :
    a * Vt ≤ a * Vs + max 0 (x - a * Xs - a * r) := by
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  have k1 := le_max_left 0 (x - a * Xs - a * r)
  have k2 := le_max_right 0 (x - a * Xs - a * r)
  have har : 0 < a * r := mul_pos ha hr
  rcases lt_trichotomy Xs Xt with h | h | h
  · have := mul_le_mul_of_nonneg_left (h1 h).2 ha.le
    linarith
  · rw [h3 h]; linarith
  · have := mul_le_mul_of_nonneg_left (h2 h).1 ha.le
    linarith

/-- **All cycles in one function.** -/
lemma exists_multi {μ : ℝ} {n : ℕ} (P : Fin n → ℝ × ℝ) (X V : Fin n → ℕ → ℝ) (r M : Fin n → ℝ)
    (hc : ∀ i, Cyc μ (P i) (X i) (V i) (r i) (M i)) :
    ∃ (h : ℝ → ℝ) (s e : ℝ), 0 < s ∧ 0 < e ∧ (∀ x y, x ≤ y → h x ≤ h y ∧ h y - h x ≤ y - x) ∧
      (∀ x, |x| ≤ e → h x = 0) ∧ ∀ (i : Fin n) t x, |x - s ^ (i : ℕ) * X i t| ≤ s ^ (i : ℕ) * r i → h x = s ^ (i : ℕ) * V i t := by
  have hr0 : ∀ i, 0 < r i := fun i => (hc i).1
  have hMb : ∀ i t, |X i t| ≤ M i ∧ |V i t| ≤ M i := fun i => (hc i).2.1
  have hM0 : ∀ i, 0 ≤ M i := fun i => (abs_nonneg _).trans (hMb i 0).1
  obtain ⟨ρ, hρ0, hρ⟩ := fin_pos Finset.univ r fun i _ => hr0 i
  obtain ⟨N, hN⟩ := fin_bdd Finset.univ fun i => 2 * M i + r i
  obtain ⟨D, hD⟩ : ∃ D, D = |N| + ρ + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨s, hs⟩ : ∃ s, s = ρ / D := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hD0, hD]; linarith [abs_nonneg N]
  have hsN : ∀ i j, s * (2 * M j + r j) ≤ r i := by
    intro i j
    have h1 : 2 * M j + r j ≤ D := by
      have := hN j (Finset.mem_univ j)
      simp only at this
      rw [hD]; linarith [le_abs_self N]
    have h2 : s * D = ρ := by rw [hs]; field_simp
    have := mul_le_mul_of_nonneg_left h1 hs0.le
    linarith [hρ i (Finset.mem_univ i)]
  have hp : ∀ k : ℕ, 0 < s ^ k := fun k => pow_pos hs0 k
  have hp1 : ∀ k : ℕ, s ^ k ≤ 1 := fun k => pow_le_one₀ hs0.le hs1
  -- separation of scales
  have hsep : ∀ (i j : Fin n) (k : ℕ), (i : ℕ) < k → s ^ k * (2 * M j + r j) ≤ s ^ (i : ℕ) * r i := by
    intro i j k hik
    have h1 : s ^ k ≤ s ^ (i : ℕ) * s := by rw [← pow_succ]; exact pow_le_pow_of_le_one hs0.le hs1 hik
    have h2 : 0 ≤ 2 * M j + r j := by linarith [hM0 j, hr0 j]
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    have h4 := mul_le_mul_of_nonneg_left (hsN i j) (hp i).le
    linarith
  have hscaled : ∀ (j : Fin n) (t : ℕ), |s ^ (j : ℕ) * X j t| ≤ s ^ (j : ℕ) * M j ∧ |s ^ (j : ℕ) * V j t| ≤ s ^ (j : ℕ) * M j := by
    intro j t
    rw [abs_mul, abs_mul, abs_of_pos (hp j)]
    exact ⟨mul_le_mul_of_nonneg_left (hMb j t).1 (hp j).le, mul_le_mul_of_nonneg_left (hMb j t).2 (hp j).le⟩
  -- the core
  obtain ⟨e, he0, he⟩ : ∃ e, 0 < e ∧ e = s ^ n * ρ := ⟨_, mul_pos (hp n) hρ0, rfl⟩
  have hcore : ∀ i : Fin n, s ^ n * (2 * 0 + ρ) ≤ s ^ (i : ℕ) * r i := by
    intro i
    have h1 : s ^ n ≤ s ^ (i : ℕ) := pow_le_pow_of_le_one hs0.le hs1 i.2.le
    have h2 := mul_le_mul h1 (hρ i (Finset.mem_univ i)) hρ0.le (hp i).le
    linarith
  let c : Option (Fin n × ℕ) → ℝ := fun o => match o with
    | none => 0
    | some p => s ^ (p.1 : ℕ) * X p.1 p.2
  let rr : Option (Fin n × ℕ) → ℝ := fun o => match o with
    | none => e
    | some p => s ^ (p.1 : ℕ) * r p.1
  let v : Option (Fin n × ℕ) → ℝ := fun o => match o with
    | none => 0
    | some p => s ^ (p.1 : ℕ) * V p.1 p.2
  have hv : ∀ o, -|N| ≤ v o := by
    rintro (_ | ⟨j, t⟩)
    · show -|N| ≤ 0
      linarith [abs_nonneg N]
    · show -|N| ≤ s ^ (j : ℕ) * V j t
      have h1 := (abs_le.1 (hscaled j t).2).1
      have h2 : s ^ (j : ℕ) * M j ≤ 1 * M j := mul_le_mul_of_nonneg_right (hp1 j) (hM0 j)
      have h3 := hN j (Finset.mem_univ j)
      simp only at h3
      linarith [le_abs_self N, hM0 j, hr0 j]
  have hcompat : ∀ i j x, |x - c j| ≤ rr j → v j ≤ v i + max 0 (x - c i - rr i) := by
    rintro (_ | ⟨i, a⟩) (_ | ⟨j, b⟩) x hx
    · show (0 : ℝ) ≤ 0 + max 0 _
      linarith [le_max_left 0 (x - 0 - e)]
    · have := (coarse_fine (a := s ^ (j : ℕ)) (b := s ^ n) (M' := 0) (r' := ρ) (c' := 0) (v' := 0) (hp j) (hp n).le (hr0 j) hρ0.le
        le_rfl (hcore j) (by simp) (by simp) ((hc j).2.2.2.2.2 b)).2 x hx
      rw [← he] at this
      exact this
    · have := (coarse_fine (a := s ^ (i : ℕ)) (b := s ^ n) (M' := 0) (r' := ρ) (c' := 0) (v' := 0) (hp i) (hp n).le (hr0 i) hρ0.le
        le_rfl (hcore i) (by simp) (by simp) ((hc i).2.2.2.2.2 a)).1 x (by rw [← he]; exact hx)
      exact this
    · rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
      · exact (coarse_fine (hp i) (hp j).le (hr0 i) (hr0 j).le (hM0 j) (hsep i j j h) (hscaled j b).1 (hscaled j b).2
          ((hc i).2.2.2.2.2 a)).1 x hx
      · have hij : i = j := Fin.ext h
        subst hij
        exact same_scale (hp i) (hr0 i) ((hc i).2.2.2.1 a b) ((hc i).2.2.2.1 b a) ((hc i).2.2.2.2.1 a b) hx
      · exact (coarse_fine (hp j) (hp i).le (hr0 j) (hr0 i).le (hM0 i) (hsep j i i h) (hscaled i a).1 (hscaled i a).2
          ((hc j).2.2.2.2.2 b)).2 x hx
  obtain ⟨h, h1, h2⟩ := exists_windows c rr v hv hcompat
  refine ⟨h, s, e, hs0, he0, h2, fun x hx => ?_, fun i t x hx => h1 (some (i, t)) x hx⟩
  exact h1 none x (by show |x - 0| ≤ e; rwa [sub_zero])

end Tuning
