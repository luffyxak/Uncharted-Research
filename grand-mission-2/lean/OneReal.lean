import OneStable

/-! Settings with a slow real root for the curvature `μ`: an open set of slow starts, for every admissible function. -/

namespace Tuning

lemma real_case {μ β γ R S ρ e : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hsum : R + S = 1 + β - γ * μ) (hprod : R * S = β) (hS : |S| < 1) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hR : ρ ≤ |R|) {h : ℝ → ℝ} (hmono : ∀ x y, x ≤ y → h x ≤ h y) (he : 0 < e) (hcore : ∀ x, |x| ≤ e → h x = 0) :
    ∃ a b η : ℝ, 0 < η ∧ ∀ x₀ x₁, |x₀ - a| < η → |x₁ - b| < η → ∃ c > 0, ∀ t : ℕ,
      c * ρ ^ t ≤ |hb (fun x => μ * x + (1 - μ) * h x) β γ x₀ x₁ t| + |hb (fun x => μ * x + (1 - μ) * h x) β γ x₀ x₁ (t + 1)| := by
  have h00 : h 0 = 0 := hcore 0 (by rw [abs_zero]; exact he.le)
  have hpos : ∀ x, 0 ≤ x → 0 ≤ h x := fun x hx => by rw [← h00]; exact hmono _ _ hx
  have hneg : ∀ x, x ≤ 0 → h x ≤ 0 := fun x hx => by rw [← h00]; exact hmono _ _ hx
  obtain ⟨S1, S2⟩ := abs_lt.1 hS
  have hρt : ∀ t : ℕ, ρ ^ t ≤ 1 := fun t => pow_le_one₀ hρ0.le hρ1
  have hfac : (1 - R) * (1 - S) = γ * μ := by linear_combination -hsum + hprod
  -- the recursion in factored form
  have hrec : ∀ x₀ x₁ (t : ℕ), hb (fun x => μ * x + (1 - μ) * h x) β γ x₀ x₁ (t + 2)
      = (R + S) * hb (fun x => μ * x + (1 - μ) * h x) β γ x₀ x₁ (t + 1) - R * S * hb (fun x => μ * x + (1 - μ) * h x) β γ x₀ x₁ t
        - γ * (1 - μ) * h (hb (fun x => μ * x + (1 - μ) * h x) β γ x₀ x₁ (t + 1)) := by
    intro x₀ x₁ t
    have e1 : hb (fun x => μ * x + (1 - μ) * h x) β γ x₀ x₁ (t + 2)
      = hb (fun x => μ * x + (1 - μ) * h x) β γ x₀ x₁ (t + 1) + β * (hb (fun x => μ * x + (1 - μ) * h x) β γ x₀ x₁ (t + 1)
        - hb (fun x => μ * x + (1 - μ) * h x) β γ x₀ x₁ t) - γ * (μ * hb (fun x => μ * x + (1 - μ) * h x) β γ x₀ x₁ (t + 1)
          + (1 - μ) * h (hb (fun x => μ * x + (1 - μ) * h x) β γ x₀ x₁ (t + 1))) := rfl
    rw [e1, hsum, hprod]; ring
  rcases lt_or_ge |R| 1 with hR1 | hR1
  · -- a stable core
    obtain ⟨m, hm⟩ : ∃ m, m = max |R| |S| := ⟨_, rfl⟩
    have hm1 : m < 1 := by rw [hm]; exact max_lt hR1 hS
    have hm0 : 0 < m := by rw [hm]; exact lt_of_lt_of_le (lt_of_lt_of_le hρ0 hR) (le_max_left _ _)
    obtain ⟨C, hC⟩ : ∃ C, C = 2 / (1 - m) ^ 2 := ⟨_, rfl⟩
    have h1m : 0 < 1 - m := by linarith
    have hC0 : 0 < C := by rw [hC]; positivity
    obtain ⟨η, hη⟩ : ∃ η, η = e / (4 * C) := ⟨_, rfl⟩
    have hη0 : 0 < η := by rw [hη]; positivity
    have hηC : C * (4 * η) = e := by rw [hη]; field_simp; ring
    refine ⟨0, 2 * η, η / 2, by positivity, fun x₀ x₁ hx₀ hx₁ => ?_⟩
    rw [sub_zero] at hx₀
    obtain ⟨a1, a2⟩ := abs_lt.1 hx₀
    obtain ⟨b1, b2⟩ := abs_lt.1 hx₁
    obtain ⟨x, hx⟩ : ∃ x, x = hb (fun x => μ * x + (1 - μ) * h x) β γ x₀ x₁ := ⟨_, rfl⟩
    have hx0 : x 0 = x₀ := by rw [hx]; rfl
    have hx1 : x 1 = x₁ := by rw [hx]; rfl
    have hxr := hrec x₀ x₁
    rw [← hx] at hxr ⊢
    -- the linear model
    obtain ⟨y, hy0, hy1, hyr⟩ : ∃ y : ℕ → ℝ, y 0 = x₀ ∧ y 1 = x₁ ∧ ∀ t, y (t + 2) = (R + S) * y (t + 1) - R * S * y t := by
      let G : ℕ → ℝ × ℝ := fun t => Nat.rec (x₀, x₁) (fun _ q => (q.2, (R + S) * q.2 - R * S * q.1)) t
      exact ⟨fun t => (G t).1, rfl, rfl, fun t => rfl⟩
    have hyb : ∀ t, |y t| ≤ e := by
      intro t
      have := two_root_growth_roots (e := fun t => ((y t : ℝ) : ℂ)) (f := fun _ => 0) (A := R + S) (B := R * S) (a := m) (ρ := 1) (F := 0)
        (r := (R : ℂ)) (s := (S : ℂ)) hm0 hm1 le_rfl (by push_cast; ring) (by push_cast; ring)
        (by rw [Complex.norm_real, Real.norm_eq_abs, hm]; exact le_max_left _ _)
        (by rw [Complex.norm_real, Real.norm_eq_abs, hm]; exact le_max_right _ _) le_rfl
        (fun t => by simp only [hyr, smul_eq_mul, add_zero]; push_cast; ring) (fun t => by simp) t
      simp only at this
      rw [Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, hy0, hy1,
        one_pow, mul_one, add_zero, ← hC] at this
      refine this.trans ?_
      rw [← hηC]
      apply mul_le_mul_of_nonneg_left _ hC0.le
      have : |x₁| ≤ 5 / 2 * η := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    have hxy : ∀ t, x t = y t ∧ x (t + 1) = y (t + 1) := by
      intro t
      induction t with
      | zero => exact ⟨by rw [hx0, hy0], by rw [zero_add, hx1, hy1]⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [show n + 1 + 1 = n + 2 from rfl, hxr, hyr, ih.1, ih.2, hcore _ (hyb (n + 1))]; ring
    have hL : ∀ t, y (t + 1) - S * y t = R ^ t * (x₁ - S * x₀) := by
      intro t
      induction t with
      | zero => rw [zero_add, hy0, hy1]; ring
      | succ n ih =>
        rw [show n + 1 + 1 = n + 2 from rfl, hyr, pow_succ]
        linear_combination R * ih
    have hSx : S * x₀ ≤ η / 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have := mul_le_mul hS.le hx₀.le (abs_nonneg _) zero_le_one
      linarith
    refine ⟨η, hη0, fun t => ?_⟩
    rw [(hxy t).1, (hxy t).2]
    have h1 := congrArg abs (hL t)
    rw [abs_mul, abs_pow, abs_of_pos (by linarith : 0 < x₁ - S * x₀)] at h1
    have h2 : |y (t + 1) - S * y t| ≤ |y (t + 1)| + 1 * |y t| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_right hS.le (abs_nonneg (y t))
      linarith
    have h3 : ρ ^ t * η ≤ |R| ^ t * (x₁ - S * x₀) :=
      mul_le_mul (pow_le_pow_left₀ hρ0.le hR t) (by linarith) hη0.le (by positivity)
    linarith
  · rcases le_or_lt 0 R with hR0 | hR0
    · -- a real root at least one: the iterates run away monotonically
      rw [abs_of_nonneg hR0] at hR1
      have hγ : γ ≤ 0 := by
        have h1 : (1 - R) * (1 - S) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        rw [hfac] at h1
        exact nonpos_of_mul_nonpos_left h1 hμ0
      obtain ⟨η, hη⟩ : ∃ η, η = (1 - |S|) / 4 := ⟨_, rfl⟩
      have hη0 : 0 < η := by rw [hη]; linarith
      refine ⟨1, 1, η, hη0, fun x₀ x₁ hx₀ hx₁ => ?_⟩
      obtain ⟨a1, a2⟩ := abs_lt.1 hx₀
      obtain ⟨b1, b2⟩ := abs_lt.1 hx₁
      obtain ⟨x, hx⟩ : ∃ x, x = hb (fun x => μ * x + (1 - μ) * h x) β γ x₀ x₁ := ⟨_, rfl⟩
      have hx0 : x 0 = x₀ := by rw [hx]; rfl
      have hx1 : x 1 = x₁ := by rw [hx]; rfl
      have hxr := hrec x₀ x₁
      rw [← hx] at hxr ⊢
      have hS0 := abs_nonneg S
      have hL0 : η ≤ x₁ - S * x₀ := by
        have h1 : S * x₀ ≤ |S| * (1 + η) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hS0
        have h2 : |S| * η ≤ 1 * η := mul_le_mul_of_nonneg_right hS.le hη0.le
        linarith
      have inv : ∀ t, 0 < x t ∧ 0 < x (t + 1) ∧ η ≤ x (t + 1) - S * x t := by
        intro t
        induction t with
        | zero => rw [zero_add, hx0, hx1]; exact ⟨by linarith, by linarith, hL0⟩
        | succ n ih =>
          obtain ⟨i1, i2, i3⟩ := ih
          rw [show n + 1 + 1 = n + 2 from rfl]
          have k1 : 0 ≤ -γ * (1 - μ) * h (x (n + 1)) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (hpos _ i2.le)
          have k2 : 1 * (x (n + 1) - S * x n) ≤ R * (x (n + 1) - S * x n) := mul_le_mul_of_nonneg_right hR1 (by linarith)
          have k3 : x (n + 1) - S * x n ≤ x (n + 2) - S * x (n + 1) := by rw [hxr]; linarith
          refine ⟨i2, ?_, i3.trans k3⟩
          rcases le_or_lt 0 S with h | h
          · have := mul_nonneg h i2.le
            linarith
          · have q1 : 0 < (1 + S) * x (n + 1) := mul_pos (by linarith) i2
            have q2 : 0 < -S * x n := mul_pos (by linarith) i1
            linarith
      refine ⟨η, hη0, fun t => ?_⟩
      obtain ⟨i1, i2, i3⟩ := inv t
      have h2 : -S * x t ≤ 1 * x t := mul_le_mul_of_nonneg_right (by linarith) i1.le
      have h3 : η * ρ ^ t ≤ η * 1 := mul_le_mul_of_nonneg_left (hρt t) hη0.le
      rw [abs_of_pos i1, abs_of_pos i2]
      linarith
    · -- a real root at most minus one: the iterates alternate and do not shrink
      rw [abs_of_neg hR0] at hR1
      have hγ : 0 ≤ γ := by
        have h1 : 0 < (1 - R) * (1 - S) := mul_pos (by linarith) (by linarith)
        rw [hfac] at h1
        exact ((mul_pos_iff_of_pos_right hμ0).1 h1).le
      refine ⟨-1, 2, 1 / 4, by norm_num, fun x₀ x₁ hx₀ hx₁ => ?_⟩
      obtain ⟨a1, a2⟩ := abs_lt.1 hx₀
      obtain ⟨b1, b2⟩ := abs_lt.1 hx₁
      obtain ⟨x, hx⟩ : ∃ x, x = hb (fun x => μ * x + (1 - μ) * h x) β γ x₀ x₁ := ⟨_, rfl⟩
      have hx0 : x 0 = x₀ := by rw [hx]; rfl
      have hx1 : x 1 = x₁ := by rw [hx]; rfl
      have hxr := hrec x₀ x₁
      rw [← hx] at hxr ⊢
      have hL0 : 1 / 2 ≤ x₁ - S * x₀ := by
        have h1 : S * x₀ ≤ 1 * (5 / 4) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul hS.le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) zero_le_one
        linarith
      have inv : ∀ t, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ε * x t < 0 ∧ 0 < ε * x (t + 1) ∧ 1 / 2 ≤ ε * (x (t + 1) - S * x t) := by
        intro t
        induction t with
        | zero => refine ⟨1, Or.inl rfl, ?_⟩; rw [zero_add, hx0, hx1]; exact ⟨by linarith, by linarith, by linarith⟩
        | succ n ih =>
          obtain ⟨ε, hε, i1, i2, i3⟩ := ih
          rw [show n + 1 + 1 = n + 2 from rfl]
          have hεh : 0 ≤ ε * h (x (n + 1)) := by
            rcases hε with rfl | rfl
            · rw [one_mul] at i2 ⊢; exact hpos _ i2.le
            · have := hneg (x (n + 1)) (by linarith); linarith
          have k1 : 0 ≤ γ * (1 - μ) * (ε * h (x (n + 1))) := mul_nonneg (mul_nonneg hγ (by linarith)) hεh
          have k2 : 1 * (ε * (x (n + 1) - S * x n)) ≤ -R * (ε * (x (n + 1) - S * x n)) := mul_le_mul_of_nonneg_right hR1 (by linarith)
          have k3 : ε * (x (n + 1) - S * x n) ≤ -ε * (x (n + 2) - S * x (n + 1)) := by rw [hxr]; linarith
          refine ⟨-ε, ?_, by linarith, ?_, i3.trans k3⟩
          · rcases hε with rfl | rfl
            · right; rfl
            · left; norm_num
          · rcases le_or_lt S 0 with h | h
            · have := mul_nonneg (by linarith : 0 ≤ -S) i2.le
              linarith
            · have q1 : 0 < (1 - S) * (ε * x (n + 1)) := mul_pos (by linarith) i2
              have q2 : 0 < S * -(ε * x n) := mul_pos h (by linarith)
              linarith
      refine ⟨1 / 2, by norm_num, fun t => ?_⟩
      obtain ⟨ε, hε, i1, i2, i3⟩ := inv t
      have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
      have h1 : ε * (x (t + 1) - S * x t) ≤ |x (t + 1)| + 1 * |x t| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hε1, one_mul]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_right hS.le (abs_nonneg (x t))
        linarith
      have h3 := hρt t
      linarith

end Tuning
