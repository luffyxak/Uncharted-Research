import OneMeasure
import OneMulti
import OneReal
import SharpFinal

/-! **Dimension one.** A single smooth, strongly convex function of one real variable on which no fixed heavy-ball setting
is faster than `1 - 17/κ`. -/

namespace Tuning
open MeasureTheory Filter Topology

lemma real_roots_pos {A B a : ℝ} (ha : 0 < a) (hB : |B| ≤ a ^ 2) (h : a ^ 2 - A * a + B < 0) :
    ∃ R S : ℝ, R + S = A ∧ R * S = B ∧ a ≤ |R| ∧ |S| ≤ a := by
  have hlt : (2 * a - A) ^ 2 < A ^ 2 - 4 * B := by linarith
  have hD : 0 ≤ A ^ 2 - 4 * B := (sq_nonneg _).trans hlt.le
  have h1 : 2 * a - A < √(A ^ 2 - 4 * B) := by
    have := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    rw [Real.sqrt_sq_eq_abs] at this
    exact (le_abs_self _).trans_lt this
  have hsq := Real.mul_self_sqrt hD
  obtain ⟨u, hu⟩ : ∃ u, u = √(A ^ 2 - 4 * B) := ⟨_, rfl⟩
  rw [← hu] at h1 hsq
  have hR : a < (A + u) / 2 := by linarith
  have hprod : (A + u) / 2 * ((A - u) / 2) = B := by linear_combination -hsq / 4
  refine ⟨(A + u) / 2, (A - u) / 2, by ring, hprod, hR.le.trans (le_abs_self _), ?_⟩
  have h2 : |(A + u) / 2| * |(A - u) / 2| ≤ a * a := by rw [← abs_mul, hprod]; linarith
  have h3 := mul_le_mul_of_nonneg_right (hR.le.trans (le_abs_self _)) (abs_nonneg ((A - u) / 2))
  exact le_of_mul_le_mul_left (h3.trans h2) ha

lemma real_roots_slow {A B a : ℝ} (ha : 0 < a) (hB : |B| ≤ a ^ 2) (h : a ^ 2 - A * a + B < 0 ∨ a ^ 2 + A * a + B < 0) :
    ∃ R S : ℝ, R + S = A ∧ R * S = B ∧ a ≤ |R| ∧ |S| ≤ a := by
  rcases h with h | h
  · exact real_roots_pos ha hB h
  · obtain ⟨R, S, h1, h2, h3, h4⟩ := real_roots_pos (A := -A) ha hB (by linarith)
    exact ⟨-R, -S, by linarith, by linarith, by rwa [abs_neg], by rwa [abs_neg]⟩

lemma isOpen_box (a b η : ℝ) : IsOpen {p : ℝ × ℝ | |p.1 - a| < η ∧ |p.2 - b| < η} := by
  have o1 : IsOpen {p : ℝ × ℝ | |p.1 - a| < η} := isOpen_lt (by fun_prop) (by fun_prop)
  have o2 : IsOpen {p : ℝ × ℝ | |p.2 - b| < η} := isOpen_lt (by fun_prop) (by fun_prop)
  exact o1.inter o2

/-- A small square of starts has positive area. -/
lemma square_pos {S : Set (ℝ × ℝ)} {a b η : ℝ} (hη : 0 < η) (h : ∀ x y, |x - a| < η → |y - b| < η → (x, y) ∈ S) :
    0 < volume S := by
  have ho := isOpen_box a b η
  have hne : {p : ℝ × ℝ | |p.1 - a| < η ∧ |p.2 - b| < η}.Nonempty := ⟨(a, b), by simp [hη]⟩
  exact (ho.measure_pos volume hne).trans_le (measure_mono fun p hp => h p.1 p.2 hp.1 hp.2)

/-- **One dimension.** For every condition number `κ = 1/μ ≥ 1000` there is one function `f` of one real variable, with
derivative `g` whose slopes lie between `μ` and `1` and minimiser `0`, such that for every step size `γ` and momentum `β` the heavy-ball
iterates are slower than every `C q^t` with `q < 1 - 17 μ`, for a set of starting pairs `(x₀, x₁)` of positive area. -/
theorem one_dimension {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) :
    ∃ f g : ℝ → ℝ, (∀ x, HasDerivAt f (g x) x) ∧ (∀ x y, x ≤ y → μ * (y - x) ≤ g y - g x ∧ g y - g x ≤ y - x) ∧ g 0 = 0 ∧
      ∀ β γ : ℝ, 0 < volume {p : ℝ × ℝ | ∀ C q : ℝ, 0 < q → q < 1 - 17 * μ → ∃ t, C * q ^ t < |hb g β γ p.1 p.2 t|} := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1 - 17 * μ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  -- cycles and stability radii for every setting in the bad region
  have key : ∀ p : regC μ, ∃ D : (ℕ → ℝ) × (ℕ → ℝ) × ℝ × ℝ, Cyc μ p.1 D.1 D.2.1 D.2.2.1 D.2.2.2 := fun p => by
    obtain ⟨X, V, r, M, h⟩ := regC_cyc h0 h1 p.2
    exact ⟨(X, V, r, M), h⟩
  choose D hD using key
  have key2 := fun p : regC μ => cyc_stable h0 h1 (hD p)
  choose δ hδ0 hδ using key2
  obtain ⟨T, hT⟩ := (regC_compact h0 h1).elim_nhds_subcover'
    (fun p hp => {q : ℝ × ℝ | |q.1 - p.1| < δ ⟨p, hp⟩ ∧ |q.2 - p.2| < δ ⟨p, hp⟩}) (fun p hp => by
      exact (isOpen_box p.1 p.2 (δ ⟨p, hp⟩)).mem_nhds (by simp [hδ0]))
  let e := T.equivFin
  let P : Fin T.card → regC μ := fun i => (e.symm i).1
  obtain ⟨h, s, η, hs0, hη0, hmono, hcore, hwin⟩ := exists_multi (fun i => (P i).1) (fun i => (D (P i)).1) (fun i => (D (P i)).2.1)
    (fun i => (D (P i)).2.2.1) (fun i => (D (P i)).2.2.2) (fun i => hD (P i))
  obtain ⟨f, hf⟩ := exists_primitive hmono μ
  have hh0 : h 0 = 0 := hcore 0 (by rw [abs_zero]; exact hη0.le)
  refine ⟨f, fun x => μ * x + (1 - μ) * h x, hf, fun x y hxy => ?_, by simp only [hh0]; ring, fun β γ => ?_⟩
  · obtain ⟨m1, m2⟩ := hmono x y hxy
    have k1 : 0 ≤ (1 - μ) * (h y - h x) := mul_nonneg (by linarith) (by linarith)
    have k2 := mul_le_mul_of_nonneg_left m2 (by linarith : 0 ≤ 1 - μ)
    constructor
    · show μ * (y - x) ≤ μ * y + (1 - μ) * h y - (μ * x + (1 - μ) * h x)
      linarith
    · show μ * y + (1 - μ) * h y - (μ * x + (1 - μ) * h x) ≤ y - x
      linarith
  rw [← hρ]
  by_cases hreg : (β, γ) ∈ regC μ
  · -- a stable cycle
    obtain ⟨p, hpT, hpU⟩ : ∃ p ∈ T, |β - p.1.1| < δ p ∧ |γ - p.1.2| < δ p := by
      have := hT hreg
      simp only [Set.mem_iUnion] at this
      obtain ⟨p, hp, hq⟩ := this
      exact ⟨p, hp, hq⟩
    obtain ⟨i, hi⟩ : ∃ i, P i = p := ⟨e ⟨p, hpT⟩, by simp [P]⟩
    have hw := hwin i
    simp only [hi] at hw
    obtain ⟨w, hwd⟩ : ∃ w, w = s ^ (i : ℕ) := ⟨_, rfl⟩
    have hw0 : 0 < w := by rw [hwd]; exact pow_pos hs0 _
    rw [← hwd] at hw
    obtain ⟨hr, -, -, -, -, hsign⟩ := hD p
    have hst := hδ p (β, γ) hreg hpU.1 hpU.2 (fun x => w⁻¹ * (μ * (w * x) + (1 - μ) * h (w * x))) (fun t x hx => by
      have : |w * x - w * (D p).1 t| ≤ w * (D p).2.2.1 := by
        rw [← mul_sub, abs_mul, abs_of_pos hw0]; exact mul_le_mul_of_nonneg_left hx hw0.le
      simp only [hw t _ this]
      field_simp
      ring)
    refine square_pos (a := w * (D p).1 0) (b := w * (D p).1 1) (mul_pos hw0 (hδ0 p)) fun x y hx hy => ?_
    intro C q hq0 hq
    have hsc : ∀ z c, |z - w * c| < w * δ p → |w⁻¹ * z - c| < δ p := by
      intro z c hz
      have e1 : z - w * c = w * (w⁻¹ * z - c) := by field_simp
      rw [e1, abs_mul, abs_of_pos hw0] at hz
      exact lt_of_mul_lt_mul_left hz hw0.le
    have horb := hst (w⁻¹ * x) (w⁻¹ * y) (hsc _ _ hx) (hsc _ _ hy)
    have hsame : ∀ t, hb (fun x => μ * x + (1 - μ) * h x) β γ x y t
        = w * hb (fun x => w⁻¹ * (μ * (w * x) + (1 - μ) * h (w * x))) β γ (w⁻¹ * x) (w⁻¹ * y) t := by
      intro t
      have e1 := hb_scale (E := ℝ) hw0.ne' (fun x => w⁻¹ * (μ * (w * x) + (1 - μ) * h (w * x))) β γ (w⁻¹ * x) (w⁻¹ * y) t
      simp only [smul_eq_mul] at e1
      rw [← e1]
      have e2 : (fun x => w * (w⁻¹ * (μ * (w * (w⁻¹ * x)) + (1 - μ) * h (w * (w⁻¹ * x))))) = fun x => μ * x + (1 - μ) * h x := by
        funext x
        rw [mul_inv_cancel_left₀ hw0.ne', mul_inv_cancel_left₀ hw0.ne']
      rw [e2, mul_inv_cancel_left₀ hw0.ne', mul_inv_cancel_left₀ hw0.ne']
    obtain ⟨t, -, ht⟩ := exists_beat hq0 hq (mul_pos hw0 hr) C
    refine ⟨t, ht.trans_le ?_⟩
    show _ ≤ |hb (fun x => μ * x + (1 - μ) * h x) β γ x y t|
    rw [hsame, abs_mul, abs_of_pos hw0]
    have h2 : (D p).2.2.1 ≤ |hb (fun x => w⁻¹ * (μ * (w * x) + (1 - μ) * h (w * x))) β γ (w⁻¹ * x) (w⁻¹ * y) t| := by
      obtain ⟨a1, a2⟩ := abs_le.1 (horb t)
      simp only at a1 a2
      rcases hsign t with ⟨-, b1, b2⟩ | ⟨-, b1, b2⟩
      · refine le_trans ?_ (le_abs_self _); linarith
      · refine le_trans ?_ (neg_abs_le _ |> neg_le.1 |> le_trans (le_refl _)); linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hw0.le
    have h4 : w * (D p).2.2.1 * ρ ^ t ≤ w * (D p).2.2.1 * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0.le hρ1.le) (mul_pos hw0 hr).le
    linarith
  rcases lt_or_ge (ρ ^ 2) |β| with hβ | hβ
  · -- large momentum
    have hhm : Monotone h := fun x y hxy => (hmono x y hxy).1
    exact slow_pos_of_large (by have := hhm.measurable; fun_prop) hρ0 hβ γ
  · -- a real root
    have hroot : ρ ^ 2 - (1 + β - γ * μ) * ρ + β < 0 ∨ ρ ^ 2 + (1 + β - γ * μ) * ρ + β < 0 := by
      refine Classical.by_contradiction fun hcon => ?_
      rw [not_or, not_lt, not_lt] at hcon
      apply hreg
      rw [hρ] at hβ hcon
      exact ⟨hβ, hcon.1, hcon.2⟩
    obtain ⟨R, S, hsum, hprod, hR, hS⟩ := real_roots_slow hρ0 hβ hroot
    obtain ⟨a, b, δ', hδ', hslow⟩ := real_case h0 (by linarith) hsum hprod (hS.trans_lt hρ1) hρ0 hρ1.le hR (fun x y hxy => (hmono x y hxy).1) hη0 hcore
    refine square_pos (a := a) (b := b) hδ' fun x y hx hy => ?_
    intro C q hq0 hq
    obtain ⟨c, hc0, hc⟩ := hslow x y hx hy
    refine Classical.by_contradiction fun hcon => ?_
    simp only [not_exists, not_lt] at hcon
    obtain ⟨t, -, ht⟩ := exists_beat hq0 hq hc0 (2 * |C|)
    have k0 := hc t
    have k1 := hcon t
    have k2 := hcon (t + 1)
    have hq1 : q ≤ 1 := (hq.trans hρ1).le
    have hqt : 0 ≤ q ^ t := by positivity
    have k3 : C * q ^ t ≤ |C| * q ^ t := mul_le_mul_of_nonneg_right (le_abs_self C) hqt
    have k4 : C * q ^ (t + 1) ≤ |C| * q ^ t := by
      have j1 : C * q ^ (t + 1) ≤ |C| * q ^ (t + 1) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      have j2 : q ^ (t + 1) ≤ q ^ t := pow_le_pow_of_le_one hq0.le hq1 (Nat.le_succ t)
      exact j1.trans (mul_le_mul_of_nonneg_left j2 (abs_nonneg C))
    linarith

end Tuning

#print axioms Tuning.one_dimension
