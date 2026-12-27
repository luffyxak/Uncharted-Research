import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Heavy ball: definition, and the two quadratic pieces that defeat every setting outside the resonant region. -/

namespace Tuning

/-- Heavy ball with step `γ` and momentum `β`:
`x (t+2) = x (t+1) + β (x (t+1) - x t) - γ g (x (t+1))`. -/
def hb {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) (β γ : ℝ) (x₀ x₁ : E) : ℕ → E
  | 0 => x₀
  | 1 => x₁
  | (t + 2) => hb g β γ x₀ x₁ (t + 1) + β • (hb g β γ x₀ x₁ (t + 1) - hb g β γ x₀ x₁ t)
      - γ • g (hb g β γ x₀ x₁ (t + 1))

/-- A faster geometric sequence is not bounded by a slower one. -/
lemma not_geo {a c q ρ : ℝ} (ha : 0 < a) (hq : 0 < q) (hqρ : q < ρ) :
    ∃ t : ℕ, c * q ^ t < ρ ^ t * a := by
  have h1 : 1 < ρ / q := (one_lt_div hq).2 hqρ
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (c / a) h1
  refine ⟨t, ?_⟩
  have hqt : 0 < q ^ t := pow_pos hq t
  rw [div_pow, div_lt_div_iff₀ ha hqt] at ht
  exact ht

/-- A linear two-term recursion with real roots `r, s`, `|r| > q`, is not `O(q^t)`. -/
lemma real_root_slow {r s q : ℝ} {u : ℕ → ℂ}
    (hu : ∀ t, u (t + 2) = ((r + s : ℝ) : ℂ) * u (t + 1) - ((r * s : ℝ) : ℂ) * u t)
    {k : ℝ} (hk : q < k) (h01 : k * ‖u 0‖ ≤ ‖u 1‖) (hne : u 1 ≠ 0) (hq0 : 0 < q) (hqr : q < |r|) (C : ℝ) :
    ∃ t, C * q ^ t < ‖u t‖ := by
  by_contra hcon
  push_neg at hcon
  by_cases hv : u 1 - (s : ℂ) * u 0 = 0
  · have h1 : u 1 = (s : ℂ) * u 0 := by linear_combination hv
    have hall : ∀ t, u t = (s : ℂ) ^ t * u 0 ∧ u (t + 1) = (s : ℂ) ^ (t + 1) * u 0 := by
      intro t
      induction t with
      | zero => exact ⟨by simp, by simpa using h1⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [show n + 1 + 1 = n + 2 from rfl, hu n, ih.1, ih.2]
        push_cast; ring
    have hu0 : 0 < ‖u 0‖ := by
      rw [norm_pos_iff]; intro h0; exact hne (by rw [h1, h0, mul_zero])
    have hs : k ≤ |s| := by
      have : ‖u 1‖ = |s| * ‖u 0‖ := by rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [this] at h01
      exact le_of_mul_le_mul_right h01 hu0
    obtain ⟨t, ht⟩ := not_geo (c := C) hu0 hq0 (by linarith : q < |s|)
    have h2 := hcon t
    rw [(hall t).1, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at h2
    linarith
  · have hall : ∀ t, u (t + 1) - (s : ℂ) * u t = (r : ℂ) ^ t * (u 1 - (s : ℂ) * u 0) := by
      intro t
      induction t with
      | zero => simp
      | succ n ih =>
        rw [show n + 1 + 1 = n + 2 from rfl, hu n, pow_succ]
        push_cast
        linear_combination (r : ℂ) * ih
    have hv0 : 0 < ‖u 1 - (s : ℂ) * u 0‖ := norm_pos_iff.2 hv
    obtain ⟨t, ht⟩ := not_geo (c := C * q + |s| * C) hv0 hq0 hqr
    have h2 : ‖u (t + 1) - (s : ℂ) * u t‖ ≤ C * q ^ (t + 1) + |s| * (C * q ^ t) := by
      refine (norm_sub_le _ _).trans (add_le_add (hcon _) ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hcon t) (abs_nonneg s)
    rw [hall t, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at h2
    rw [pow_succ] at h2
    nlinarith

/-- If the product of the roots exceeds `q²` in absolute value, the recursion is not `O(q^t)`. -/
lemma big_product_slow {a b q : ℝ} {u : ℕ → ℂ}
    (hu : ∀ t, u (t + 2) = (a : ℂ) * u (t + 1) - (b : ℂ) * u t)
    {k : ℝ} (hk : q < k) (h01 : k * ‖u 0‖ ≤ ‖u 1‖) (hne : u 1 ≠ 0) (hq0 : 0 < q) (hqb : q ^ 2 < |b|) (C : ℝ) :
    ∃ t, C * q ^ t < ‖u t‖ := by
  by_contra hcon
  push_neg at hcon
  set V : ℕ → ℂ := fun t => u (t + 1) ^ 2 - a * u (t + 1) * u t + b * u t ^ 2 with hV
  have hall : ∀ t, V t = (b : ℂ) ^ t * V 0 := by
    intro t
    induction t with
    | zero => simp
    | succ n ih =>
      have : V (n + 1) = b * V n := by
        simp only [hV]
        rw [show n + 1 + 1 = n + 2 from rfl, hu n]; ring
      rw [this, ih, pow_succ]; ring
  by_cases hv : V 0 = 0
  · have hu0 : u 0 ≠ 0 := by
      intro h0
      apply hne
      simp only [hV, h0] at hv
      simpa using hv
    set ρ : ℂ := u 1 / u 0 with hρ
    have h1 : u 1 = ρ * u 0 := by rw [hρ, div_mul_cancel₀ _ hu0]
    have hq : ρ ^ 2 = a * ρ - b := by
      have h3 : (ρ ^ 2 - a * ρ + b) * u 0 ^ 2 = 0 := by
        have : V 0 = (ρ ^ 2 - a * ρ + b) * u 0 ^ 2 := by
          simp only [hV, zero_add, h1]; ring
        rw [← this, hv]
      rcases mul_eq_zero.1 h3 with h | h
      · linear_combination h
      · exact absurd (pow_eq_zero_iff (two_ne_zero)|>.1 h) hu0
    have hallu : ∀ t, u t = ρ ^ t * u 0 ∧ u (t + 1) = ρ ^ (t + 1) * u 0 := by
      intro t
      induction t with
      | zero => exact ⟨by simp, by simpa using h1⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [show n + 1 + 1 = n + 2 from rfl, hu n, ih.1, ih.2]
        have : ρ ^ (n + 2) = ρ ^ n * (a * ρ - b) := by rw [pow_add, hq]
        rw [this]; ring
    have hu0' : 0 < ‖u 0‖ := norm_pos_iff.2 hu0
    have hs : k ≤ ‖ρ‖ := by
      rw [h1, norm_mul] at h01
      exact le_of_mul_le_mul_right h01 hu0'
    obtain ⟨t, ht⟩ := not_geo (c := C) hu0' hq0 (by linarith : q < ‖ρ‖)
    have h2 := hcon t
    rw [(hallu t).1, norm_mul, norm_pow] at h2
    linarith
  · have hv0 : 0 < ‖V 0‖ := norm_pos_iff.2 hv
    have hq2 : q ^ 2 < |b| := hqb
    have hC : 0 ≤ C := by
      have := (norm_nonneg _).trans (hcon 0); simpa using this
    obtain ⟨t, ht⟩ := not_geo (c := C ^ 2 * (q ^ 2 + |a| * q + |b|)) hv0 (by positivity) hq2
    have e1 := hcon (t + 1)
    have e0 := hcon t
    have h2 : ‖V t‖ ≤ (C * q ^ (t + 1)) ^ 2 + |a| * (C * q ^ (t + 1)) * (C * q ^ t)
        + |b| * (C * q ^ t) ^ 2 := by
      simp only [hV]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) e1 2
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hz : 0 ≤ C * q ^ (t + 1) := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left e1 (abs_nonneg _)) e0 (norm_nonneg _)
          (by positivity)
      · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) e0 2) (abs_nonneg _)
    rw [hall t, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at h2
    have h3 : (C * q ^ (t + 1)) ^ 2 + |a| * (C * q ^ (t + 1)) * (C * q ^ t) + |b| * (C * q ^ t) ^ 2
        = C ^ 2 * (q ^ 2 + |a| * q + |b|) * (q ^ 2) ^ t := by
      rw [← pow_mul, mul_comm 2 t, pow_mul, pow_succ]; ring
    rw [h3] at h2
    linarith

/-- A monic quadratic that is nonpositive somewhere has two real roots around that point. -/
lemma real_roots {a b z : ℝ} (h : z ^ 2 - a * z + b ≤ 0) :
    ∃ r s : ℝ, r + s = a ∧ r * s = b ∧ s ≤ z ∧ z ≤ r := by
  have hD : 0 ≤ a ^ 2 - 4 * b := by nlinarith [sq_nonneg (2 * z - a)]
  set d := Real.sqrt (a ^ 2 - 4 * b) with hd
  have hd2 : d ^ 2 = a ^ 2 - 4 * b := Real.sq_sqrt hD
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have habs : |2 * z - a| ≤ d := by
    apply abs_le_of_sq_le_sq _ hd0
    nlinarith
  obtain ⟨h1, h2⟩ := abs_le.1 habs
  exact ⟨(a + d) / 2, (a - d) / 2, by ring, by nlinarith, by linarith, by linarith⟩

/-- The two quadratics `λ = μ` and `λ = 1` defeat every setting outside the resonant region. -/
lemma outside_region {μ β γ q : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) (hq0 : 0 < q)
    (hq : q < 1 - 18 * μ)
    (hout : ¬ (35.67 * μ ≤ 1 - β ∧ 8.9 * (1 - β) ≤ γ ∧ γ ≤ 2 * (1 + β)))
    {k : ℝ} (hk : q < k) {x₀ x₁ y₀ y₁ : ℂ} (hx : k * ‖x₀‖ ≤ ‖x₁‖) (hx1 : x₁ ≠ 0) (hy : k * ‖y₀‖ ≤ ‖y₁‖) (hy1 : y₁ ≠ 0)
    (C : ℝ) :
    (∃ t, C * q ^ t < ‖hb (fun z : ℂ => (μ : ℝ) • z) β γ x₀ x₁ t‖) ∨
    (∃ t, C * q ^ t < ‖hb (fun z : ℂ => (1 : ℝ) • z) β γ y₀ y₁ t‖) := by
  have hq1 : q < 1 := by linarith
  have recμ : ∀ (l : ℝ) (z₀ z₁ : ℂ) (t : ℕ), hb (fun z : ℂ => l • z) β γ z₀ z₁ (t + 2)
      = ((1 + β - γ * l : ℝ) : ℂ) * hb (fun z : ℂ => l • z) β γ z₀ z₁ (t + 1)
        - (β : ℂ) * hb (fun z : ℂ => l • z) β γ z₀ z₁ t := by
    intro l z₀ z₁ t
    simp only [hb, Complex.real_smul]; push_cast; ring
  have rec1 : ∀ t : ℕ, hb (fun z : ℂ => (1 : ℝ) • z) β γ y₀ y₁ (t + 2)
      = ((1 + β - γ : ℝ) : ℂ) * hb (fun z : ℂ => (1 : ℝ) • z) β γ y₀ y₁ (t + 1)
        - (β : ℂ) * hb (fun z : ℂ => (1 : ℝ) • z) β γ y₀ y₁ t := by
    intro t
    have := recμ 1 y₀ y₁ t
    rwa [mul_one] at this
  by_cases hg : γ ≤ 2 * (1 + β)
  · by_cases hb1 : 35.67 * μ ≤ 1 - β
    · left
      have hg16 : γ < 8.9 * (1 - β) := by
        by_contra hh; exact hout ⟨hb1, not_lt.1 hh, hg⟩
      have key : (1 - 18 * μ) ^ 2 - (1 + β - γ * μ) * (1 - 18 * μ) + β ≤ 0 := by
        have e1 : (1 - 18 * μ) ^ 2 - (1 + β - γ * μ) * (1 - 18 * μ) + β
            = μ * (-18 * (1 - β) + 324 * μ + γ * (1 - 18 * μ)) := by ring
        rw [e1]
        apply mul_nonpos_of_nonneg_of_nonpos h0.le
        have h3 : γ * (1 - 18 * μ) ≤ 8.9 * (1 - β) * (1 - 18 * μ) :=
          mul_le_mul_of_nonneg_right hg16.le (by linarith)
        have h4 : 8.9 * (1 - β) * (1 - 18 * μ) ≤ 8.9 * (1 - β) := by
          have : 0 ≤ 1 - β := by linarith
          nlinarith
        linarith
      obtain ⟨r, s, hrs, hrs', -, hr⟩ := real_roots key
      refine real_root_slow (r := r) (s := s) (fun t => ?_) hk (by simpa [hb] using hx)
        (by simpa [hb] using hx1) hq0 (lt_of_lt_of_le (by linarith) (le_abs_self r)) C
      rw [hrs, hrs']; exact recμ μ x₀ x₁ t
    · right
      refine big_product_slow (a := 1 + β - γ) (b := β) (fun t => rec1 t) hk (by simpa [hb] using hy)
        (by simpa [hb] using hy1) hq0 (lt_of_lt_of_le ?_ (le_abs_self β)) C
      have h5 : q ^ 2 ≤ (1 - 18 * μ) ^ 2 := pow_le_pow_left₀ hq0.le hq.le 2
      have h6 : μ * μ ≤ 1 / 1000 * μ := mul_le_mul_of_nonneg_right h1 h0.le
      nlinarith
  · right
    have key : (-1 : ℝ) ^ 2 - (1 + β - γ) * (-1) + β ≤ 0 := by linarith
    obtain ⟨r, s, hrs, hrs', hs, -⟩ := real_roots key
    refine real_root_slow (r := s) (s := r) (fun t => ?_) hk (by simpa [hb] using hy)
        (by simpa [hb] using hy1) hq0 ?_ C
    · rw [add_comm s r, mul_comm s r, hrs, hrs']; exact rec1 t
    · rw [abs_of_nonpos (by linarith)]; linarith

end Tuning
