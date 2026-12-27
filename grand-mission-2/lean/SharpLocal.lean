import SharpRegion
import Growth
import InterpInf

/-! Decaying polygon spirals from a start at rest: for each setting of the sharp region one function, one start and a ball
of settings and starts, on which heavy ball decays no faster than `ρ^t` with `ρ > 1 - 8μ`. -/

namespace Tuning
open InnerProductSpace Complex Filter Topology

/-- Both roots of `x² - A x + B` have modulus at most `a`. -/
lemma complex_roots {A B a : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hB0 : 0 ≤ B) (hB : B ≤ a ^ 2) (h : 0 ≤ a ^ 2 - A * a + B) :
    ∃ r s : ℂ, r + s = (A : ℂ) ∧ r * s = (B : ℂ) ∧ ‖r‖ ≤ a ∧ ‖s‖ ≤ a := by
  have hA2 : A ≤ 2 * a := by
    have : A * a ≤ 2 * a * a := by nlinarith
    exact le_of_mul_le_mul_right this ha
  rcases le_or_lt 0 (A ^ 2 - 4 * B) with hd | hd
  · set d := Real.sqrt (A ^ 2 - 4 * B) with hdd
    have d2 : d ^ 2 = A ^ 2 - 4 * B := Real.sq_sqrt hd
    have d0 : 0 ≤ d := Real.sqrt_nonneg _
    have dA : d ≤ A := by apply le_of_sq_le_sq _ hA; linarith
    have da : d ≤ 2 * a - A := by apply le_of_sq_le_sq _ (by linarith); nlinarith
    refine ⟨((A + d) / 2 : ℝ), ((A - d) / 2 : ℝ), by push_cast; ring, ?_, ?_, ?_⟩
    · rw [← Complex.ofReal_mul]; congr 1; linear_combination (-1 / 4 : ℝ) * d2
    · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  · set d := Real.sqrt (4 * B - A ^ 2) with hdd
    have d2 : d ^ 2 = 4 * B - A ^ 2 := Real.sq_sqrt (by linarith)
    have key : ∀ e : ℝ, e ^ 2 = d ^ 2 → ‖(⟨A / 2, e / 2⟩ : ℂ)‖ ≤ a := by
      intro e he
      apply le_of_sq_le_sq _ ha.le
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith
    refine ⟨⟨A / 2, d / 2⟩, ⟨A / 2, -d / 2⟩, ?_, ?_, key d rfl, key (-d) (by ring)⟩
    · apply Complex.ext <;> simp; ring
    · apply Complex.ext
      · simp; linear_combination (1 / 4 : ℝ) * d2
      · simp; ring

lemma first_order {x : ℕ → ℝ} {a ρ M F : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (h : ∀ t, x (t + 1) ≤ a * x t + F * ρ ^ (t + 1))
    (h0 : x 0 ≤ M) (hM : F * ρ ≤ M * (ρ - a)) (t : ℕ) : x t ≤ M * ρ ^ t := by
  induction t with
  | zero => simpa using h0
  | succ n ih =>
    have h1 := h n
    have h2 := mul_le_mul_of_nonneg_left ih ha
    have h3 := mul_le_mul_of_nonneg_right hM (pow_nonneg hρ n)
    rw [pow_succ] at h1 ⊢
    nlinarith

/-- A forced two-term recursion with characteristic roots inside the disc of radius `a < ρ` decays like `ρ^t`. -/
lemma two_root_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {e f : ℕ → E} {A B a ρ F : ℝ}
    (ha : 0 < a) (haρ : a < ρ) (hρ : ρ ≤ 1) (hA : 0 ≤ A) (hB0 : 0 ≤ B) (hB : B ≤ a ^ 2) (h : 0 ≤ a ^ 2 - A * a + B) (hF : 0 ≤ F)
    (he : ∀ t, e (t + 2) = (A : ℂ) • e (t + 1) - (B : ℂ) • e t + f (t + 1)) (hf : ∀ t, ‖f (t + 1)‖ ≤ F * ρ ^ (t + 1)) (t : ℕ) :
    ‖e t‖ ≤ 2 / (ρ - a) ^ 2 * (‖e 0‖ + ‖e 1‖ + F) * ρ ^ t := by
  obtain ⟨r, s, h1, h2, hr, hs⟩ := complex_roots ha hA hB0 hB h
  set S := ‖e 0‖ + ‖e 1‖ + F with hS
  have n0 := norm_nonneg (e 0)
  have n1 := norm_nonneg (e 1)
  have hS0 : 0 ≤ S := by positivity
  have hg : 0 < ρ - a := by linarith
  have hg1 : ρ - a ≤ 1 := by linarith
  have hρ0 : 0 < ρ := by linarith
  set M := S / (ρ - a) with hM
  have hM1 : M * (ρ - a) = S := by rw [hM]; field_simp
  have hMS : S ≤ M := by rw [hM, le_div_iff₀ hg]; nlinarith
  set d : ℕ → E := fun t => e (t + 1) - s • e t with hd
  have hd1 : ∀ t, ‖d (t + 1)‖ ≤ a * ‖d t‖ + F * ρ ^ (t + 1) := by
    intro t
    have : d (t + 1) = r • d t + f (t + 1) := by
      simp only [hd]
      rw [show t + 1 + 1 = t + 2 from rfl, he, ← h1, ← h2]
      module
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hf t))
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  have hd0 : ‖d 0‖ ≤ M := by
    refine le_trans ?_ hMS
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have : ‖s‖ * ‖e 0‖ ≤ 1 * ‖e 0‖ := mul_le_mul_of_nonneg_right (by linarith) n0
    simp only [zero_add]
    linarith
  have hdt := first_order (x := fun t => ‖d t‖) ha.le hρ0.le hd1 hd0 (by rw [hM1]; nlinarith)
  have he1 : ∀ t, ‖e (t + 1)‖ ≤ a * ‖e t‖ + M / ρ * ρ ^ (t + 1) := by
    intro t
    have : e (t + 1) = s • e t + d t := by simp only [hd]; abel
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    · refine (hdt t).trans (le_of_eq ?_)
      rw [pow_succ]; field_simp; ring
  have hM0 : 0 ≤ M := hS0.trans hMS
  have hfin := first_order (x := fun t => ‖e t‖) (M := 2 / (ρ - a) ^ 2 * S) ha.le hρ0.le he1 ?_ ?_ t
  · exact hfin
  · have h3 : 1 ≤ 2 / (ρ - a) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have : 1 * S ≤ 2 / (ρ - a) ^ 2 * S := mul_le_mul_of_nonneg_right h3 hS0
    linarith
  · have e1 : M / ρ * ρ = M := by field_simp
    have e2 : 2 / (ρ - a) ^ 2 * S * (ρ - a) = 2 * M := by rw [hM]; field_simp; ring
    rw [e1, e2]; linarith

/-- Heavy ball from rest on a small quadratic never comes back to its start. -/
lemma q_never_back {β l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1 / 2) (hβ : β ^ 2 ≤ 1 - l) {t : ℕ} (ht : 2 ≤ t) : q β l t ≤ 1 - l / 2 := by
  have step : ∀ e d : ℝ, (1 - l) * (β * d - l * e) ^ 2 + l * (e + (β * d - l * e)) ^ 2 ≤ (1 - l) * d ^ 2 + l * e ^ 2 := by
    intro e d
    have h1 : 0 ≤ (1 - l - β ^ 2) * d ^ 2 := mul_nonneg (by linarith) (sq_nonneg d)
    have h2 : 0 ≤ l ^ 2 * e ^ 2 := by positivity
    nlinarith
  have key : ∀ t, (1 - l) * (q β l (t + 2) - q β l (t + 1)) ^ 2 + l * q β l (t + 2) ^ 2 ≤ l * (1 - l) := by
    intro t
    induction t with
    | zero =>
      have e2 : q β l (0 + 2) = 1 - l := by rw [q_two]; simp [q]; ring
      have e1 : q β l (0 + 1) = 1 := rfl
      rw [e2, e1]; nlinarith
    | succ n ih =>
      have h3 := step (q β l (n + 2)) (q β l (n + 2) - q β l (n + 1))
      have e : q β l (n + 1 + 2) = q β l (n + 2) + (β * (q β l (n + 2) - q β l (n + 1)) - l * q β l (n + 2)) := by
        rw [q_two]; ring
      rw [show n + 1 + 1 = n + 2 from rfl, e, add_sub_cancel_left]
      exact h3.trans ih
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
  have h1 := key n
  have h2 : 0 ≤ (1 - l) * (q β l (n + 2) - q β l (n + 1)) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : l * q β l (n + 2) ^ 2 ≤ l * (1 - l) := by linarith
  have h4 : q β l (n + 2) ^ 2 ≤ 1 - l := le_of_mul_le_mul_left h3 hl0
  refine le_of_not_lt fun hh => ?_
  have h5 := mul_self_lt_mul_self (by linarith : 0 ≤ 1 - l / 2) hh
  nlinarith [sq_nonneg l]

set_option maxHeartbeats 1000000 in
/-- The convexity inequality between two points of a spiral, soft version: some room `r₀` always exists. -/
lemma pair_soft {K j : ℕ} (hK : 4 ≤ K) (hj : j < K) {n : ℂ} {r₀ ε a b l μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 1000)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < n.re) (hε : 0 < ε) (hcone : j ≠ 0 → ⟪n, om K ^ j - 1⟫_ℝ ≤ -ε)
    (hl0 : 0 < l) (hl1 : l ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ ≤ 1) (hr2 : 8 * r₀ ≤ ε) (hr3 : 8 * r₀ ≤ n.re * l ^ 2)
    (hsep : l * a ≤ |b - a|) :
    n.re / 2 * a ^ 2 + a * ⟪n, (b : ℂ) * om K ^ j - (a : ℂ)⟫_ℝ + r₀ * a * ‖(b : ℂ) * om K ^ j - (a : ℂ)‖
      + 2 * μ * (r₀ * a) ^ 2 ≤ n.re / 2 * b ^ 2 := by
  set u := n.re with hu'
  set d := |b - a| with hd
  have hd0 : 0 ≤ d := abs_nonneg _
  have e3 : (b - a) ^ 2 = d ^ 2 := (sq_abs _).symm
  have e4 : u * (b - a) ^ 2 = u * d ^ 2 := by rw [e3]
  clear_value d
  have hr02 : r₀ ^ 2 ≤ r₀ := by nlinarith
  have hμr : 2 * μ * (r₀ * a) ^ 2 ≤ 1 / 500 * (r₀ * a ^ 2) := by
    have : 2 * μ * (r₀ * a) ^ 2 ≤ 1 / 500 * (r₀ * a) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right hr02 (sq_nonneg a)]
  have hul : u * l ^ 2 ≤ u := by nlinarith [pow_le_one₀ hl0.le hl1 (n := 2)]
  by_cases hj0 : j = 0
  · rw [hj0, pow_zero, mul_one]
    have e1 : ⟪n, (b : ℂ) - (a : ℂ)⟫_ℝ = u * (b - a) := by
      rw [inner_eq]; simp [hu']
    have e2 : ‖(b : ℂ) - (a : ℂ)‖ = d := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hd]
    rw [e1, e2]
    have k0 : u * l ^ 2 ≤ u * l := by nlinarith [mul_pos hu hl0]
    have k1 : r₀ * a * d ≤ u / 8 * d ^ 2 := by
      have h1 : r₀ * a ≤ u / 8 * (l * a) := by
        have := mul_le_mul_of_nonneg_right (by linarith : r₀ ≤ u * l / 8) ha.le
        linarith
      have h2 : u / 8 * (l * a) ≤ u / 8 * d := mul_le_mul_of_nonneg_left hsep (by positivity)
      have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) hd0
      linarith
    have k2 : r₀ * a ^ 2 ≤ u / 8 * d ^ 2 := by
      have h1 : r₀ * a ^ 2 ≤ u * l ^ 2 / 8 * a ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg a)
      have h2 := pow_le_pow_left₀ (by positivity) hsep 2
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ u / 8)
      linarith
    have k3 : 0 ≤ u * d ^ 2 := by positivity
    linarith
  · have hc := hcone hj0
    set w := om K ^ j with hw
    have hw1 : ‖w‖ = 1 := norm_om_pow K j
    have e1 : ⟪n, (b : ℂ) * w - (a : ℂ)⟫_ℝ ≤ u * (b - a) - b * ε := by
      have h1 : (b : ℂ) * w - (a : ℂ) = ((b - a : ℝ) : ℂ) + b • (w - 1) := by
        rw [Complex.real_smul]; push_cast; ring
      rw [h1, inner_add_right, inner_smul_right]
      have h2 : ⟪n, ((b - a : ℝ) : ℂ)⟫_ℝ = u * (b - a) := by rw [inner_eq]; simp [hu']
      rw [h2]
      have := mul_le_mul_of_nonneg_left hc hb.le
      linarith
    have e2 : ‖(b : ℂ) * w - (a : ℂ)‖ ≤ d + 2 * b := by
      have : (b : ℂ) * w - (a : ℂ) = ((b - a : ℝ) : ℂ) + (b : ℂ) * (w - 1) := by push_cast; ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hb.le]
      have : ‖w - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hw1, norm_one]; norm_num)
      nlinarith
    have f1 := mul_le_mul_of_nonneg_left e1 ha.le
    have f2 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ r₀ * a)
    have hru : 8 * r₀ ≤ u := by linarith
    have goal : r₀ * a * (d + 2 * b) + 1 / 500 * (r₀ * a ^ 2) ≤ u / 2 * d ^ 2 + a * b * ε := by
      have k3 : r₀ * a * d ≤ r₀ * (d ^ 2 + 1 / 4 * a ^ 2) := by
        have : a * d ≤ d ^ 2 + 1 / 4 * a ^ 2 := by nlinarith [sq_nonneg (d - a / 2)]
        have := mul_le_mul_of_nonneg_left this hr0.le
        linarith
      have k6 : a ^ 2 ≤ 2 * (a * b) + d ^ 2 := by rw [← e3]; nlinarith [sq_nonneg b]
      have k7 := mul_le_mul_of_nonneg_left k6 hr0.le
      have k8 : 8 * r₀ * (a * b) ≤ ε * (a * b) := mul_le_mul_of_nonneg_right hr2 (by positivity)
      have k9 : 8 * r₀ * d ^ 2 ≤ u * d ^ 2 := mul_le_mul_of_nonneg_right hru (sq_nonneg d)
      have k10 : 0 ≤ r₀ * (a * b) := by positivity
      have k11 : 0 ≤ r₀ * d ^ 2 := by positivity
      linarith
    nlinarith

end Tuning
