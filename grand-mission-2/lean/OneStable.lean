import OneRegion
import SharpLocal
import Interp

/-! Stability of the cycles, and the single function that carries all of them at different scales. -/

namespace Tuning
open Filter Topology

/-- The same estimate, stated for given roots. A forced two-term recursion with characteristic roots inside the disc of radius `a < ρ` decays like `ρ^t`. -/
lemma two_root_growth_roots {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {e f : ℕ → E} {A B a ρ F : ℝ}
    (ha : 0 < a) (haρ : a < ρ) (hρ : ρ ≤ 1) {r s : ℂ} (h1 : r + s = (A : ℂ)) (h2 : r * s = (B : ℂ)) (hr : ‖r‖ ≤ a) (hs : ‖s‖ ≤ a) (hF : 0 ≤ F)
    (he : ∀ t, e (t + 2) = (A : ℂ) • e (t + 1) - (B : ℂ) • e t + f (t + 1)) (hf : ∀ t, ‖f (t + 1)‖ ≤ F * ρ ^ (t + 1)) (t : ℕ) :
    ‖e t‖ ≤ 2 / (ρ - a) ^ 2 * (‖e 0‖ + ‖e 1‖ + F) * ρ ^ t := by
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


/-- Roots of a real quadratic in a disc, any signs. -/
lemma complex_roots_all {A B a : ℝ} (ha : 0 < a) (hB : |B| ≤ a ^ 2) (h1 : 0 ≤ a ^ 2 - A * a + B) (h2 : 0 ≤ a ^ 2 + A * a + B) :
    ∃ r s : ℂ, r + s = (A : ℂ) ∧ r * s = (B : ℂ) ∧ ‖r‖ ≤ a ∧ ‖s‖ ≤ a := by
  obtain ⟨hB1, hB2⟩ := abs_le.1 hB
  have hA2 : A ≤ 2 * a := by
    have : A * a ≤ 2 * a * a := by linarith
    exact le_of_mul_le_mul_right this ha
  have hA3 : -(2 * a) ≤ A := by
    have : -(2 * a) * a ≤ A * a := by linarith
    exact le_of_mul_le_mul_right this ha
  rcases le_or_lt 0 (A ^ 2 - 4 * B) with hd | hd
  · obtain ⟨d, hdd⟩ : ∃ d, d = Real.sqrt (A ^ 2 - 4 * B) := ⟨_, rfl⟩
    have d2 : d ^ 2 = A ^ 2 - 4 * B := by rw [hdd]; exact Real.sq_sqrt hd
    have d0 : 0 ≤ d := by rw [hdd]; exact Real.sqrt_nonneg _
    have da : d ≤ 2 * a - A := by apply le_of_sq_le_sq _ (by linarith); linarith
    have da' : d ≤ 2 * a + A := by apply le_of_sq_le_sq _ (by linarith); linarith
    refine ⟨((A + d) / 2 : ℝ), ((A - d) / 2 : ℝ), by push_cast; ring, ?_, ?_, ?_⟩
    · rw [← Complex.ofReal_mul]; congr 1; linear_combination (-1 / 4 : ℝ) * d2
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  · obtain ⟨d, hdd⟩ : ∃ d, d = Real.sqrt (4 * B - A ^ 2) := ⟨_, rfl⟩
    have d2 : d ^ 2 = 4 * B - A ^ 2 := by rw [hdd]; exact Real.sq_sqrt (by linarith)
    have key : ∀ e : ℝ, e ^ 2 = d ^ 2 → ‖(⟨A / 2, e / 2⟩ : ℂ)‖ ≤ a := by
      intro e he
      apply le_of_sq_le_sq _ ha.le
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      linarith
    refine ⟨⟨A / 2, d / 2⟩, ⟨A / 2, -d / 2⟩, ?_, ?_, key d rfl, key (-d) (by ring)⟩
    · apply Complex.ext <;> simp; ring
    · apply Complex.ext
      · simp; linear_combination (1 / 4 : ℝ) * d2
      · simp; ring

lemma regC_roots {μ β γ : ℝ} (h1 : μ ≤ 1 / 1000) (hp : (β, γ) ∈ regC μ) :
    ∃ r s : ℂ, r + s = ((1 + β - γ * μ : ℝ) : ℂ) ∧ r * s = (β : ℂ) ∧ ‖r‖ ≤ 1 - 17 * μ ∧ ‖s‖ ≤ 1 - 17 * μ :=
  complex_roots_all (by linarith) hp.1 hp.2.1 hp.2.2

lemma regC_compact {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) : IsCompact (regC μ) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := ((-1 : ℝ), (0 : ℝ))) (b := ((1 : ℝ), 4 / μ)))
  · have c1 : IsClosed {p : ℝ × ℝ | |p.1| ≤ (1 - 17 * μ) ^ 2} := isClosed_le (by fun_prop) (by fun_prop)
    have c2 : IsClosed {p : ℝ × ℝ | 0 ≤ (1 - 17 * μ) ^ 2 - (1 + p.1 - p.2 * μ) * (1 - 17 * μ) + p.1} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c3 : IsClosed {p : ℝ × ℝ | 0 ≤ (1 - 17 * μ) ^ 2 + (1 + p.1 - p.2 * μ) * (1 - 17 * μ) + p.1} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact c1.inter (c2.inter c3)
  · rintro ⟨β, γ⟩ hp
    obtain ⟨hγ, hb1, hb2, hc, hs⟩ := regC_facts h0 h1 hp
    refine ⟨⟨hb1.le, hγ.le⟩, ⟨hb2.le, ?_⟩⟩
    show γ ≤ 4 / μ
    rw [le_div_iff₀ h0]; linarith

/-- Near a cycle nothing escapes, for any function that is affine with slope `μ` on the windows. -/
lemma cyc_stable {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) {p₀ : ℝ × ℝ} {X V : ℕ → ℝ} {r M : ℝ} (hc : Cyc μ p₀ X V r M) :
    ∃ δ > 0, ∀ p ∈ regC μ, |p.1 - p₀.1| < δ → |p.2 - p₀.2| < δ → ∀ g : ℝ → ℝ,
      (∀ t x, |x - X t| ≤ r → g x = μ * x + (1 - μ) * V t) → ∀ y₀ y₁ : ℝ, |y₀ - X 0| < δ → |y₁ - X 1| < δ →
      ∀ t, |hb g p.1 p.2 y₀ y₁ t - X t| ≤ r := by
  obtain ⟨hr, hM, hrec, -, -, -⟩ := hc
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0).1
  obtain ⟨C, hC⟩ : ∃ C, C = 2 / (17 * μ) ^ 2 * (2 + 4 * M) := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨r / C, by positivity, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = r / C := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδC : δ * C = r := by rw [hδ]; field_simp
  rw [← hδ]
  rintro ⟨β, γ⟩ hp hβ hγ g hg y₀ y₁ hy₀ hy₁
  simp only at hβ hγ ⊢
  obtain ⟨x, hx⟩ : ∃ x, x = hb g β γ y₀ y₁ := ⟨_, rfl⟩
  have hx0 : x 0 = y₀ := by rw [hx]; rfl
  have hx1 : x 1 = y₁ := by rw [hx]; rfl
  have hxr : ∀ t, x (t + 2) = x (t + 1) + β * (x (t + 1) - x t) - γ * g (x (t + 1)) := by
    intro t; rw [hx]; rfl
  rw [← hx]
  -- follow the affine model, whose error is controlled for all times
  obtain ⟨e, he0, he1, her⟩ : ∃ e : ℕ → ℝ, e 0 = y₀ - X 0 ∧ e 1 = y₁ - X 1 ∧ ∀ t, e (t + 2) = (1 + β - γ * μ) * e (t + 1) - β * e t
      + ((β - p₀.1) * (X (t + 1) - X t) - (γ - p₀.2) * (μ * X (t + 1) + (1 - μ) * V (t + 1))) := by
    let G : ℕ → ℝ × ℝ := fun t => Nat.rec (y₀ - X 0, y₁ - X 1) (fun n q => (q.2, (1 + β - γ * μ) * q.2 - β * q.1
      + ((β - p₀.1) * (X (n + 1) - X n) - (γ - p₀.2) * (μ * X (n + 1) + (1 - μ) * V (n + 1))))) t
    exact ⟨fun t => (G t).1, rfl, rfl, fun t => rfl⟩
  have hebound : ∀ t, |e t| ≤ r := by
    intro t
    obtain ⟨ρ₁, ρ₂, q1, q2, q3, q4⟩ := regC_roots h1 hp
    have h := two_root_growth_roots (e := fun t => ((e t : ℝ) : ℂ))
      (f := fun t => (((β - p₀.1) * (X t - X (t - 1)) - (γ - p₀.2) * (μ * X t + (1 - μ) * V t) : ℝ) : ℂ))
      (A := 1 + β - γ * μ) (B := β) (a := 1 - 17 * μ) (ρ := 1) (F := δ * (4 * M)) (by linarith) (by linarith) le_rfl q1 q2 q3 q4
      (by positivity) (fun t => by
        simp only [her, smul_eq_mul, Nat.add_sub_cancel]; push_cast; ring) (fun t => by
        simp only [Nat.add_sub_cancel, one_pow, mul_one]
        rw [Complex.norm_real, Real.norm_eq_abs]
        have a1 := hM (t + 1)
        have a2 := hM t
        have a3 : |(β - p₀.1) * (X (t + 1) - X t)| ≤ δ * (2 * M) := by
          rw [abs_mul]
          exact mul_le_mul hβ.le ((abs_sub _ _).trans (by linarith [a1.1, a2.1])) (abs_nonneg _) hδ0.le
        have a4 : |(γ - p₀.2) * (μ * X (t + 1) + (1 - μ) * V (t + 1))| ≤ δ * M := by
          rw [abs_mul]
          refine mul_le_mul hγ.le ?_ (abs_nonneg _) hδ0.le
          refine (abs_add _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (by linarith : 0 < 1 - μ)]
          have b1 := mul_le_mul_of_nonneg_left a1.1 h0.le
          have b2 := mul_le_mul_of_nonneg_left a1.2 (by linarith : 0 ≤ 1 - μ)
          linarith
        have a5 : 0 ≤ δ * M := by positivity
        exact (abs_sub _ _).trans (by linarith)) t
    simp only at h
    rw [Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, he0, he1,
      one_pow, mul_one, show (1 - (1 - 17 * μ)) = 17 * μ by ring] at h
    refine h.trans ?_
    have c1 : |y₀ - X 0| + |y₁ - X 1| + δ * (4 * M) ≤ δ * (2 + 4 * M) := by linarith
    have c2 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 2 / (17 * μ) ^ 2)
    refine c2.trans (le_of_eq ?_)
    rw [← hδC, hC]; ring
  have hxe : ∀ t, x t = X t + e t ∧ x (t + 1) = X (t + 1) + e (t + 1) := by
    intro t
    induction t with
    | zero => exact ⟨by rw [hx0, he0]; ring, by rw [zero_add, hx1, he1]; ring⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, hxr, hg (n + 1) (x (n + 1)) (by rw [ih.2, add_sub_cancel_left]; exact hebound _), ih.1, ih.2,
        hrec, her]
      ring
  intro t
  rw [(hxe t).1, add_sub_cancel_left]; exact hebound t

end Tuning
