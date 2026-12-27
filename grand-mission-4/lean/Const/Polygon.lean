import Scalar
import Projection
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The regular polygon, and the rotating orbit of heavy ball on it. -/

namespace Tuning.Const
open InnerProductSpace Complex

/-- First vertex of the regular `K`-gon after `1`. -/
noncomputable def om (K : ℕ) : ℂ := Complex.exp ((2 * Real.pi / K : ℝ) * Complex.I)

lemma om_pow (K k : ℕ) : om K ^ k = Complex.exp ((2 * Real.pi * k / K : ℝ) * Complex.I) := by
  rw [om, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma om_pow_self {K : ℕ} (hK : K ≠ 0) : om K ^ K = 1 := by
  rw [om_pow]
  have : ((2 * Real.pi * K / K : ℝ) : ℂ) = 2 * Real.pi := by
    have hk : (K : ℝ) ≠ 0 := by exact_mod_cast hK
    rw [mul_div_assoc, div_self hk, mul_one]; push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

lemma norm_om (K : ℕ) : ‖om K‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma norm_om_pow (K t : ℕ) : ‖om K ^ t‖ = 1 := by rw [norm_pow, norm_om, one_pow]

lemma om_ne_one {K : ℕ} (hK : 2 ≤ K) : om K ≠ 1 := by
  intro h
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hpi := Real.pi_pos
  have h1 : Real.cos (2 * Real.pi / K) = 1 := by
    have h2 := congrArg Complex.re h
    rwa [om, Complex.exp_ofReal_mul_I_re, Complex.one_re] at h2
  have h3 : 0 < 2 * Real.pi / K := by positivity
  have h4 : 2 * Real.pi / K < 2 * Real.pi := div_lt_self (by positivity) (by linarith)
  exact h3.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h4).1 h1)

/-- The regular `K`-gon. -/
def poly (K : ℕ) : Set ℂ := convexHull ℝ ((fun k : ℕ => om K ^ k) '' (Finset.range K : Set ℕ))

lemma om_mod {K : ℕ} (hK : K ≠ 0) (t : ℕ) : om K ^ t = om K ^ (t % K) := by
  conv_lhs => rw [← Nat.div_add_mod t K, pow_add, pow_mul, om_pow_self hK, one_pow, one_mul]

lemma om_mem {K : ℕ} (hK : K ≠ 0) (t : ℕ) : om K ^ t ∈ poly K := by
  rw [om_mod hK]
  exact subset_convexHull ℝ _ ⟨t % K, by simpa using Nat.mod_lt t (Nat.pos_of_ne_zero hK), rfl⟩

lemma poly_compact (K : ℕ) : IsCompact (poly K) :=
  (((Finset.range K).finite_toSet).image _).isCompact_convexHull

/-- Projection on the polygon. -/
lemma exists_P {K : ℕ} (hK : K ≠ 0) : ∃ P : ℂ → ℂ, (∀ x, P x ∈ poly K) ∧
    ∀ x, ∀ w ∈ poly K, ⟪x - P x, w - P x⟫_ℝ ≤ 0 := by
  have h := fun x => exists_proj ⟨_, om_mem hK 0⟩ (poly_compact K).isComplete (convex_convexHull ℝ _) x
  choose P h1 h2 using h
  exact ⟨P, h1, h2⟩

lemma inner_eq (z w : ℂ) : ⟪z, w⟫_ℝ = z.re * w.re + z.im * w.im := by
  rw [Complex.inner]; simp [Complex.mul_re]; ring

/-- Trigonometric core: a normal vector `n` inside the cone at the vertex `1`. -/
lemma cone_ineq {K k : ℕ} (hK : 2 ≤ K) (hk : k < K) {n : ℂ}
    (hn : |n.im| * Real.cos (Real.pi / K) ≤ n.re * Real.sin (Real.pi / K)) :
    ⟪n, om K ^ k - 1⟫_ℝ ≤ 0 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hpi := Real.pi_pos
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  set h : ℝ := Real.pi * k / K with hh
  set α : ℝ := Real.pi / K with hα
  have hα0 : 0 < α := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hkK : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
  have h1 : α ≤ h := by
    rw [hh, hα]; gcongr; nlinarith
  have h2 : h ≤ Real.pi - α := by
    have : h = α * k := by rw [hh, hα]; ring
    have h3 : α * K = Real.pi := by rw [hα]; field_simp
    nlinarith
  have hexp : om K ^ k = (Real.cos (2 * h) : ℂ) + (Real.sin (2 * h) : ℂ) * Complex.I := by
    rw [om_pow, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have : 2 * Real.pi * k / K = 2 * h := by rw [hh]; ring
    rw [this]
  have hre : (om K ^ k - 1).re = -2 * Real.sin h ^ 2 := by
    rw [hexp]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq h
    nlinarith
  have him : (om K ^ k - 1).im = 2 * Real.sin h * Real.cos h := by
    rw [hexp]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_im, Real.sin_two_mul]
    ring
  rw [inner_eq, hre, him]
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hsh : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have g1 : 0 ≤ Real.sin (h - α) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have g2 : 0 ≤ Real.sin (h + α) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at g1
  rw [Real.sin_add] at g2
  have g3 : |Real.cos h| * Real.sin α ≤ Real.cos α * Real.sin h := by
    rcases abs_cases (Real.cos h) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith
  have g4 : n.im * Real.cos h ≤ n.re * Real.sin h := by
    have q1 : n.im * Real.cos h ≤ |n.im| * |Real.cos h| := by
      rw [← abs_mul]; exact le_abs_self _
    have q2 : (|n.im| * |Real.cos h|) * Real.sin α ≤ (n.re * Real.sin h) * Real.sin α := by
      calc (|n.im| * |Real.cos h|) * Real.sin α = |n.im| * (|Real.cos h| * Real.sin α) := by ring
        _ ≤ |n.im| * (Real.cos α * Real.sin h) := mul_le_mul_of_nonneg_left g3 (abs_nonneg _)
        _ = (|n.im| * Real.cos α) * Real.sin h := by ring
        _ ≤ (n.re * Real.sin α) * Real.sin h := mul_le_mul_of_nonneg_right hn hsh.le
        _ = (n.re * Real.sin h) * Real.sin α := by ring
    exact q1.trans (le_of_mul_le_mul_right q2 hsα)
  nlinarith

/-- Distance from `z` to the boundary of the normal cone at `1`. -/
noncomputable def marg (K : ℕ) (z : ℂ) : ℝ :=
  (z.re - 1) * Real.sin (Real.pi / K) - |z.im| * Real.cos (Real.pi / K)

lemma marg_close {K : ℕ} (hK : 2 ≤ K) {z z' : ℂ} : marg K z - 2 * ‖z' - z‖ ≤ marg K z' := by
  have hc : 0 ≤ Real.cos (Real.pi / K) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · have := Real.pi_pos; have : 0 ≤ Real.pi / K := by positivity
      linarith
    · have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hK2
  have hc1 := Real.cos_le_one (Real.pi / K)
  have hs1 := Real.abs_sin_le_one (Real.pi / K)
  have h1 : |(z' - z).re * Real.sin (Real.pi / K)| ≤ ‖z' - z‖ := by
    rw [abs_mul]
    calc _ ≤ ‖z' - z‖ * 1 := mul_le_mul (Complex.abs_re_le_norm _) hs1 (abs_nonneg _) (norm_nonneg _)
      _ = _ := mul_one _
  have h2 : |z'.im| ≤ |z.im| + ‖z' - z‖ := by
    have := Complex.abs_im_le_norm (z' - z)
    rw [Complex.sub_im] at this
    have h3 := abs_sub_abs_le_abs_sub z'.im z.im
    linarith
  have h3 : |z'.im| * Real.cos (Real.pi / K) ≤ |z.im| * Real.cos (Real.pi / K) + ‖z' - z‖ := by
    nlinarith [norm_nonneg (z' - z), abs_nonneg z.im]
  have h4 := (abs_le.1 h1).1
  rw [Complex.sub_re] at h4
  unfold marg
  nlinarith

/-- Points close to `z ω^t`, with `z` well inside the cone at `1`, project to the vertex `ω^t`. -/
lemma proj_vertex {K : ℕ} (hK : 2 ≤ K) {P : ℂ → ℂ} (hP : ∀ x, P x ∈ poly K)
    (hPv : ∀ x, ∀ w ∈ poly K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) {z x : ℂ} {t : ℕ}
    (hx : 2 * ‖x - z * om K ^ t‖ ≤ marg K z) : P x = om K ^ t := by
  have hK0 : K ≠ 0 := by omega
  apply proj_unique (hP x) (hPv x) (om_mem hK0 t)
  -- the set of `w` with nonpositive inner product is convex, so check vertices
  have hsub : poly K ⊆ {w : ℂ | ⟪x - om K ^ t, w - om K ^ t⟫_ℝ ≤ 0} := by
    apply convexHull_min
    · rintro _ ⟨j, -, rfl⟩
      show ⟪x - om K ^ t, om K ^ j - om K ^ t⟫_ℝ ≤ 0
      set v := om K ^ t with hv
      have hv1 : v * (starRingEnd ℂ) v = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv, norm_om_pow]; simp
      set z' := x * (starRingEnd ℂ) v with hz'
      have hzz : ‖z' - z‖ = ‖x - z * v‖ := by
        have : z' - z = (x - z * v) * (starRingEnd ℂ) v := by
          rw [hz']; linear_combination z * hv1
        rw [this, norm_mul, Complex.norm_conj, hv, norm_om_pow, mul_one]
      have hm : 0 ≤ marg K z' := by
        have := marg_close hK (z := z) (z' := z'); rw [hzz] at this; linarith
      have hconj : (starRingEnd ℂ) v = om K ^ ((K - 1) * t) := by
        have h3 : v * om K ^ ((K - 1) * t) = 1 := by
          rw [hv, ← pow_add]
          have : t + (K - 1) * t = K * t := by
            obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
            simp; ring
          rw [this, pow_mul, om_pow_self hK0, one_pow]
        have hv0 : v ≠ 0 := by intro h0; rw [h0, zero_mul] at hv1; exact zero_ne_one hv1
        exact mul_left_cancel₀ hv0 (hv1.trans h3.symm)
      have hrot : ⟪x - v, om K ^ j - v⟫_ℝ = ⟪z' - 1, om K ^ ((j + (K - 1) * t) % K) - 1⟫_ℝ := by
        rw [← om_mod hK0, pow_add, ← hconj]
        rw [Complex.inner, Complex.inner]
        congr 1
        rw [hz']
        simp only [map_sub, map_mul, Complex.conj_conj, map_one]
        linear_combination (1 - (starRingEnd ℂ) x * om K ^ j) * hv1
      rw [hrot]
      apply cone_ineq hK (Nat.mod_lt _ (by omega))
      unfold marg at hm
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
      linarith
    · intro a ha b hb s r hs hr hsr
      show ⟪x - om K ^ t, s • a + r • b - om K ^ t⟫_ℝ ≤ 0
      have e : s • a + r • b - om K ^ t = s • (a - om K ^ t) + r • (b - om K ^ t) := by
        rw [smul_sub, smul_sub]
        have : om K ^ t = s • om K ^ t + r • om K ^ t := by rw [← add_smul, hsr, one_smul]
        nth_rewrite 1 [this]; abel
      rw [e, inner_add_right, inner_smul_right, inner_smul_right]
      have ha' : ⟪x - om K ^ t, a - om K ^ t⟫_ℝ ≤ 0 := ha
      have hb' : ⟪x - om K ^ t, b - om K ^ t⟫_ℝ ≤ 0 := hb
      nlinarith [mul_nonneg hs (neg_nonneg.2 ha'), mul_nonneg hr (neg_nonneg.2 hb')]
  exact fun w hw => hsub hw

end Tuning.Const
