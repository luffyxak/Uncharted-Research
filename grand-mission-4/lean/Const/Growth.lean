import Quad
import Const.Spiral
import Const.Interp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Complex.ExponentialBounds

/-! The plane plus one coordinate, prescribed-gradient heavy ball, growth bounds, and the scalar slack inequalities. -/

namespace Tuning.Const
open InnerProductSpace

/-- The plane of the orbit (`true`) and one extra coordinate (`false`). -/
abbrev V := PiLp 2 (fun _ : Bool => ℂ)

/-- A point of `V` from its two coordinates. -/
noncomputable def mk (a b : ℂ) : V := (WithLp.equiv 2 (Bool → ℂ)).symm (fun i => cond i a b)

@[simp] lemma mk_true (a b : ℂ) : mk a b true = a := rfl
@[simp] lemma mk_false (a b : ℂ) : mk a b false = b := rfl

lemma inner_V (u v : V) : ⟪u, v⟫_ℝ = ⟪u true, v true⟫_ℝ + ⟪u false, v false⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_bool]

lemma norm_mk_le (a b : ℂ) : ‖mk a b‖ ≤ ‖a‖ + ‖b‖ := by
  have h : ‖mk a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_V, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; rfl
  apply le_of_sq_le_sq _ (by positivity)
  rw [h]
  nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]

lemma V_ext {u v : V} (h1 : u true = v true) (h2 : u false = v false) : u = v := by
  ext i; cases i <;> assumption

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Heavy ball with prescribed gradients. -/
def fr (G : ℕ → E → E) (β γ : ℝ) (x₀ x₁ : E) : ℕ → E
  | 0 => x₀
  | 1 => x₁
  | (t + 2) => fr G β γ x₀ x₁ (t + 1) + β • (fr G β γ x₀ x₁ (t + 1) - fr G β γ x₀ x₁ t)
      - γ • G (t + 1) (fr G β γ x₀ x₁ (t + 1))

/-- If the prescribed gradients are the true ones up to time `H`, heavy ball follows. -/
lemma hb_eq_fr_upto {G : ℕ → E → E} {g : E → E} {β γ : ℝ} {x₀ x₁ : E} {H : ℕ}
    (h : ∀ t, t + 1 ≤ H → g (fr G β γ x₀ x₁ (t + 1)) = G (t + 1) (fr G β γ x₀ x₁ (t + 1))) :
    ∀ t ≤ H + 1, hb g β γ x₀ x₁ t = fr G β γ x₀ x₁ t := by
  have : ∀ t, t ≤ H → hb g β γ x₀ x₁ t = fr G β γ x₀ x₁ t ∧ hb g β γ x₀ x₁ (t + 1) = fr G β γ x₀ x₁ (t + 1) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro hn
      have ih := ih (by omega)
      refine ⟨ih.2, ?_⟩
      show hb g β γ x₀ x₁ (n + 2) = fr G β γ x₀ x₁ (n + 2)
      simp only [hb, fr]
      rw [ih.1, ih.2, h n hn]
  intro t ht
  rcases t with _ | n
  · rfl
  · exact (this n (by omega)).2

/-- A forced two-term recursion grows no faster than its forcing. -/
lemma forced_growth {e f : ℕ → E} {β l ρ ν M F : ℝ} (hβ : 0 ≤ β) (hl : 0 ≤ l) (hρ : 0 < ρ) (hν : 1 + ν * ρ ≤ ρ)
    (hM : (β * ν + l) * M + F ≤ ν * ρ * M) (hM0 : 0 ≤ M)
    (he : ∀ t, e (t + 2) = e (t + 1) + β • (e (t + 1) - e t) - l • e (t + 1) + f (t + 1))
    (hf : ∀ t, ‖f (t + 1)‖ ≤ F * ρ ^ (t + 1))
    (h0 : ‖e 0‖ ≤ M) (h1 : ‖e 1‖ ≤ M * ρ) (h01 : ‖e 1 - e 0‖ ≤ ν * M * ρ) (t : ℕ) : ‖e t‖ ≤ M * ρ ^ t := by
  have : ∀ t, ‖e t‖ ≤ M * ρ ^ t ∧ ‖e (t + 1)‖ ≤ M * ρ ^ (t + 1) ∧ ‖e (t + 1) - e t‖ ≤ ν * M * ρ ^ (t + 1) := by
    intro t
    induction t with
    | zero => simpa using ⟨h0, h1, h01⟩
    | succ n ih =>
      obtain ⟨-, i2, i3⟩ := ih
      have hp : 0 < ρ ^ (n + 1) := pow_pos hρ _
      have v : ‖e (n + 2) - e (n + 1)‖ ≤ ν * M * ρ ^ (n + 2) := by
        have e1 : e (n + 2) - e (n + 1) = β • (e (n + 1) - e n) - l • e (n + 1) + f (n + 1) := by rw [he]; abel
        rw [e1]
        have a1 : ‖β • (e (n + 1) - e n)‖ ≤ β * (ν * M * ρ ^ (n + 1)) := by
          rw [norm_smul, Real.norm_of_nonneg hβ]; exact mul_le_mul_of_nonneg_left i3 hβ
        have a2 : ‖l • e (n + 1)‖ ≤ l * (M * ρ ^ (n + 1)) := by
          rw [norm_smul, Real.norm_of_nonneg hl]; exact mul_le_mul_of_nonneg_left i2 hl
        have a3 := norm_add_le (β • (e (n + 1) - e n) - l • e (n + 1)) (f (n + 1))
        have a4 := norm_sub_le (β • (e (n + 1) - e n)) (l • e (n + 1))
        have a5 := hf n
        have a6 := mul_le_mul_of_nonneg_right hM hp.le
        calc _ ≤ β * (ν * M * ρ ^ (n + 1)) + l * (M * ρ ^ (n + 1)) + F * ρ ^ (n + 1) := by linarith
          _ = ((β * ν + l) * M + F) * ρ ^ (n + 1) := by ring
          _ ≤ ν * ρ * M * ρ ^ (n + 1) := a6
          _ = _ := by ring
      refine ⟨i2, ?_, v⟩
      have e2 : e (n + 2) = e (n + 1) + (e (n + 2) - e (n + 1)) := by abel
      show ‖e (n + 2)‖ ≤ _
      rw [e2]
      have a7 := mul_le_mul_of_nonneg_right hν (by positivity : 0 ≤ M * ρ ^ (n + 1))
      calc _ ≤ M * ρ ^ (n + 1) + ν * M * ρ ^ (n + 2) := (norm_add_le _ _).trans (add_le_add i2 v)
        _ = (1 + ν * ρ) * (M * ρ ^ (n + 1)) := by ring
        _ ≤ ρ * (M * ρ ^ (n + 1)) := a7
        _ = _ := by ring
  exact (this t).1

end

/-- The extra coordinate pays for its part of the tube. -/
lemma eta_part {μ a b R : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 1000) :
    μ * (1 - μ) / 2 * a ^ 2 + (a - μ * a) * (μ * b - μ * a) + R * (μ * |b - a|)
      ≤ μ * (1 - μ) / 2 * b ^ 2 - μ * (1 - μ) / 4 * (b - a) ^ 2 + 2 * μ * R ^ 2 := by
  have e : (b - a) ^ 2 = |b - a| ^ 2 := (sq_abs _).symm
  set d := |b - a| with hd
  have key : R * d ≤ (1 - μ) / 4 * d ^ 2 + 2 * R ^ 2 := by
    nlinarith [sq_nonneg (d - 2.1 * R), sq_nonneg d, sq_nonneg R]
  have key2 := mul_le_mul_of_nonneg_left key h0.le
  have e2 : μ * (1 - μ) / 2 * a ^ 2 + (a - μ * a) * (μ * b - μ * a) = μ * (1 - μ) / 2 * b ^ 2 - μ * (1 - μ) / 2 * (b - a) ^ 2 := by
    ring
  rw [e2, e]
  nlinarith

/-- Before the spiral has grown by the factor `1/μ` the extra coordinate has moved, but not turned. -/
lemma eta_gap {μ β γ L : ℝ} (h0 : 0 < μ) (hL : L = Real.log (1 / μ)) (hL1 : 1 ≤ L) (hγ : 140000 * L ^ 2 * μ ≤ γ) (hγ1 : γ ≤ 4.2)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1 ∨ (β - 1) ^ 2 ≤ 96 * γ * μ) {g : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ 2 * γ * μ)
    {j : ℕ} (hj : 2 ≤ j) (hsmall : (1 + γ / 32) ^ j < 1 / μ) : q β g j ≤ 1 - g := by
  have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have hx : 0 < 1 + γ / 32 := by linarith
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hlog : γ / 37 ≤ Real.log (1 + γ / 32) := by
    have h2 := Real.one_sub_inv_le_log_of_pos hx
    have h3 : γ / 37 ≤ 1 - (1 + γ / 32)⁻¹ := by
      have : 1 - (1 + γ / 32)⁻¹ = (γ / 32) / (1 + γ / 32) := by field_simp
      rw [this, div_le_div_iff₀ (by norm_num) hx]; nlinarith
    linarith
  have hjL : (j : ℝ) * γ ≤ 37 * L := by
    have h2 := Real.log_lt_log (pow_pos hx j) hsmall
    rw [Real.log_pow, ← hL] at h2
    have h3 := mul_le_mul_of_nonneg_left hlog hj0.le
    linarith
  have hjL2 : (j : ℝ) ^ 2 * γ ^ 2 ≤ 1369 * L ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hjL 2
    nlinarith
  have hLμ : 0 ≤ L ^ 2 * μ := by positivity
  have hj2 : (j : ℝ) ^ 2 * (γ * μ) ≤ 1 / 100 := by
    have h2 : (j : ℝ) ^ 2 * (γ * μ) * γ ≤ 1 / 100 * γ := by
      have := mul_le_mul_of_nonneg_right hjL2 h0.le
      nlinarith
    exact le_of_mul_le_mul_right h2 hγ0
  have hpow : ∀ s ≤ j, β ^ s ≤ 3 := by
    intro s hs
    rcases le_or_lt β 1 with h | h
    · exact (pow_le_one₀ hβ0 h).trans (by norm_num)
    · have hb : (β - 1) ^ 2 ≤ 96 * γ * μ := by
        rcases hβ with h2 | h2
        · linarith
        · exact h2
      have hbj : (β - 1) * j ≤ 1 := by
        have h3 : ((β - 1) * j) ^ 2 ≤ 1 ^ 2 := by
          have := mul_le_mul_of_nonneg_right hb (sq_nonneg (j : ℝ))
          nlinarith
        exact le_of_sq_le_sq h3 (by norm_num)
      calc β ^ s ≤ β ^ j := pow_le_pow_right₀ h.le hs
        _ ≤ (Real.exp (β - 1)) ^ j := pow_le_pow_left₀ hβ0 (by linarith [Real.add_one_le_exp (β - 1)]) j
        _ = Real.exp ((β - 1) * j) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp 1 := Real.exp_le_exp.2 hbj
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  refine (q_early hβ0 hg0 hpow ?_ j le_rfl).2 hj
  have := mul_le_mul_of_nonneg_right hg (sq_nonneg (j : ℝ))
  nlinarith

/-- First point against a spiral point. -/
lemma slack_first {H m S u R μ : ℝ} (hH : 7 ≤ H) (hm : 0 < m) (hS : 0 ≤ S) (hu : 2 / 5 ≤ u) (hR0 : 0 ≤ R) (hR : R ≤ 1 / 40)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 1000) (h : 40 * H ^ 2 ≤ S ∨ 16 * H ≤ m) :
    H * (m + H) + R * (m + H) + 2 * μ * R ^ 2 ≤ u / 2 * m ^ 2 + S := by
  have h1 : 1 / 5 * m ^ 2 ≤ u / 2 * m ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg m)
  have h2 : R * (m + H) ≤ 1 / 40 * (m + H) := mul_le_mul_of_nonneg_right hR (by linarith)
  have h3 : 2 * μ * R ^ 2 ≤ 1 := by nlinarith [mul_le_mul hμ (pow_le_pow_left₀ hR0 hR 2) (sq_nonneg R) (by norm_num)]
  rcases h with h | h
  · nlinarith [sq_nonneg (m - 3 * H)]
  · nlinarith [mul_le_mul_of_nonneg_left h hm.le]

/-- A spiral point against the first point. -/
lemma slack_back {H m S u R μ : ℝ} (hH : 7 ≤ H) (hm : 1 ≤ m) (hS : 0 ≤ S) (hu : 2 / 5 ≤ u) (hR0 : 0 ≤ R) (hR : R ≤ 0.021 * m)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 1000) (h : 40 * H ^ 2 ≤ S ∨ 32 * H ≤ m) :
    u / 2 * m ^ 2 + (4 * m * H - u * m ^ 2) + R * (m + H) + 2 * μ * R ^ 2 ≤ S := by
  have h1 : 1 / 5 * m ^ 2 ≤ u / 2 * m ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg m)
  have h2 : R * (m + H) ≤ 0.021 * m * (m + H) := mul_le_mul_of_nonneg_right hR (by linarith)
  have h3 : 2 * μ * R ^ 2 ≤ 1 / 500 * (0.021 * m) ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ hR0 hR 2) (sq_nonneg R) (by norm_num)
  rcases h with h | h
  · nlinarith [sq_nonneg (m - 11 * H)]
  · nlinarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ m)]

/-- Two different powers of `ρ` whose exponents agree modulo `K ≥ 4` are well separated. -/
lemma pow_gap {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 4.2) {K i j : ℕ} (hK : 4 ≤ K) (hij : i ≠ j) (hmod : (j + (K - 1) * i) % K = 0) :
    γ / 13 * (1 + γ / 32) ^ i ≤ |(1 + γ / 32) ^ j - (1 + γ / 32) ^ i| := by
  set ρ : ℝ := 1 + γ / 32 with hρ
  have hρ1 : 1 ≤ ρ := by rw [hρ]; linarith
  have key : ∀ m n : ℕ, m + 4 ≤ n → ρ ^ m * (1 + γ / 8) ≤ ρ ^ n := by
    intro m n hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have h1 := one_add_mul_le_pow (by linarith : -2 ≤ γ / 32) 4
    have h2 : 1 ≤ ρ ^ d := one_le_pow₀ hρ1
    have h3 : 0 < ρ ^ m := by positivity
    have h4 : 1 + γ / 8 ≤ ρ ^ 4 := by rw [hρ]; push_cast at h1; linarith
    rw [pow_add, pow_add]
    calc ρ ^ m * (1 + γ / 8) ≤ ρ ^ m * ρ ^ 4 := mul_le_mul_of_nonneg_left h4 h3.le
      _ ≤ ρ ^ m * ρ ^ 4 * ρ ^ d := le_mul_of_one_le_right (by positivity) h2
  have hdvd : K ∣ j + (K - 1) * i := Nat.dvd_of_mod_eq_zero hmod
  have hcases : i + 4 ≤ j ∨ j + 4 ≤ i := by
    obtain ⟨c, hc⟩ := hdvd
    have hc' : (j : ℤ) - i = K * (c - i) := by
      have h1 : ((j + (K - 1) * i : ℕ) : ℤ) = ((K * c : ℕ) : ℤ) := by rw [hc]
      push_cast [Nat.cast_sub (by omega : 1 ≤ K)] at h1
      linarith
    have hne : (c : ℤ) - i ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hc'; exact hij (by omega)
    have hK' : (4 : ℤ) ≤ K := by exact_mod_cast hK
    rcases lt_or_gt_of_ne hne with h | h
    · right
      have : (K : ℤ) * (c - i) ≤ K * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · left
      have : (K : ℤ) * 1 ≤ K * (c - i) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  have hi : 0 < ρ ^ i := by positivity
  have hj : 0 < ρ ^ j := by positivity
  rcases hcases with h | h
  · have h1 := key i j h
    have h2 := le_abs_self (ρ ^ j - ρ ^ i)
    have h3 : 0 < γ * ρ ^ i := by positivity
    linarith
  · have h1 := key j i h
    have h2 := neg_abs_le (ρ ^ j - ρ ^ i)
    have h3 : γ / 13 * ρ ^ i * (1 + γ / 8) ≤ (ρ ^ i - ρ ^ j) * (1 + γ / 8) := by
      have h4 : γ / 13 * ρ ^ i * (1 + γ / 8) ≤ γ / 8 * ρ ^ i := by
        have : γ / 13 * (1 + γ / 8) ≤ γ / 8 := by nlinarith
        calc _ = γ / 13 * (1 + γ / 8) * ρ ^ i := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right this hi.le
      linarith
    have h5 := le_of_mul_le_mul_right h3 (by linarith)
    linarith

lemma inner_rot {x y v : ℂ} (hv : ‖v‖ = 1) : ⟪x * v, y * v⟫_ℝ = ⟪x, y⟫_ℝ := by
  have h : v.re ^ 2 + v.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq v
    rw [hv, Complex.normSq_apply] at this; linarith
  rw [inner_eq, inner_eq]
  simp only [Complex.mul_re, Complex.mul_im]
  linear_combination (x.re * y.re + x.im * y.im) * h

end Tuning.Const
