import Scalar
import Mathlib.Tactic.IntervalCases

/-! Heavy ball from rest on a one-dimensional quadratic: lower bounds for every single iterate. -/

namespace Tuning

/-- Heavy ball from rest at `1` with momentum `β` on a quadratic; `g` is step times curvature. -/
def q (β g : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | (t + 2) => (1 + β - g) * q β g (t + 1) - β * q β g t

lemma q_two (β g : ℝ) (t : ℕ) : q β g (t + 2) = (1 + β - g) * q β g (t + 1) - β * q β g t := rfl

lemma hb_quad {E : Type*} [AddCommGroup E] [Module ℝ E] (l β γ : ℝ) (a : E) (t : ℕ) :
    hb (fun x : E => l • x) β γ a a t = q β (γ * l) t • a := by
  have : ∀ t, hb (fun x : E => l • x) β γ a a t = q β (γ * l) t • a ∧
      hb (fun x : E => l • x) β γ a a (t + 1) = q β (γ * l) (t + 1) • a := by
    intro t
    induction t with
    | zero => simp [hb, q]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show hb (fun x : E => l • x) β γ a a (n + 2) = q β (γ * l) (n + 2) • a
      simp only [hb]
      rw [ih.1, ih.2, q_two]
      module
  exact (this t).1

/-- Nonnegative momentum, nonpositive step: the iterates grow. -/
lemma q_neg_step {β g : ℝ} (hβ : 0 ≤ β) (hg : g ≤ 0) (t : ℕ) : 1 ≤ q β g t := by
  have : ∀ t, 1 ≤ q β g t ∧ q β g t ≤ q β g (t + 1) := by
    intro t
    induction t with
    | zero => simp [q]
    | succ n ih =>
      refine ⟨ih.1.trans ih.2, ?_⟩
      show _ ≤ q β g (n + 2)
      rw [q_two]
      nlinarith [mul_nonneg hβ (sub_nonneg.2 ih.2), mul_nonneg (neg_nonneg.2 hg) (by linarith [ih.1, ih.2] : 0 ≤ q β g (n + 1))]
  exact (this t).1

/-- Large steps: no iterate is closer than the start. -/
lemma q_big {β g : ℝ} (h : 1 + |β| ≤ |1 + β - g|) (t : ℕ) : 1 ≤ |q β g t| := by
  have : ∀ t, 1 ≤ |q β g t| ∧ |q β g t| ≤ |q β g (t + 1)| := by
    intro t
    induction t with
    | zero => simp [q]
    | succ n ih =>
      refine ⟨ih.1.trans ih.2, ?_⟩
      show _ ≤ |q β g (n + 2)|
      rw [q_two]
      have h1 := abs_sub_abs_le_abs_sub ((1 + β - g) * q β g (n + 1)) (β * q β g n)
      rw [abs_mul, abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right h (abs_nonneg (q β g (n + 1)))
      have h3 := mul_le_mul_of_nonneg_left ih.2 (abs_nonneg β)
      linarith
  exact (this t).1

/-- A slow real mode. -/
lemma q_slow {β g ρ : ℝ} (hβ : 0 ≤ β) (h0 : 0 < ρ) (h1 : ρ ≤ 1) (h : ρ ^ 2 - (1 + β - g) * ρ + β ≤ 0) (t : ℕ) :
    ρ ^ t ≤ q β g t := by
  have : ∀ t, ρ ^ t ≤ q β g t ∧ ρ * q β g t ≤ q β g (t + 1) := by
    intro t
    induction t with
    | zero => simp [q, h1]
    | succ n ih =>
      have a1 : ρ ^ (n + 1) ≤ q β g (n + 1) := by
        rw [pow_succ, mul_comm]
        exact (mul_le_mul_of_nonneg_left ih.1 h0.le).trans ih.2
      refine ⟨a1, ?_⟩
      show _ ≤ q β g (n + 2)
      rw [q_two]
      have a2 : 0 ≤ q β g (n + 1) := (pow_pos h0 _).le.trans a1
      have a3 : β * (ρ * q β g n) ≤ β * q β g (n + 1) := mul_le_mul_of_nonneg_left ih.2 hβ
      have a4 : ρ * (ρ * q β g (n + 1)) ≤ ρ * ((1 + β - g) * q β g (n + 1) - β * q β g n) := by
        nlinarith
      exact le_of_mul_le_mul_left a4 h0
  exact (this t).1

/-- Early iterates have not moved: a ballistic bound, and monotonicity. -/
lemma q_early {β g : ℝ} (hβ : 0 ≤ β) (hg : 0 ≤ g) {T : ℕ} (hT : ∀ s ≤ T, β ^ s ≤ 3) (hg1 : 3 * g * (T : ℝ) ^ 2 ≤ 1) :
    ∀ t ≤ T, 1 - 3 * g * (t : ℝ) ^ 2 ≤ q β g t ∧ (2 ≤ t → q β g t ≤ 1 - g) := by
  -- partial sums of the powers of β
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℕ → ℝ, S 0 = 0 ∧ ∀ s, S (s + 1) = β * S s + 1 :=
    ⟨fun s => ∑ i ∈ Finset.range s, β ^ i, by simp, fun s => by
      show ∑ i ∈ Finset.range (s + 1), β ^ i = β * ∑ i ∈ Finset.range s, β ^ i + 1
      rw [Finset.sum_range_succ', Finset.mul_sum]; simp [pow_succ, mul_comm]⟩
  have hSs : ∀ s, S s = ∑ i ∈ Finset.range s, β ^ i := by
    intro s
    induction s with
    | zero => simp [hS0]
    | succ n ih => rw [hS, ih, Finset.sum_range_succ', Finset.mul_sum]; simp [pow_succ, mul_comm]
  have hSb : ∀ s ≤ T, S s ≤ 3 * s := by
    intro s hs
    rw [hSs]
    calc ∑ i ∈ Finset.range s, β ^ i ≤ ∑ _i ∈ Finset.range s, (3 : ℝ) :=
          Finset.sum_le_sum fun i hi => hT i (by have := Finset.mem_range.1 hi; omega)
      _ = 3 * s := by simp [mul_comm]
  have hSn : ∀ s, 0 ≤ S s := fun s => by rw [hSs]; positivity
  have key : ∀ t, t + 1 ≤ T → (1 - 3 * g * (t : ℝ) ^ 2 ≤ q β g t ∧ q β g t ≤ 1) ∧
      0 ≤ q β g t - q β g (t + 1) ∧ q β g t - q β g (t + 1) ≤ g * S t := by
    intro t
    induction t with
    | zero => intro _; simp [q, hS0]
    | succ n ih =>
      intro hn
      obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih (by omega)
      have b1 := hSb n (by omega)
      have b2 : g * S n ≤ g * (3 * n) := mul_le_mul_of_nonneg_left b1 hg
      have hnT : ((n + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast (by omega : n + 1 ≤ T)
      have c1 : 1 - 3 * g * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ q β g (n + 1) := by
        push_cast
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [mul_nonneg hg hn0]
      have c2 : q β g (n + 1) ≤ 1 := by linarith
      have c3 : 0 ≤ q β g (n + 1) := by
        have : 3 * g * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 3 * g * (T : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnT 2) (by linarith)
        linarith
      have c4 : q β g (n + 1) - q β g (n + 1 + 1) = β * (q β g n - q β g (n + 1)) + g * q β g (n + 1) := by
        show _ - q β g (n + 2) = _
        rw [q_two]; ring
      refine ⟨⟨c1, c2⟩, ?_, ?_⟩
      · rw [c4]; exact add_nonneg (mul_nonneg hβ i3) (mul_nonneg hg c3)
      · rw [c4, hS]
        have d1 := mul_le_mul_of_nonneg_left i4 hβ
        have d2 := mul_le_mul_of_nonneg_left c2 hg
        linarith
  intro t ht
  have mono : ∀ t, t + 2 ≤ T → q β g (t + 2) ≤ 1 - g := by
    intro t
    induction t with
    | zero => intro _; show q β g (0 + 2) ≤ _; rw [q_two]; simp [q]; linarith
    | succ n ih =>
      intro hn
      have := (key (n + 2) (by omega)).2.1
      have h2 := ih (by omega)
      show q β g (n + 2 + 1) ≤ _
      linarith
  constructor
  · rcases t with _ | n
    · simp [q]
    · obtain ⟨⟨i1, i2⟩, i3, i4⟩ := key n ht
      have b1 := hSb n (by omega)
      have b2 : g * S n ≤ g * (3 * n) := mul_le_mul_of_nonneg_left b1 hg
      push_cast
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_nonneg hg hn0]
  · intro h2
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
    exact mono n ht

set_option maxHeartbeats 2000000 in
/-- Momentum above one, step small against it: of the two curvatures `g` and `16 g` one is always far from zero. -/
lemma q_pair_big {b g : ℝ} (hb : 0 < b) (hg : 0 ≤ g) (h : 32 * g * (2 + b) ≤ b ^ 2) (t : ℕ) :
    1 / 4 ≤ |q (1 + b) g t| ∨ 1 / 4 ≤ |q (1 + b) (16 * g) t| := by
  set Z : ℕ → ℝ := fun t => 1 - q (1 + b) (16 * g) t with hZ
  set X : ℕ → ℝ := fun t => 1 - q (1 + b) g t with hX
  have rZ : ∀ t, Z (t + 2) - Z (t + 1) = (1 + b) * (Z (t + 1) - Z t) + 16 * g * (1 - Z (t + 1)) := by
    intro t; simp only [hZ]; rw [q_two]; ring
  have rX : ∀ t, X (t + 2) - X (t + 1) = (1 + b) * (X (t + 1) - X t) + g * (1 - X (t + 1)) := by
    intro t; simp only [hX]; rw [q_two]; ring
  clear_value X Z
  obtain ⟨s, hs⟩ : ∃ s, s = b / (2 * (1 + b)) := ⟨_, rfl⟩
  have hs' : s * (2 * (1 + b)) = b := by rw [hs]; field_simp
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 / 2 := by nlinarith
  have hbs : 16 * g ≤ b * s := by
    have : b * s * (2 * (1 + b)) = b ^ 2 := by rw [mul_assoc, hs']; ring
    have h2 : 16 * g * (2 * (1 + b)) ≤ b * s * (2 * (1 + b)) := by rw [this]; nlinarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  -- growth of Z
  have key1 : s ≤ (1 - s) * ((1 + b) * s - 16 * g) := by
    have e1 : (1 - s) * (2 * (1 + b)) = 2 + b := by linear_combination -hs'
    have e2 : (1 + b) * s = b / 2 := by linarith
    have h3 : s * (2 * (1 + b)) ≤ (1 - s) * ((1 + b) * s - 16 * g) * (2 * (1 + b)) := by
      calc s * (2 * (1 + b)) = b := hs'
        _ ≤ (2 + b) * (b / 2 - 16 * g) := by nlinarith
        _ = _ := by rw [← e1, e2]; ring
    exact le_of_mul_le_mul_right h3 (by positivity)
  have IZ : ∀ t, 0 ≤ Z (t + 1) ∧ s * Z (t + 2) ≤ Z (t + 2) - Z (t + 1) := by
    intro t
    induction t with
    | zero =>
      have z1 : Z 1 = 0 := by simp [hZ, q]
      have z0 : Z 0 = 0 := by simp [hZ, q]
      have z2 : Z 2 = 16 * g := by have := rZ 0; simp only [zero_add] at this; rw [z1, z0] at this; linarith
      simp only [zero_add]
      rw [z1, z2]
      exact ⟨le_refl _, by nlinarith⟩
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih
      have j1 : 0 ≤ Z (n + 2) := by nlinarith
      refine ⟨j1, ?_⟩
      have h4 := rZ (n + 1)
      simp only [show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl] at h4 ⊢
      set V := Z (n + 2) - Z (n + 1)
      set V' := Z (n + 3) - Z (n + 2)
      have h5 : ((1 + b) * s - 16 * g) * Z (n + 2) ≤ V' := by nlinarith
      have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 1 - s)
      have h7 := mul_le_mul_of_nonneg_right key1 j1
      have h8 : Z (n + 3) = Z (n + 2) + V' := by simp only [V']; ring
      rw [h8]; nlinarith
  -- comparison of X and Z
  have main : ∀ t, 0 ≤ X (t + 1) ∧ (5 / 4 < Z (t + 1) ∨
      (Z (t + 1) ≤ 5 / 4 ∧ 4 * X (t + 1) ≤ Z (t + 1) ∧ 4 * (X (t + 1) - X t) ≤ Z (t + 1) - Z t ∧ 0 ≤ X (t + 1) - X t) ∨
      (Z (t + 1) ≤ 5 / 4 ∧ 2 * X (t + 1) ≤ Z (t + 1) ∧
        3 / 8 * s ≤ (Z (t + 1) - Z t) - 2 * (X (t + 1) - X t) ∧ 0 ≤ X (t + 1) - X t)) ∨ 5 / 4 < Z (t + 1) := by
    intro t
    induction t with
    | zero =>
      left
      have z1 : Z 1 = 0 := by simp [hZ, q]
      have z0 : Z 0 = 0 := by simp [hZ, q]
      have x1 : X 1 = 0 := by simp [hX, q]
      have x0 : X 0 = 0 := by simp [hX, q]
      simp only [zero_add]
      rw [z1, z0, x1, x0]
      exact ⟨le_refl _, Or.inr (Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)⟩
    | succ n ih =>
      simp only [show n + 1 + 1 = n + 2 from rfl]
      have hZmono : Z (n + 1) ≤ Z (n + 2) := by
        obtain ⟨i1, i2⟩ := IZ n
        have : 0 ≤ Z (n + 2) := by nlinarith
        nlinarith
      by_cases hbig : 5 / 4 < Z (n + 2)
      · exact Or.inr hbig
      push_neg at hbig
      have hsm : Z (n + 1) ≤ 5 / 4 := hZmono.trans hbig
      left
      have hZ1 := (IZ n).1
      have r1 := rZ n
      have r2 := rX n
      rcases ih with ⟨hx0, h1 | ⟨-, a1, a2, a3⟩ | ⟨-, a1, a2, a3⟩⟩ | h1
      · linarith
      · -- first phase
        have vx : 0 ≤ X (n + 2) - X (n + 1) := by
          rw [r2]
          have : X (n + 1) ≤ 1 := by linarith
          exact add_nonneg (mul_nonneg (by linarith) a3) (mul_nonneg hg (by linarith))
        by_cases h34 : Z (n + 1) ≤ 3 / 4
        · refine ⟨by linarith, Or.inr (Or.inl ⟨hbig, ?_, ?_, vx⟩)⟩
          · have : 4 * (X (n + 2) - X (n + 1)) ≤ Z (n + 2) - Z (n + 1) := by
              rw [r1, r2]
              have b1 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ 1 + b)
              have b2 : 0 ≤ g * (16 * (1 - Z (n + 1)) - 4 * (1 - X (n + 1))) := mul_nonneg hg (by linarith)
              linarith
            linarith
          · rw [r1, r2]
            have b1 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ 1 + b)
            have b2 : 0 ≤ g * (16 * (1 - Z (n + 1)) - 4 * (1 - X (n + 1))) := mul_nonneg hg (by linarith)
            linarith
        · push_neg at h34
          -- Z passed 3/4 : its velocity is at least (3/4) s
          have hv : 3 / 4 * s ≤ Z (n + 1) - Z n := by
            rcases n with _ | m
            · exfalso
              have z1 : Z 1 = 0 := by simp [hZ, q]
              simp only [zero_add] at h34; linarith
            · have := (IZ m).2
              simp only [show m + 1 + 1 = m + 2 from rfl] at h34 ⊢
              nlinarith
          have hw : 3 / 8 * s ≤ (Z (n + 1) - Z n) - 2 * (X (n + 1) - X n) := by linarith
          have hw' : 3 / 8 * s ≤ (Z (n + 2) - Z (n + 1)) - 2 * (X (n + 2) - X (n + 1)) := by
            rw [r1, r2]
            have b1 := mul_le_mul_of_nonneg_left hw hb.le
            have b2 : -(6 * g) ≤ g * (16 * (1 - Z (n + 1)) - 2 * (1 - X (n + 1))) := by
              have : g * (-6) ≤ g * (16 * (1 - Z (n + 1)) - 2 * (1 - X (n + 1))) :=
                mul_le_mul_of_nonneg_left (by linarith) hg
              linarith
            nlinarith
          exact ⟨by linarith, Or.inr (Or.inr ⟨hbig, by linarith, hw', vx⟩)⟩
      · have vx : 0 ≤ X (n + 2) - X (n + 1) := by
          rw [r2]
          have : X (n + 1) ≤ 1 := by linarith
          exact add_nonneg (mul_nonneg (by linarith) a3) (mul_nonneg hg (by linarith))
        have hw' : 3 / 8 * s ≤ (Z (n + 2) - Z (n + 1)) - 2 * (X (n + 2) - X (n + 1)) := by
          rw [r1, r2]
          have b1 := mul_le_mul_of_nonneg_left a2 hb.le
          have b2 : -(6 * g) ≤ g * (16 * (1 - Z (n + 1)) - 2 * (1 - X (n + 1))) := by
            have : g * (-6) ≤ g * (16 * (1 - Z (n + 1)) - 2 * (1 - X (n + 1))) :=
              mul_le_mul_of_nonneg_left (by linarith) hg
            linarith
          nlinarith
        exact ⟨by linarith, Or.inr (Or.inr ⟨hbig, by linarith, hw', vx⟩)⟩
      · linarith
  rcases t with _ | n
  · left; simp [q]; norm_num
  have e1 : q (1 + b) g (n + 1) = 1 - X (n + 1) := by simp only [hX]; ring
  have e2 : q (1 + b) (16 * g) (n + 1) = 1 - Z (n + 1) := by simp only [hZ]; ring
  rw [e1, e2]
  have big : 5 / 4 < Z (n + 1) → 1 / 4 ≤ |1 - Z (n + 1)| := fun h => by
    rw [abs_of_nonpos (by linarith)]; linarith
  have small : X (n + 1) ≤ 5 / 8 → 1 / 4 ≤ |1 - X (n + 1)| := fun h => by
    rw [abs_of_nonneg (by linarith)]; linarith
  rcases main n with ⟨hx0, h1 | ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩⟩ | h1
  · exact Or.inr (big h1)
  · exact Or.inl (small (by linarith))
  · exact Or.inl (small (by linarith))
  · exact Or.inr (big h1)

end Tuning
