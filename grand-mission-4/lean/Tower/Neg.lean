import Tower.QuadNeg
import Mathlib.Data.Complex.ExponentialBounds

/-! Negative momentum, single steps: of the curvatures `μ`, `16 μ`, `1` one keeps the iterate away from zero at step `t ≤ κ²`. -/

namespace Tuning

lemma q_pos {B c g : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (h : 1 ≤ c + B) (hg : 1 + -B - g = c) (t : ℕ) : 1 ≤ q (-B) g t := by
  have : ∀ t, 1 ≤ q (-B) g t ∧ 1 ≤ q (-B) g (t + 1) := by
    intro t
    induction t with
    | zero => simp [q]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show 1 ≤ q (-B) g (n + 2)
      rw [q_two, hg]
      nlinarith [mul_le_mul_of_nonneg_left ih.1 hB, mul_le_mul_of_nonneg_left ih.2 hc]
  exact (this t).1

/-- larger difference, same product -/
lemma roots_mono {r S r' S' : ℝ} (r0 : 0 < r) (S0 : 0 < S) (r0' : 0 < r') (S0' : 0 < S') (h : r * S = r' * S') (hd : S - r ≤ S' - r') : r' ≤ r ∧ S ≤ S' := by
  constructor
  · by_contra hh
    push_neg at hh
    have : S < S' := by linarith
    nlinarith
  · by_contra hh
    push_neg at hh
    have : r < r' := by
      by_contra h2; push_neg at h2; nlinarith
    linarith

/-- two values of the form `X - Y`, `X' - Y'` cannot both be small if the second `Y` is much larger -/
lemma two_values {a b s s' X Y X' Y' p : ℝ} (hs : 0 < s) (hs' : 0 < s') (h1 : s * a = X - Y) (h2 : s' * b = X' - Y')
    (hX : s * p ≤ X) (hp : 0 ≤ p) (hss : s' ≤ 2 * s) (hX' : X' ≤ 3 / 2 * X) (hY : Y ≤ X / 2 ∨ 5 / 2 * X ≤ Y' ) : 1 / 2 * p ≤ |a| ∨ 1 / 2 * p ≤ |b| := by
  rcases hY with h | h
  · left
    refine le_trans ?_ (le_abs_self a)
    have : s * (1 / 2 * p) ≤ s * a := by rw [h1]; linarith
    exact le_of_mul_le_mul_left this hs
  · right
    refine le_trans ?_ (neg_abs_le b |> fun h => by linarith [neg_abs_le b, le_abs_self (-b), abs_neg b] : -b ≤ |b|)
    have : s' * (1 / 2 * p) ≤ s' * (-b) := by
      have e1 : s' * (1 / 2 * p) ≤ 2 * s * (1 / 2 * p) := mul_le_mul_of_nonneg_right hss (by linarith)
      have e2 : s' * (-b) = Y' - X' := by linarith
      rw [e2]; linarith
    exact le_of_mul_le_mul_left this hs'

lemma pow_eight {u : ℝ} (hu : 0 ≤ u) {t : ℕ} (ht : 100 ≤ t) : (u * t / 9) ^ 8 ≤ (1 + u) ^ (t - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, m = (t - 1) / 8 := ⟨_, rfl⟩
  have h1 : t ≤ 9 * m := by omega
  have h2 : m * 8 ≤ t - 1 := by omega
  have h3 := one_add_mul_le_pow (by linarith : -2 ≤ u) m
  have h1' : (t : ℝ) ≤ 9 * m := by exact_mod_cast h1
  have h4 : u * t / 9 ≤ (1 + u) ^ m := by
    have := mul_le_mul_of_nonneg_left h1' hu
    linarith
  calc (u * t / 9) ^ 8 ≤ ((1 + u) ^ m) ^ 8 := pow_le_pow_left₀ (by positivity) h4 8
    _ = (1 + u) ^ (m * 8) := by rw [pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) h2

set_option maxHeartbeats 1600000 in
theorem neg_single {μ : ℝ} (h0 : 0 < μ) (hμ : μ ≤ 1 / 100000) {B γ : ℝ} (hB : 0 < B) (t : ℕ) (ht : t * μ ^ 2 ≤ 1) :
    1 / 2 * (1 - 4 * μ) ^ t ≤ |q (-B) (γ * μ) t| ∨ 1 / 2 * (1 - 4 * μ) ^ t ≤ |q (-B) (γ * (16 * μ)) t| ∨ 1 ≤ |q (-B) (γ * 1) t| := by
  rcases le_or_lt 2 γ with h2 | h2
  · right; right
    exact q_big (β := -B) (g := γ * 1) (by
      rw [abs_neg, abs_of_pos hB, mul_one, abs_of_nonpos (by linarith)]; linarith) t
  have hp1 : (1 - 4 * μ) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hp0 : 0 ≤ (1 - 4 * μ) ^ t := pow_nonneg (by linarith) t
  have e16 : γ * (16 * μ) = 16 * (γ * μ) := by ring
  rcases le_or_lt γ 0 with h3 | h3
  · -- ascent steps
    rcases le_or_lt 0 (1 + -B - γ) with h6 | h6
    · right; right
      have := q_pos (B := B) (c := 1 + -B - γ) (g := γ * 1) hB.le h6 (by linarith) (by ring) t
      rw [abs_of_nonneg (by linarith)]; exact this
    rcases h3.lt_or_eq with h3 | rfl
    swap
    · left
      have h7 : q (-B) (0 * μ) t = 1 := by
        have : ∀ t, q (-B) (0 * μ) t = 1 ∧ q (-B) (0 * μ) (t + 1) = 1 := by
          intro t
          induction t with
          | zero => simp [q]
          | succ n ih => refine ⟨ih.2, ?_⟩; rw [q_two, ih.1, ih.2]; ring
        exact (this t).1
      rw [h7, abs_one]; linarith
    obtain ⟨G, rfl⟩ : ∃ G, γ = -G := ⟨-γ, by ring⟩
    have G0 : 0 < G := by linarith
    have GB : G < B - 1 := by linarith
    have Gμ : 0 < G * μ := mul_pos G0 h0
    have Gμ2 : G * μ ≤ (1 + B) * μ := mul_le_mul_of_nonneg_right (by linarith) h0.le
    obtain ⟨r, S, r0, S0, rS, rs, e, hr⟩ := neg_roots (g := -G * μ) (ε := μ) hB h0.le (by linarith) (by linarith) (by linarith)
    obtain ⟨r', S', r0', S0', rS', rs', e', hr'⟩ := neg_roots (g := 16 * (-G * μ)) (ε := 16 * μ) hB (by linarith) (by linarith) (by linarith) (by linarith)
    have q1 := q_formula (β := -B) (g := -G * μ) rs (by linarith) t
    have q2 := q_formula (β := -B) (g := 16 * (-G * μ)) rs' (by linarith) t
    obtain ⟨m1, m2⟩ := roots_mono r0' S0' r0 S0 (by rw [rS, rS']) (by linarith)
    have r1 : 1 < r := by
      refine lt_of_not_le fun hh => ?_
      have := mul_nonneg (by linarith : 0 ≤ 1 - r) (by linarith : 0 ≤ 1 + S)
      linarith
    have r2 : r ≤ 1 + 2 * μ := by linarith [(abs_le.1 hr).1]
    have r2' : r' ≤ 1 + 32 * μ := by linarith [(abs_le.1 hr').1]
    have hSG : 99 / 100 * G ≤ S := by
      have : G * μ ≤ G * (1 / 100000) := mul_le_mul_of_nonneg_left hμ G0.le
      linarith
    have S1 : 1 < S := by
      have : G * μ ≤ G * (1 / 100000) := mul_le_mul_of_nonneg_left hμ G0.le
      linarith
    have hpr : (1 - 4 * μ) ^ t ≤ r ^ t := hp1.trans (one_le_pow₀ r1.le)
    rw [e16]
    rcases Nat.even_or_odd t with hev | hodd
    · left
      rw [hev.neg_pow] at q1
      have hSt : 0 < S ^ t := by positivity
      have k1 : (r + S) * (1 / 2 * (1 - 4 * μ) ^ t) ≤ (r + S) * q (-B) (-G * μ) t := by
        rw [q1]
        have k2 : 0 ≤ S ^ t * (r - 1) := mul_nonneg hSt.le (by linarith)
        have k3 : (r + S) * (1 / 2 * (1 - 4 * μ) ^ t) ≤ (1 + S) * r ^ t := by
          have a1 : (r + S) * (1 / 2 * (1 - 4 * μ) ^ t) ≤ (r + S) * (1 / 2 * r ^ t) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have a2 : (r + S) * (1 / 2) ≤ 1 + S := by linarith
          have := mul_le_mul_of_nonneg_right a2 (by positivity : 0 ≤ r ^ t)
          linarith
        linarith
      exact (le_of_mul_le_mul_left k1 (by linarith)).trans (le_abs_self _)
    · rw [hodd.neg_pow] at q1 q2
      have hrt : 0 < r ^ t := by positivity
      have hSt : 0 < S ^ t := by positivity
      have hXX : (r + S) * r ^ t ≤ 2 * ((1 + S) * r ^ t) := by
        have := mul_le_mul_of_nonneg_right (by linarith : r + S ≤ 2 * (1 + S)) hrt.le
        linarith
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      by_cases hA : 64 * (G * μ * t) ≤ S
      · -- the two curvatures are comparable except for the factor 16
        have hSS : S * (1 - 15 * (G * μ) / S) ≤ S' := by
          have : S * (1 - 15 * (G * μ) / S) = S - 15 * (G * μ) := by field_simp
          rw [this]; linarith
        have hx0 : 0 ≤ 15 * (G * μ) / S := by positivity
        have hx1 : 15 * (G * μ) / S ≤ 1 := by
          rw [div_le_one S0]
          have : G * μ ≤ G * (1 / 100000) := mul_le_mul_of_nonneg_left hμ G0.le
          linarith
        have hxt : t * (15 * (G * μ) / S) ≤ 1 / 4 := by
          rw [mul_div_assoc', div_le_iff₀ S0]; linarith
        have hpow : 3 / 4 * S ^ t ≤ S' ^ t := by
          have a1 := one_add_mul_le_pow (by linarith : -2 ≤ -(15 * (G * μ) / S)) t
          have a2 : (S * (1 - 15 * (G * μ) / S)) ^ t ≤ S' ^ t := pow_le_pow_left₀ (mul_nonneg S0.le (by linarith)) hSS t
          rw [mul_pow] at a2
          have a3 : 3 / 4 ≤ (1 - 15 * (G * μ) / S) ^ t := by rw [← sub_eq_add_neg] at a1; linarith
          have := mul_le_mul_of_nonneg_left a3 hSt.le
          linarith
        have hr'r : r' ≤ r * (1 + 17 * (G * μ) / S) := by
          have a1 : (r' - 1) * (1 + S') = 16 * (G * μ) := by linarith
          have a2 : S * (19 / 20) ≤ S' := by
            have : G * μ ≤ G * (1 / 100000) := mul_le_mul_of_nonneg_left hμ G0.le
            linarith
          have a3 : (r' - 1) * S ≤ 17 * (G * μ) := by
            have := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ r' - 1)
            linarith
          have a4 : r' - 1 ≤ 17 * (G * μ) / S := by rw [le_div_iff₀ S0]; exact a3
          have a5 : 0 ≤ 17 * (G * μ) / S := by positivity
          have := mul_le_mul_of_nonneg_right r1.le (by linarith : 0 ≤ 1 + 17 * (G * μ) / S)
          linarith
        have hrpow : r' ^ t ≤ 3 / 2 * r ^ t := by
          have a1 : r' ^ t ≤ (r * (1 + 17 * (G * μ) / S)) ^ t := pow_le_pow_left₀ r0'.le hr'r t
          rw [mul_pow] at a1
          have a2 : (1 + 17 * (G * μ) / S) ^ t ≤ 3 / 2 := by
            have b1 : (1 + 17 * (G * μ) / S) ^ t ≤ (Real.exp (17 * (G * μ) / S)) ^ t :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (17 * (G * μ) / S)]) t
            have b2 : t * (17 * (G * μ) / S) ≤ 1 / 3 := by
              rw [mul_div_assoc', div_le_iff₀ S0]; linarith
            have b3 : Real.exp (1 / 3) ≤ 3 / 2 := by
              have c1 : Real.exp (1 / 3) ^ 3 ≤ (3 / 2) ^ 3 := by
                rw [← Real.exp_nat_mul]; norm_num
                linarith [Real.exp_one_lt_d9]
              exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) c1
            calc _ ≤ _ := b1
              _ = Real.exp (t * (17 * (G * μ) / S)) := by rw [Real.exp_nat_mul]
              _ ≤ Real.exp (1 / 3) := Real.exp_le_exp.2 b2
              _ ≤ _ := b3
          have := mul_le_mul_of_nonneg_left a2 hrt.le
          linarith
        have hY' : 12 * (S ^ t * (r - 1)) ≤ S' ^ t * (r' - 1) := by
          have a1 : 16 * (r - 1) ≤ r' - 1 := by
            have b1 : (r' - 1) * (1 + S') = 16 * ((r - 1) * (1 + S)) := by linarith
            have b2 : 16 * (r - 1) * (1 + S') ≤ 16 * (r - 1) * (1 + S) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            have b3 : 16 * (r - 1) * (1 + S') ≤ (r' - 1) * (1 + S') := by linarith
            exact le_of_mul_le_mul_right b3 (by linarith)
          have := mul_le_mul hpow a1 (by linarith) (by positivity)
          linarith
        have := two_values (a := q (-B) (-G * μ) t) (b := q (-B) (16 * (-G * μ)) t) (s := r + S) (s' := r' + S') (X := (1 + S) * r ^ t) (Y := S ^ t * (r - 1))
          (X' := (1 + S') * r' ^ t) (Y' := S' ^ t * (r' - 1)) (p := (1 - 4 * μ) ^ t) (by linarith) (by linarith) (by rw [q1]; ring) (by rw [q2]; ring)
          (by
            have a1 : (r + S) * (1 - 4 * μ) ^ t ≤ (1 + S) * r ^ t := by
              have b0 : 1 ≤ t := hodd.pos
              have b1 : (1 - 4 * μ) ^ t ≤ 1 - 4 * μ := pow_le_of_le_one (by linarith) (by linarith) (by omega)
              have b2 : (r + S) * (1 - 4 * μ) ^ t ≤ (r + S) * (1 - 4 * μ) := mul_le_mul_of_nonneg_left b1 (by linarith)
              have b3 : (1 + S) * 1 ≤ (1 + S) * r ^ t := mul_le_mul_of_nonneg_left (one_le_pow₀ r1.le) (by linarith)
              have b4 := mul_nonneg h0.le (by linarith : 0 ≤ r - 1)
              have b5 := mul_nonneg h0.le S0.le
              linarith
            exact a1) hp0 (by linarith)
          (by
            have a1 : (1 + S') * r' ^ t ≤ (1 + S) * (3 / 2 * r ^ t) := mul_le_mul (by linarith) hrpow (by positivity) (by linarith)
            linarith)
          (by
            rcases le_or_lt (S ^ t * (r - 1)) ((1 + S) * r ^ t / 2) with h | h
            · exact Or.inl h
            · right
              have : 0 ≤ (1 + S) * r ^ t := by positivity
              linarith)
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · -- late steps: the alternating mode has won
        push_neg at hA
        left
        have htS : S < 64 * (G * μ * t) := hA
        have t100 : 100 ≤ t := by
          refine le_of_not_lt fun hh => ?_
          have b1 : (t : ℝ) ≤ 100 := by exact_mod_cast hh.le
          have b2 : G * μ ≤ G * (1 / 100000) := mul_le_mul_of_nonneg_left hμ G0.le
          have b3 : G * μ * t ≤ G * (1 / 100000) * 100 := mul_le_mul b2 b1 ht0 (by positivity)
          linarith
        have ht1 : (100 : ℝ) ≤ t := by exact_mod_cast t100
        -- growth ratio
        have hR : r * (1 + 9 / 10 * G) ≤ S := by
          have b2 : G * μ ≤ G * (1 / 100000) := mul_le_mul_of_nonneg_left hμ G0.le
          have b3 : (r - 1) * (1 + 9 / 10 * G) ≤ (r - 1) * (1 + S) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          linarith
        have hpw : (9 / 10 * G * t / 9) ^ 8 ≤ (1 + 9 / 10 * G) ^ (t - 1) := pow_eight (by linarith) t100
        have hGt : 1 / (64 * μ) ≤ G * t := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hbig : 256 * (t : ℝ) * 4 ≤ (1 + 9 / 10 * G) ^ (t - 1) := by
          refine le_trans ?_ hpw
          have c1 : 1 / (640 * μ) ≤ 9 / 10 * G * t / 9 := by
            have : 1 / (640 * μ) = 1 / 10 * (1 / (64 * μ)) := by field_simp; ring
            rw [this]; linarith
          have c2 : (1 / (640 * μ)) ^ 8 ≤ (9 / 10 * G * t / 9) ^ 8 := pow_le_pow_left₀ (by positivity) c1 8
          refine le_trans ?_ c2
          have c3 : (t : ℝ) ≤ 1 / μ ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact ht
          have c4 : 256 * (1 / μ ^ 2) * 4 ≤ (1 / (640 * μ)) ^ 8 := by
            rw [div_pow, one_pow, mul_pow, ← sub_nonneg]
            have : 1 / (640 ^ 8 * μ ^ 8) - 256 * (1 / μ ^ 2) * 4 = (1 - 1024 * 640 ^ 8 * μ ^ 6) / (640 ^ 8 * μ ^ 8) := by field_simp; ring
            rw [this]
            apply div_nonneg _ (by positivity)
            have d1 : μ ^ 6 ≤ (1 / 100000) ^ 6 := pow_le_pow_left₀ h0.le hμ 6
            have d2 : 1024 * 640 ^ 8 * μ ^ 6 ≤ 1024 * 640 ^ 8 * (1 / 100000) ^ 6 := mul_le_mul_of_nonneg_left d1 (by norm_num)
            have d3 : (1024 * 640 ^ 8 * (1 / 100000) ^ 6 : ℝ) ≤ 1 := by norm_num
            linarith
          linarith [mul_le_mul_of_nonneg_left c3 (by norm_num : (0 : ℝ) ≤ 1024)]
        -- `S^t (r-1) ≥ 2 (1+S) r^t`
        have key : 2 * ((1 + S) * r ^ t) ≤ S ^ t * (r - 1) := by
          have d1 : (r - 1) * (1 + S) = G * μ := by linarith
          have d2 : (r * (1 + 9 / 10 * G)) ^ (t - 1) ≤ S ^ (t - 1) := pow_le_pow_left₀ (by positivity) hR (t - 1)
          rw [mul_pow] at d2
          have d3 : r ^ (t - 1) * (256 * (t : ℝ) * 4) ≤ S ^ (t - 1) := le_trans (mul_le_mul_of_nonneg_left hbig (by positivity)) d2
          have st : S ^ t = S ^ (t - 1) * S := by rw [← pow_succ]; congr 1; omega
          have rt : r ^ t = r ^ (t - 1) * r := by rw [← pow_succ]; congr 1; omega
          have rp : 0 < r ^ (t - 1) := by positivity
          have d4 : 2 * ((1 + S) * r ^ t) * (1 + S) ≤ S ^ t * (r - 1) * (1 + S) := by
            rw [st, rt]
            have f1 : S ^ (t - 1) * S * (r - 1) * (1 + S) = S ^ (t - 1) * (S * (G * μ)) := by rw [← d1]; ring
            rw [f1]
            have f2 : r ^ (t - 1) * (256 * (t : ℝ) * 4) * (S * (G * μ)) ≤ S ^ (t - 1) * (S * (G * μ)) := mul_le_mul_of_nonneg_right d3 (by positivity)
            refine le_trans ?_ f2
            have f3 : 2 * ((1 + S) * (r ^ (t - 1) * r)) * (1 + S) = r ^ (t - 1) * (2 * r * (1 + S) ^ 2) := by ring
            have f4 : r ^ (t - 1) * (256 * (t : ℝ) * 4) * (S * (G * μ)) = r ^ (t - 1) * (1024 * S * (G * μ * t)) := by ring
            rw [f3, f4]
            apply mul_le_mul_of_nonneg_left _ rp.le
            have f5 : (1 + S) ^ 2 ≤ 4 * (S * S) := by
              have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + S) (by linarith : 1 + S ≤ 2 * S) 2
              linarith
            have f6 : 2 * r * (1 + S) ^ 2 ≤ 2 * r * (4 * (S * S)) := mul_le_mul_of_nonneg_left f5 (by linarith)
            have f7 : 2 * r * (4 * (S * S)) ≤ 16 * S * S := by
              have := mul_le_mul_of_nonneg_right (by linarith : r ≤ 2) (mul_pos S0 S0).le
              linarith
            have f8 : 16 * S * S ≤ 16 * S * (64 * (G * μ * t)) := mul_le_mul_of_nonneg_left htS.le (by positivity)
            linarith
          exact le_of_mul_le_mul_right d4 (by linarith)
        have k1 : (r + S) * (1 / 2 * (1 - 4 * μ) ^ t) ≤ (r + S) * (-q (-B) (-G * μ) t) := by
          have : (r + S) * (-q (-B) (-G * μ) t) = S ^ t * (r - 1) - (1 + S) * r ^ t := by linarith
          rw [this]
          have a1 : (r + S) * (1 / 2 * (1 - 4 * μ) ^ t) ≤ (r + S) * (1 / 2 * r ^ t) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          linarith
        exact (le_of_mul_le_mul_left k1 (by linarith)).trans (neg_le_abs _)
  · -- descent steps
    have h4 : γ * μ ≤ 2 * μ := mul_le_mul_of_nonneg_right h2.le h0.le
    have g0 : 0 < γ * μ := mul_pos h3 h0
    obtain ⟨r, S, r0, S0, rS, rs, e, hr⟩ := neg_roots (g := γ * μ) (ε := 2 * μ) hB (by linarith) (by linarith) (by linarith [show 0 ≤ 2 * μ * (1 + B) by positivity]) h4
    obtain ⟨r', S', r0', S0', rS', rs', e', hr'⟩ := neg_roots (g := 16 * (γ * μ)) (ε := 32 * μ) hB (by linarith) (by linarith) (by linarith [show 0 ≤ 32 * μ * (1 + B) by positivity]) (by linarith)
    have q1 := q_formula (β := -B) (g := γ * μ) rs (by linarith) t
    have q2 := q_formula (β := -B) (g := 16 * (γ * μ)) rs' (by linarith) t
    obtain ⟨m1, m2⟩ := roots_mono r0 S0 r0' S0' (by rw [rS, rS']) (by linarith)
    have r1 : r ≤ 1 := by
      refine le_of_not_lt fun hh => ?_
      have := mul_neg_of_neg_of_pos (by linarith : 1 - r < 0) (by linarith : 0 < 1 + S)
      linarith
    have r2 : 1 - 4 * μ ≤ r := by linarith [(abs_le.1 hr).2]
    have hpr : (1 - 4 * μ) ^ t ≤ r ^ t := pow_le_pow_left₀ (by linarith) r2 t
    have hrt : 0 < r ^ t := by positivity
    have hSt : 0 < S ^ t := by positivity
    rw [e16]
    have hXp : (r + S) * (1 - 4 * μ) ^ t ≤ (1 + S) * r ^ t := mul_le_mul (by linarith) hpr hp0 (by linarith)
    rcases Nat.even_or_odd t with hev | hodd
    · rw [hev.neg_pow] at q1 q2
      have hS15 : S' ≤ S + 1 / 100 := by linarith
      have a1 : 5 * (1 - r) ≤ 1 - r' := by
        have b1 : (1 - r') * (1 + S') = 16 * ((1 - r) * (1 + S)) := by linarith
        have b2 : 5 * (1 - r) * (1 + S') ≤ 16 * (1 - r) * (1 + S) := by
            have := mul_le_mul_of_nonneg_left (by linarith : 5 * (1 + S') ≤ 16 * (1 + S)) (by linarith : 0 ≤ 1 - r)
            linarith
        have b3 : 5 * (1 - r) * (1 + S') ≤ (1 - r') * (1 + S') := by linarith
        exact le_of_mul_le_mul_right b3 (by linarith)
      have := two_values (a := q (-B) (γ * μ) t) (b := q (-B) (16 * (γ * μ)) t) (s := r + S) (s' := r' + S') (X := (1 + S) * r ^ t) (Y := S ^ t * (1 - r))
        (X' := (1 + S') * r' ^ t) (Y' := S' ^ t * (1 - r')) (p := (1 - 4 * μ) ^ t) (by linarith) (by linarith) q1 q2 hXp hp0 (by linarith)
        (by
          have c1 : r' ^ t ≤ r ^ t := pow_le_pow_left₀ r0'.le m1 t
          have : (1 + S') * r' ^ t ≤ (3 / 2 * (1 + S)) * r ^ t := mul_le_mul (by linarith) c1 (by positivity) (by linarith)
          linarith)
        (by
          rcases le_or_lt (S ^ t * (1 - r)) ((1 + S) * r ^ t / 2) with h | h
          · exact Or.inl h
          · right
            have c1 : S ^ t ≤ S' ^ t := pow_le_pow_left₀ S0.le m2 t
            have := mul_le_mul c1 a1 (by linarith) (by positivity)
            linarith)
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · left
      rw [hodd.neg_pow] at q1
      have k1 : (r + S) * (1 / 2 * (1 - 4 * μ) ^ t) ≤ (r + S) * q (-B) (γ * μ) t := by
        rw [q1]
        have : 0 ≤ S ^ t * (1 - r) := mul_nonneg hSt.le (by linarith)
        have : 0 ≤ (r + S) * (1 - 4 * μ) ^ t := mul_nonneg (by linarith) hp0
        linarith
      exact (le_of_mul_le_mul_left k1 (by linarith)).trans (le_abs_self _)

end Tuning
