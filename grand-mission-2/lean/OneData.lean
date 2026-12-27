import OneCycle
import Mathlib.Order.CountableDenseLinearOrder

/-! From a cosine cycle to interpolation data in dimension one, with uniform room. -/

namespace Tuning

/-- Cycle data for the setting `p`: positions `X`, values `V` of the monotone part, and room `r`. -/
def Cyc (μ : ℝ) (p : ℝ × ℝ) (X V : ℕ → ℝ) (r M : ℝ) : Prop :=
  0 < r ∧ (∀ t, |X t| ≤ M ∧ |V t| ≤ M) ∧
  (∀ t, X (t + 2) = X (t + 1) + p.1 * (X (t + 1) - X t) - p.2 * (μ * X (t + 1) + (1 - μ) * V (t + 1))) ∧
  (∀ s t, X s < X t → r ≤ V t - V s ∧ V t - V s + 3 * r ≤ X t - X s) ∧
  (∀ s t, X s = X t → V s = V t) ∧
  (∀ t, (0 < X t ∧ r ≤ V t ∧ V t + 3 * r ≤ X t) ∨ (X t < 0 ∧ V t ≤ -r ∧ X t + 3 * r ≤ V t))

lemma fin_pos {ι : Type*} (S : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ S, 0 < f i) : ∃ r > 0, ∀ i ∈ S, r ≤ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S _ ih =>
    obtain ⟨r, hr, h1⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min r (f a), lt_min hr (h a (Finset.mem_insert_self _ _)), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h1 i hi)

lemma fin_bdd {ι : Type*} (S : Finset ι) (f : ι → ℝ) : ∃ M : ℝ, ∀ i ∈ S, f i ≤ M := by
  classical
  obtain ⟨M, hM⟩ := (S.image f).exists_le
  exact ⟨M, fun i hi => hM _ (Finset.mem_image_of_mem f hi)⟩

/-- **Cycles exist** as soon as the two scalar slope conditions hold. -/
lemma exists_cyc {K : ℕ} (hK : 1 ≤ K) {β γ A B μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) (hA : 0 < A) (hB : 0 ≤ B)
    (hAγ : γ * A = (1 + β) * (1 - Real.cos (2 * Real.pi / K))) (hBγ : γ * B = (1 - β) * Real.sin (2 * Real.pi / K))
    (hlow : B * Real.cos (Real.pi / (2 * K)) < (A - μ) * Real.sin (Real.pi / (2 * K)))
    (hup : B * Real.cos (Real.pi / (2 * K)) < (1 - A) * Real.sin (Real.pi / (2 * K))) :
    ∃ (X V : ℕ → ℝ) (r M : ℝ), Cyc μ (β, γ) X V r M := by
  classical
  obtain ⟨φ, hG, hpair⟩ := exists_phase hK hA hB hlow hup
  have hper := ph_period hK φ
  have horb := cos_orbit hAγ hBγ φ
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun t => Real.cos (ph K φ t) := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G : ℕ → ℝ, G = fun t => cg A B (ph K φ t) := ⟨_, rfl⟩
  have hct : ∀ t, Real.cos (ph K φ t) = c t := fun t => by rw [hc]
  have hGt : ∀ t, cg A B (ph K φ t) = G t := fun t => by rw [hGd]
  have hcper : ∀ t, c t = c (t % K) := fun t => by rw [← hct, ← hct]; exact (hper t).1
  have hGper : ∀ t, G t = G (t % K) := fun t => by
    rw [← hGt, ← hGt, cg, cg, (hper t).1, (hper t).2]
  simp only [hct, hGt] at hG hpair horb
  clear hc hGd hct hGt hper
  have hmod : ∀ t, t % K < K := fun t => Nat.mod_lt _ (by omega)
  -- order facts
  have hne : ∀ s < K, ∀ t < K, s ≠ t → c s ≠ c t := by
    intro s hs t ht hst h
    have := (hpair s hs t ht hst).1
    rw [h, sub_self, zero_mul] at this
    exact lt_irrefl _ this
  have hinc : ∀ s < K, ∀ t < K, c s < c t → μ * (c t - c s) < G t - G s ∧ G t - G s < c t - c s := by
    intro s hs t ht h
    have hst : s ≠ t := by rintro rfl; exact lt_irrefl _ h
    obtain ⟨a1, a2⟩ := hpair s hs t ht hst
    have hd : 0 < c t - c s := by linarith
    have b1 := (mul_pos_iff_of_pos_left hd).1 a1
    have b2 := (mul_pos_iff_of_pos_left hd).1 a2
    exact ⟨by linarith, by linarith⟩
  -- the position of the minimiser
  obtain ⟨m, hm1, hm2⟩ : ∃ m, (∀ x ∈ (Finset.range K).image (fun t => min (c t - G t / μ) (c t - G t)), x < m) ∧
      ∀ y ∈ (Finset.range K).image (fun t => max (c t - G t / μ) (c t - G t)), m < y := by
    apply Order.exists_between_finsets
    intro x hx y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
    have hs' := Finset.mem_range.1 hs
    have ht' := Finset.mem_range.1 ht
    show min _ _ < max _ _
    by_cases hst : s = t
    · subst hst
      rcases lt_or_gt_of_ne (hG s hs') with h | h
      · have : G s / μ < G s := by rw [div_lt_iff₀ h0]; nlinarith
        exact (min_le_right _ _).trans_lt ((by linarith : c s - G s < c s - G s / μ).trans_le (le_max_left _ _))
      · have : G s < G s / μ := by rw [lt_div_iff₀ h0]; nlinarith
        exact (min_le_left _ _).trans_lt ((by linarith : c s - G s / μ < c s - G s).trans_le (le_max_right _ _))
    · rcases lt_or_gt_of_ne (hne s hs' t ht' hst) with h | h
      · have := (hinc s hs' t ht' h).2
        exact (min_le_right _ _).trans_lt ((by linarith : c s - G s < c t - G t).trans_le (le_max_right _ _))
      · have h2 := (hinc t ht' s hs' h).1
        have h3 : c s - c t < G s / μ - G t / μ := by
          rw [← sub_div, lt_div_iff₀ h0]; linarith
        exact (min_le_left _ _).trans_lt ((by linarith : c s - G s / μ < c t - G t / μ).trans_le (le_max_left _ _))
  have hsign : ∀ t < K, (0 < c t - m ∧ μ * (c t - m) < G t ∧ G t < c t - m) ∨ (c t - m < 0 ∧ c t - m < G t ∧ G t < μ * (c t - m)) := by
    intro t ht
    have k1 := hm1 _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 ht))
    have k2 := hm2 _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 ht))
    simp only at k1 k2
    have e : G t / μ * μ = G t := by field_simp
    rcases lt_or_gt_of_ne (hG t ht) with h | h
    · have h5 : G t / μ < G t := by rw [div_lt_iff₀ h0]; nlinarith
      rw [min_eq_right (by linarith)] at k1
      rw [max_eq_left (by linarith)] at k2
      right
      have := mul_lt_mul_of_pos_right (by linarith : G t / μ < c t - m) h0
      exact ⟨by linarith, by linarith, by linarith⟩
    · have h5 : G t < G t / μ := by rw [lt_div_iff₀ h0]; nlinarith
      rw [min_eq_left (by linarith)] at k1
      rw [max_eq_right (by linarith)] at k2
      left
      have := mul_lt_mul_of_pos_right (by linarith : c t - m < G t / μ) h0
      exact ⟨by linarith, by linarith, by linarith⟩
  -- the data
  have h1μ : 0 < 1 - μ := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, ∀ t, X t = c t - m := ⟨fun t => c t - m, fun _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, ∀ t, (1 - μ) * V t = G t - μ * X t :=
    ⟨fun t => (G t - μ * X t) / (1 - μ), fun t => by field_simp⟩
  have hXper : ∀ t, X t = X (t % K) := fun t => by rw [hX, hX, ← hcper]
  have hVper : ∀ t, V t = V (t % K) := fun t => by
    have : (1 - μ) * V t = (1 - μ) * V (t % K) := by rw [hV, hV, ← hGper, ← hXper]
    exact mul_left_cancel₀ h1μ.ne' this
  -- uniform room
  obtain ⟨r₁, hr1, hr1'⟩ := fin_pos (Finset.range K ×ˢ Finset.range K)
    (fun p => if X p.1 < X p.2 then min (V p.2 - V p.1) (X p.2 - X p.1 - (V p.2 - V p.1)) else 1) (by
      rintro ⟨s, t⟩ hst
      obtain ⟨hs, ht⟩ := Finset.mem_product.1 hst
      simp only
      split_ifs with h
      · obtain ⟨a1, a2⟩ := hinc s (Finset.mem_range.1 hs) t (Finset.mem_range.1 ht) (by rw [hX, hX] at h; linarith)
        have b1 := hV s
        have b2 := hV t
        rw [hX] at b1 b2
        refine lt_min ?_ ?_
        · refine lt_of_mul_lt_mul_left (a := 1 - μ) ?_ h1μ.le
          rw [mul_zero, mul_sub]; linarith
        · refine lt_of_mul_lt_mul_left (a := 1 - μ) ?_ h1μ.le
          rw [hX, hX, mul_zero, mul_sub, mul_sub (1 - μ) (V t)]; linarith
      · exact one_pos)
  obtain ⟨r₂, hr2, hr2'⟩ := fin_pos (Finset.range K)
    (fun t => if 0 < X t then min (V t) (X t - V t) else min (-V t) (V t - X t)) (by
      intro t ht
      have b1 := hV t
      simp only
      rcases hsign t (Finset.mem_range.1 ht) with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · rw [if_pos (by rw [hX]; exact a1)]
        rw [hX] at b1 ⊢
        refine lt_min ?_ ?_
        · refine lt_of_mul_lt_mul_left (a := 1 - μ) ?_ h1μ.le
          linarith
        · refine lt_of_mul_lt_mul_left (a := 1 - μ) ?_ h1μ.le
          rw [mul_zero, mul_sub]; linarith
      · rw [if_neg (by rw [hX]; linarith)]
        rw [hX] at b1 ⊢
        refine lt_min ?_ ?_
        · refine lt_of_mul_lt_mul_left (a := 1 - μ) ?_ h1μ.le
          linarith
        · refine lt_of_mul_lt_mul_left (a := 1 - μ) ?_ h1μ.le
          rw [mul_zero, mul_sub]; linarith)
  obtain ⟨M, hM⟩ := fin_bdd (Finset.range K) (fun t => |X t| + |V t|)
  refine ⟨X, V, min r₁ r₂ / 3, M, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have := hM _ (Finset.mem_range.2 (hmod t))
    simp only at this
    rw [← hXper, ← hVper] at this
    exact ⟨by linarith [abs_nonneg (V t)], by linarith [abs_nonneg (X t)]⟩
  · intro t
    simp only
    rw [hV, hX, hX, hX, horb]; ring
  · intro s t h
    have := hr1' (s % K, t % K) (Finset.mem_product.2 ⟨Finset.mem_range.2 (hmod s), Finset.mem_range.2 (hmod t)⟩)
    simp only [← hXper, ← hVper] at this
    rw [if_pos h] at this
    have a1 := this.trans (min_le_left _ _)
    have a2 := this.trans (min_le_right _ _)
    have a3 := min_le_left r₁ r₂
    have a4 : 0 < min r₁ r₂ := lt_min hr1 hr2
    exact ⟨by linarith, by linarith⟩
  · intro s t h
    have h2 : s % K = t % K := by
      rcases eq_or_ne (s % K) (t % K) with h2 | h2
      · exact h2
      · refine absurd ?_ (hne _ (hmod s) _ (hmod t) h2)
        rw [← hcper, ← hcper]; rw [hX, hX] at h; linarith
    rw [hVper s, hVper t, h2]
  · intro t
    have := hr2' _ (Finset.mem_range.2 (hmod t))
    simp only [← hXper, ← hVper] at this
    have a3 := min_le_right r₁ r₂
    have a4 : 0 < min r₁ r₂ := lt_min hr1 hr2
    split_ifs at this with h
    · left
      have a1 := this.trans (min_le_left _ _)
      have a2 := this.trans (min_le_right _ _)
      exact ⟨h, by linarith, by linarith⟩
    · right
      have a1 := this.trans (min_le_left _ _)
      have a2 := this.trans (min_le_right _ _)
      exact ⟨by linarith, by linarith, by linarith⟩

end Tuning
