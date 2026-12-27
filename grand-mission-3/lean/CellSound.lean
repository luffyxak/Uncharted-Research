import Taylor

/-! Soundness of `cellP`: if the kernel accepts a cell, then every real setting in the cell obeys all inequalities at every time. -/

namespace Tuning
open Finset

abbrev Tab := ℕ → ℕ → ℕ → ℤ

def tab (c : Cst) (a : Cell) (u0 up0 : Tab) (fs : ℕ → ℕ → ℤ) : ℕ → Tab × Tab
  | 0 => (u0, up0)
  | t + 1 => (next c a (tab c a u0 up0 fs t).1 (tab c a u0 up0 fs t).2 (fs t), (tab c a u0 up0 fs t).1)

lemma tab_shift (c : Cst) (a : Cell) (u0 up0 : Tab) (fs : ℕ → ℕ → ℤ) (t : ℕ) :
    tab c a (next c a u0 up0 (fs 0)) u0 (fun t => fs (t + 1)) t = tab c a u0 up0 fs (t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [tab] at ih ⊢; rw [ih]

/-- the inequality established at one time -/
def Con (c : Cst) (u : Tab) (k : ℕ) (cv : ℕ → ℕ) (R2 : ℕ) : Prop :=
  ∀ l < c.n, (c.H : ℤ) + (co c u 0 l - co c u 0 k) + ∑ e ∈ range (c.I * c.J - 1), |co c u (e + 1) l - co c u (e + 1) k| + R2 + 2 ^ (c.w - 1) ≤ cv l

theorem loop_sound {c : Cst} {qe : ℕ → ℕ} (hc : Good c qe) {a : Cell} (hfit : Fits c a) {R2 : ℕ} (hR : R2 * 8 ≤ 2 ^ c.w) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (u up : Tab) (fs : ℕ → ℕ → ℤ) (ks : ℕ → ℕ) (cv : ℕ → ℕ → ℕ),
      (∀ t, ∀ h : t < l.length, l[t] = (ks t, pk c.w (forc c a (fs t)) c.L, pk c.w (cv t) c.n)) →
      (∀ t < l.length, ks t < c.n ∧ (∀ i < c.n, |fs t i| ≤ a.HF) ∧ ∀ i < c.n, 2 ^ (c.w - 1) ≤ cv t i ∧ cv t i < 2 ^ c.w) →
      (∀ i ≤ c.D1, ∀ j < c.J, ∀ l < c.n, |u i j l| ≤ 2 ^ (c.r + 2)) → Rng c qe up →
      loopP c a (c.H * c.ones) (2 ^ (c.w * (c.n * c.J * c.D1))) (2 ^ (c.w * (c.n * c.J))) (2 ^ (c.w * c.n)) (2 ^ c.s) (2 ^ (c.w * c.n))
        (2 ^ (c.w - 1) * c.R0) (R2 * c.R0) (cst0 c a) (cst1 c a) l (pk c.w (lane c u) c.L) (pk c.w (lane c up) c.L) = true →
      ∀ t < l.length, Rng c qe (tab c a u up fs t).1 ∧ Rng c qe (tab c a u up fs t).2 ∧ Con c (tab c a u up fs t).1 (ks t) (cv t) R2 := by
  intro l
  induction l with
  | nil => intro u up fs ks cv _ _ _ _ _ t ht; simp at ht
  | cons e l ih =>
    intro u up fs ks cv hl hv hu hup h
    have h0 := hl 0 (by simp)
    have v0 := hv 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    subst h0
    simp only [loopP, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have r1 : Rng c qe u := rngP_sound hc hu h1
    have b1 := r1.bdd hc
    have b2 := hup.bdd hc
    have r2 := conP_sound hc b1 v0.1 v0.2.2 hR h2
    rw [stepP_eq hc hfit b1 b2 v0.2.1] at h3
    have hn : ∀ i ≤ c.D1, ∀ j < c.J, ∀ l < c.n, |next c a u up (fs 0) i j l| ≤ 2 ^ (c.r + 2) := by
      intro i hi j hj l hl
      have h4 := abs_le.1 (num_bound hfit b1 b2 v0.2.1 hi hj hl)
      have h5 : (0 : ℤ) < 2 ^ c.s := by positivity
      unfold next
      rw [abs_le]
      constructor
      · rw [Int.le_ediv_iff_mul_le h5]; linarith [h4.1]
      · apply Int.ediv_le_of_le_mul h5; linarith [h4.2]
    have key := ih (next c a u up (fs 0)) u (fun t => fs (t + 1)) (fun t => ks (t + 1)) (fun t => cv (t + 1))
      (fun t ht => by have := hl (t + 1) (by simpa using ht); simpa using this) (fun t ht => hv (t + 1) (by simpa using ht)) hn r1 h3
    intro t ht
    cases t with
    | zero => exact ⟨r1, hup, r2⟩
    | succ t =>
      have := key t (by simpa using ht)
      rw [tab_shift] at this
      exact this

lemma ev_diff {c : Cst} {u : Tab} {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (l k : ℕ) :
    ev c u x y l - ev c u x y k ≤ ((co c u 0 l - co c u 0 k + ∑ e ∈ range (c.I * c.J - 1), |co c u (e + 1) l - co c u (e + 1) k| : ℤ) : ℝ) := by
  have hJ : 0 < c.D2 + 1 := Nat.succ_pos _
  have e1 : ∀ l, ev c u x y l = ∑ e ∈ range ((c.D1 + 1) * (c.D2 + 1)), (co c u e l : ℝ) * (x ^ (e / (c.D2 + 1)) * y ^ (e % (c.D2 + 1))) := by
    intro l
    rw [← sum_flat]
    unfold ev
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    simp only [co, Cst.J]
    rw [idx_i hj', idx_j hj']
  rw [e1, e1, ← sum_sub_distrib]
  obtain ⟨m, hm⟩ : ∃ m, (c.D1 + 1) * (c.D2 + 1) = m + 1 := ⟨(c.D1 + 1) * (c.D2 + 1) - 1, by have := Nat.mul_pos (Nat.succ_pos c.D1) hJ; simp only [Nat.succ_eq_add_one] at this; omega⟩
  rw [hm, sum_range_succ', Nat.add_sub_cancel]
  have h0 : (co c u 0 l : ℝ) * (x ^ (0 / (c.D2 + 1)) * y ^ (0 % (c.D2 + 1))) - (co c u 0 k : ℝ) * (x ^ (0 / (c.D2 + 1)) * y ^ (0 % (c.D2 + 1)))
      = co c u 0 l - co c u 0 k := by simp
  rw [h0]
  push_cast
  rw [add_comm]
  refine add_le_add_left (sum_le_sum fun e _ => ?_) _
  rw [← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  calc _ ≤ |(co c u (e + 1) l : ℝ) - co c u (e + 1) k| * 1 := mul_le_mul_of_nonneg_left (mono_le_one hx hy _ _) (abs_nonneg _)
    _ = _ := mul_one _

/-- start table: the initial rows sit in the constant monomial -/
def init (y0 : ℕ → ℤ) : Tab := fun i j l => if i = 0 ∧ j = 0 then y0 l else 0

lemma ev_init (c : Cst) (y0 : ℕ → ℤ) (x y : ℝ) (l : ℕ) : ev c (init y0) x y l = y0 l := by
  have := ev_const c.D1 c.D2 x y (y0 l : ℝ)
  unfold ev init
  rw [← this]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- error of the tables along a real trajectory `z` -/
theorem traj_err {c : Cst} {qe : ℕ → ℕ} (hc : Good c qe) {a : Cell} {u up : Tab} {fs : ℕ → ℕ → ℤ} {N : ℕ}
    (hr : ∀ t < N, Rng c qe (tab c a u up fs t).1 ∧ Rng c qe (tab c a u up fs t).2)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) {U : ℕ}
    (hU : ∀ n ≤ N, |imp ((a.p + a.p1 * x - a.g - a.h * y) / 2 ^ c.s) ((a.q + a.q1 * x) / 2 ^ c.s) n| ≤ U)
    {l : ℕ} (hl : l < c.n) {z : ℕ → ℝ} (z0 : z 0 = ev c up x y l) (z1 : z 1 = ev c u x y l)
    (hz : ∀ t, t + 1 < N → z (t + 2) = (a.p + a.p1 * x - a.g - a.h * y) / 2 ^ c.s * z (t + 1) - (a.q + a.q1 * x) / 2 ^ c.s * z t
      - (a.g + a.h * y) / 2 ^ c.s * fs t l) :
    ∀ t < N, |z (t + 1) - ev c (tab c a u up fs t).1 x y l| ≤ ulps c a (B1 c qe) (B2 c qe) * N * U := by
  set P := (a.p + a.p1 * x - a.g - a.h * y) / 2 ^ c.s with hP
  set Q := (a.q + a.q1 * x) / 2 ^ c.s with hQ
  have h2s : (0 : ℝ) < 2 ^ c.s := by positivity
  intro t ht
  set e : ℕ → ℝ := fun t => z t - (match t with
    | 0 => ev c up x y l
    | t + 1 => ev c (tab c a u up fs t).1 x y l) with he
  have hsnd : ∀ t, e t = z t - ev c (tab c a u up fs t).2 x y l := by
    intro t; cases t <;> rfl
  have h1 := err_bound (P := P) (Q := Q) (Φ := ulps c a (B1 c qe) (B2 c qe)) (U := U) (T := N - 1) (e := e) (fun n hn => hU n (by omega))
    (by simp [he, z0]) (by simp [he, z1, tab]) (by
      intro t ht
      have h3 := hr t (by omega)
      have h4 := ev_next hc a h3.1 h3.2 (fs t) hx hy hl
      have h5 : e (t + 2) - (P * e (t + 1) - Q * e t) = -(ev c (tab c a u up fs (t + 1)).1 x y l
          - (P * ev c (tab c a u up fs t).1 x y l - Q * ev c (tab c a u up fs t).2 x y l - (a.g + a.h * y) / 2 ^ c.s * fs t l)) := by
        rw [hsnd t]
        simp only [he]
        rw [hz t (by omega)]; ring
      rw [h5, abs_neg]
      have h6 : ev c (tab c a u up fs (t + 1)).1 x y l
          - (P * ev c (tab c a u up fs t).1 x y l - Q * ev c (tab c a u up fs t).2 x y l - (a.g + a.h * y) / 2 ^ c.s * fs t l)
          = (2 ^ c.s * ev c (tab c a u up fs (t + 1)).1 x y l - ((a.p + a.p1 * x - a.g - a.h * y) * ev c (tab c a u up fs t).1 x y l
            - (a.q + a.q1 * x) * ev c (tab c a u up fs t).2 x y l - (a.g + a.h * y) * fs t l)) / 2 ^ c.s := by
        rw [hP, hQ]; field_simp; ring
      rw [h6, abs_div, abs_of_pos h2s, div_le_iff₀ h2s]
      refine h4.trans ?_
      have h7 := Nat.lt_div_mul_add (a := (a.p1 + a.q1) * B1 c qe + a.h * B2 c qe) (show 0 < 2 ^ c.s by positivity)
      have h8 : ((((a.p1 + a.q1) * B1 c qe + a.h * B2 c qe : ℕ)) : ℝ) ≤ ((((a.p1 + a.q1) * B1 c qe + a.h * B2 c qe) / 2 ^ c.s * 2 ^ c.s + 2 ^ c.s : ℕ) : ℝ) := by
        exact_mod_cast h7.le
      unfold ulps
      push_cast at h8 ⊢
      nlinarith [h8])
  have h2 := h1 t (by omega)
  have h3 : (t : ℝ) ≤ N := by exact_mod_cast ht.le
  refine h2.trans ?_
  calc (t : ℝ) * (U * ulps c a (B1 c qe) (B2 c qe)) ≤ N * (U * ulps c a (B1 c qe) (B2 c qe)) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

/-- **a certified cell** -/
theorem cell_sound {c : Cst} {qe : ℕ → ℕ} (hc : Good c qe) {a : Cell} (hfit : Fits c a) {l : List (ℕ × ℕ × ℕ)} {y0 : ℕ → ℤ}
    {fs : ℕ → ℕ → ℤ} {ks : ℕ → ℕ} {cv : ℕ → ℕ → ℕ}
    (hl : ∀ t, ∀ h : t < l.length, l[t] = (ks t, pk c.w (forc c a (fs t)) c.L, pk c.w (cv t) c.n))
    (hv : ∀ t < l.length, ks t < c.n ∧ (∀ i < c.n, |fs t i| ≤ a.HF) ∧ ∀ i < c.n, 2 ^ (c.w - 1) ≤ cv t i ∧ cv t i < 2 ^ c.w)
    (hy0 : ∀ i < c.n, |y0 i| ≤ 2 ^ qe 0) (hR : 2 * (ulps c a (B1 c qe) (B2 c qe) * l.length * a.U) * 8 ≤ 2 ^ c.w)
    (h : cellP c (B1 c qe) (B2 c qe) (pk c.w (lane c (init y0)) c.L) l a = true)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hU : ∀ n ≤ l.length, |imp ((a.p + a.p1 * x - a.g - a.h * y) / 2 ^ c.s) ((a.q + a.q1 * x) / 2 ^ c.s) n| ≤ a.U)
    {z : ℕ → ℕ → ℝ} (z0 : ∀ i < c.n, z 0 i = y0 i) (z1 : ∀ i < c.n, z 1 i = y0 i)
    (hz : ∀ i < c.n, ∀ t, t + 1 < l.length → z (t + 2) i = (a.p + a.p1 * x - a.g - a.h * y) / 2 ^ c.s * z (t + 1) i - (a.q + a.q1 * x) / 2 ^ c.s * z t i
      - (a.g + a.h * y) / 2 ^ c.s * fs t i) :
    ∀ t < l.length, ∀ i < c.n, z (t + 1) i - z (t + 1) (ks t) + 2 ^ (c.r + 3) + 2 ^ (c.w - 1) ≤ cv t i := by
  have hinit : Rng c qe (init y0) := by
    intro i hi j hj l hl
    unfold init
    split_ifs with h1
    · obtain ⟨rfl, rfl⟩ := h1; simpa using hy0 l hl
    · simp
  have hb : ∀ i ≤ c.D1, ∀ j < c.J, ∀ l < c.n, |init y0 i j l| ≤ 2 ^ (c.r + 2) := fun i hi j hj l hl =>
    (hinit.bdd hc i hi j hj l hl).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1 := loop_sound hc hfit hR l (init y0) (init y0) fs ks cv hl hv hb hinit h
  intro t ht i hi
  have h2 := h1 t ht
  have hk := (hv t ht).1
  have e1 := traj_err hc (fun t ht => ⟨(h1 t ht).1, (h1 t ht).2.1⟩) hx hy hU hi (z := fun t => z t i) (by simp only; rw [ev_init]; exact z0 i hi)
    (by simp only; rw [ev_init]; exact z1 i hi) (fun t ht => hz i hi t ht) t ht
  have e2 := traj_err hc (fun t ht => ⟨(h1 t ht).1, (h1 t ht).2.1⟩) hx hy hU hk (z := fun s => z s (ks t)) (by simp only; rw [ev_init]; exact z0 _ hk)
    (by simp only; rw [ev_init]; exact z1 _ hk) (fun s hs => hz _ hk s hs) t ht
  have e3 := ev_diff (c := c) (u := (tab c a (init y0) (init y0) fs t).1) hx hy i (ks t)
  have e4 := h2.2.2 i hi
  have e5 : (((c.H : ℤ) + (co c (tab c a (init y0) (init y0) fs t).1 0 i - co c (tab c a (init y0) (init y0) fs t).1 0 (ks t))
      + ∑ e ∈ range (c.I * c.J - 1), |co c (tab c a (init y0) (init y0) fs t).1 (e + 1) i - co c (tab c a (init y0) (init y0) fs t).1 (e + 1) (ks t)|
      + (2 * (ulps c a (B1 c qe) (B2 c qe) * l.length * a.U) : ℕ) + 2 ^ (c.w - 1) : ℤ) : ℝ) ≤ ((cv t i : ℤ) : ℝ) := by exact_mod_cast e4
  have e1' := (abs_le.1 e1).2
  have e2' := (abs_le.1 e2).1
  simp only at e1' e2'
  have eH : ((c.H : ℕ) : ℝ) = 2 ^ (c.r + 3) := by simp [Cst.H]
  push_cast at e3 e5 ⊢
  linarith

end Tuning
