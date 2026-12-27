import Gen
import Cert.Cells

/-! One column of the cover. -/

namespace Tuning.Cert

/-- top of the rectangles: `2^36 · 5.42/1000` -/
def GT : ℕ := 372459563

/-- every setting of the column is safe -/
def Covered (b1 b2 : ℕ) : Prop := ∀ β γ : ℝ, (⟨b1, b2, 0, GT⟩ : Rect).Mem β γ → Safe Ls β γ

lemma column {ps : List QPar} (hps : ∀ p ∈ ps, p.Ok) {Q : List QLeaf} (hQ : ∀ x ∈ Q, x.ok ps = true) {t : Tr} {b1 b2 : ℕ}
    (h : chk Q Ls t ⟨b1, b2, 0, GT⟩ = true) : Covered b1 b2 := fun β γ hm => chk_sound hps hQ t _ h β γ hm

end Tuning.Cert
