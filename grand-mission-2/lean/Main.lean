import FiniteTime
import AllTime
import SharpFinal
import Versus
import OneFinal
import OneStart

/-! Everything in one place: the definitions as they unfold, and the axioms of the six theorems. -/

namespace Tuning

/-- `hb` is the heavy-ball method as usually written, for every real `β`, `γ`. -/
example {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) (β γ : ℝ) (x₀ x₁ : E) :
    hb g β γ x₀ x₁ 0 = x₀ ∧ hb g β γ x₀ x₁ 1 = x₁ ∧
      ∀ t, hb g β γ x₀ x₁ (t + 2) = hb g β γ x₀ x₁ (t + 1) + β • (hb g β γ x₀ x₁ (t + 1) - hb g β γ x₀ x₁ t)
        - γ • g (hb g β γ x₀ x₁ (t + 1)) :=
  ⟨rfl, rfl, fun _ => rfl⟩

end Tuning

#print axioms Tuning.finite_time_obstruction
#print axioms Tuning.all_time_obstruction
#print axioms Tuning.no_acceleration
#print axioms Tuning.sharp_constant
#print axioms Tuning.one_dimension
#print axioms Tuning.one_dimension_no_common_start
#check @Tuning.finite_time_obstruction
#check @Tuning.all_time_obstruction
#check @Tuning.no_acceleration
#check @Tuning.sharp_constant
#check @Tuning.one_dimension
#check @Tuning.one_dimension_no_common_start
