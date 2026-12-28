import KerrGaps.SourcePolynomial

/-!
# The finite coefficient checks

Each test is reduced by the kernel on integer lists. The four corners
only concern the two exterior functions. The other three variables
remain free. The high-β strip has four separate ρ sectors.
-/

namespace KerrGaps.Source.Poly
open Orthant

def Pass (f : ℤ → ℤ → Expr) (L H : ℤ) : Prop :=
  Coeff.pos (f 0 0).expand = true ∧ Coeff.pos (f L 0).expand = true ∧
  Coeff.pos (f 0 H).expand = true ∧ Coeff.pos (f L H).expand = true

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem joint_zero :
    Pass (trial joint .zero) joint.maxL joint.maxH := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem joint_weighted :
    Pass (trial joint .weighted) joint.maxL joint.maxH := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem outer_zero :
    Pass (trial outer .zero) outer.maxL outer.maxH := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem outer_weighted :
    Pass (trial outer .weighted) outer.maxL outer.maxH := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem energy_zero :
    Pass (trial energy .zero) energy.maxL energy.maxH := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem energy_pressure :
    Pass (trial energy .pressure) energy.maxL energy.maxH := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem low_zero :
    Pass (trial low .zero) low.maxL low.maxH := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem low_weighted :
    Pass (trial low .weighted) low.maxL low.maxH := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem high0_zero :
    Pass (highTrial 0 .zero) 5725 3723 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem high0_weighted :
    Pass (highTrial 0 .weighted) 5725 3723 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem high1_zero :
    Pass (highTrial 1 .zero) 5725 3723 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem high1_weighted :
    Pass (highTrial 1 .weighted) 5725 3723 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem high2_zero :
    Pass (highTrial 2 .zero) 5725 3723 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem high2_weighted :
    Pass (highTrial 2 .weighted) 5725 3723 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem high3_zero :
    Pass (highTrial 3 .zero) 5725 3723 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem high3_weighted :
    Pass (highTrial 3 .weighted) 5725 3723 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end KerrGaps.Source.Poly
