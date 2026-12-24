/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Level50IndexDefs
import Definitions.Def_ModularCurve_JqCoeff
import PortModularCurve.ModularCurve_laurentBaseChange_adjoin
import PortModularCurve.ModularCurve_coeffEmb_jqN
import Level50Port
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false
set_option linter.deprecated false
set_option linter.overlappingInstances false
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_ModularCurve_laurentBaseChange_modularFunctionFieldFull

open ModularCurve IntermediateField Polynomial

theorem solution (L : Type*) [Field L] [Algebra ℚ L] (N : ℕ) [NeZero N] : ModularCurve.laurentBaseChange L (ModularCurve.modularFunctionFieldFull N) = IntermediateField.adjoin L {x | ∃ (d : ℕ) (_ : NeZero d), d ∣ N ∧ x = ModularCurve.jqNModC L d} := by
  rw [modularFunctionFieldFull, laurentBaseChange_adjoin]
  congr 1
  ext x
  simp only [Set.mem_image, divisorExpansions, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, ⟨d, hd, hdvd, rfl⟩, rfl⟩
    exact ⟨d, hd, hdvd, (coeffEmb_jqN L d)⟩
  · rintro ⟨d, hd, hdvd, rfl⟩
    exact ⟨qExpand ℚ d jq, ⟨d, hd, hdvd, rfl⟩, coeffEmb_jqN L d⟩

end P2MW.S_ModularCurve_laurentBaseChange_modularFunctionFieldFull

theorem ModularCurve.laurentBaseChange_modularFunctionFieldFull (L : Type*) [Field L] [Algebra ℚ L] (N : ℕ) [NeZero N] : ModularCurve.laurentBaseChange L (ModularCurve.modularFunctionFieldFull N) = IntermediateField.adjoin L {x | ∃ (d : ℕ) (_ : NeZero d), d ∣ N ∧ x = ModularCurve.jqNModC L d} := by level50_revert_exact @_root_.P2MW.S_ModularCurve_laurentBaseChange_modularFunctionFieldFull.solution
