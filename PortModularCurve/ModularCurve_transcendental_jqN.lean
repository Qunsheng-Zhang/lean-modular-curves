/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Level50IndexDefs
import PortModularCurve.ModularCurve_aeval_jq_eq_zero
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

namespace P2MW.S_ModularCurve_transcendental_jqN

open ModularCurve IntermediateField

noncomputable section

theorem solution (N : ℕ) [NeZero N] : Transcendental ℚ (jqN N) :=by
  refine transcendental_iff.mpr fun p hp => ?_
  refine ModularCurve.aeval_jq_eq_zero (p := p) (qExpand_injective N ?_)
  rw [map_zero]
  calc qExpand ℚ N (Polynomial.aeval jq p)
      = qExpandₐ N (Polynomial.aeval jq p) := rfl
    _ = Polynomial.aeval (qExpandₐ N jq) p := (Polynomial.aeval_algHom_apply _ _ _).symm
    _ = Polynomial.aeval (jqN N) p := rfl
    _ = 0 := hp

end

end P2MW.S_ModularCurve_transcendental_jqN

open ModularCurve IntermediateField
theorem ModularCurve.transcendental_jqN (N : ℕ) [NeZero N] : Transcendental ℚ (jqN N) := by level50_revert_exact @_root_.P2MW.S_ModularCurve_transcendental_jqN.solution
