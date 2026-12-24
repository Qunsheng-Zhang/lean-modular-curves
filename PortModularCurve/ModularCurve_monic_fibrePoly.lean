/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Mathlib
import Definitions.Def_ModularCurve_FibrePoly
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
set_option linter.unnecessarySeqFocus false
set_option linter.defProp false
set_option linter.unnecessarySimpa false

namespace P2MW.S_ModularCurve_monic_fibrePoly

open Polynomial ModularCurve

theorem solution {K : Type*} [Field K] {Φ : Polynomial (Polynomial ℤ)} (hΦ : Φ.Monic)
    (a : K) : (fibrePoly Φ a).Monic := by
  exact hΦ.map _

end P2MW.S_ModularCurve_monic_fibrePoly

open Polynomial
namespace ModularCurve
theorem monic_fibrePoly {K : Type*} [Field K] {Φ : Polynomial (Polynomial ℤ)} (hΦ : Φ.Monic)
    (a : K) : (fibrePoly Φ a).Monic := by level50_revert_exact @_root_.P2MW.S_ModularCurve_monic_fibrePoly.solution
end ModularCurve
