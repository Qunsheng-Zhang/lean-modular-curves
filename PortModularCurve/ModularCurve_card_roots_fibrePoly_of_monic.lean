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

namespace P2MW.S_ModularCurve_card_roots_fibrePoly_of_monic

open Polynomial ModularCurve

theorem solution {K : Type*} [Field K] [IsAlgClosed K]
    {Φ : Polynomial (Polynomial ℤ)} (hΦ : Φ.Monic) (a : K) :
    Multiset.card (fibrePoly Φ a).roots = Φ.natDegree := by
  rw [← (IsAlgClosed.splits (fibrePoly Φ a)).natDegree_eq_card_roots]
  exact hΦ.natDegree_map _

end P2MW.S_ModularCurve_card_roots_fibrePoly_of_monic

open Polynomial
namespace ModularCurve
theorem card_roots_fibrePoly_of_monic {K : Type*} [Field K] [IsAlgClosed K]
    {Φ : Polynomial (Polynomial ℤ)} (hΦ : Φ.Monic) (a : K) :
    Multiset.card (fibrePoly Φ a).roots = Φ.natDegree := by level50_revert_exact @_root_.P2MW.S_ModularCurve_card_roots_fibrePoly_of_monic.solution
end ModularCurve
