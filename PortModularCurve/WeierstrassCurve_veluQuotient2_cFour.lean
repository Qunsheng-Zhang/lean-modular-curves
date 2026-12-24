/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Mathlib
import Definitions.Def_WeierstrassCurve_VeluOrderTwo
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

namespace P2MW.S_WeierstrassCurve_veluQuotient2_cFour

open WeierstrassCurve in
theorem solution {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x₀ y₀ : R) :
    (W.veluQuotient2 x₀ y₀).c₄ = W.c₄ + 240 * W.veluGx x₀ y₀ := by
  have hb₄ : (W.veluQuotient2 x₀ y₀).b₄ = W.b₄ - 10 * W.veluGx x₀ y₀ := by
    simp only [b₄, veluQuotient2_a₁, veluQuotient2_a₃, veluQuotient2_a₄]; ring
  simp only [c₄, veluQuotient2_b₂, hb₄]; ring

end P2MW.S_WeierstrassCurve_veluQuotient2_cFour

namespace WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x₀ y₀ : R)
theorem veluQuotient2_cFour :
    (W.veluQuotient2 x₀ y₀).c₄ = W.c₄ + 240 * W.veluGx x₀ y₀ := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_veluQuotient2_cFour.solution
end WeierstrassCurve
