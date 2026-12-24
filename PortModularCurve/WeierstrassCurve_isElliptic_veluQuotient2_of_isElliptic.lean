/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Mathlib
import Definitions.Def_WeierstrassCurve_VeluOrderTwo
import PortModularCurve.WeierstrassCurve_veluQuotient2_Delta_ne_zero
import Level50Port
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
set_option warn.classDefReducibility false
set_option linter.deprecated false
set_option linter.overlappingInstances false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unnecessarySeqFocus false
set_option linter.defProp false
set_option linter.unnecessarySimpa false

namespace P2MW.S_WeierstrassCurve_isElliptic_veluQuotient2_of_isElliptic

open WeierstrassCurve WeierstrassCurve.Affine in
theorem solution {F : Type*} [Field F] {W : WeierstrassCurve F} [W.IsElliptic] {x₀ y₀ : F}
    (hQ : W.toAffine.Equation x₀ y₀) (hgy : W.veluGy x₀ y₀ = 0) :
    (W.veluQuotient2 x₀ y₀).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (veluQuotient2_Delta_ne_zero W.isUnit_Δ.ne_zero hQ hgy)⟩

end P2MW.S_WeierstrassCurve_isElliptic_veluQuotient2_of_isElliptic

namespace WeierstrassCurve
variable {F : Type*} [Field F] {W : WeierstrassCurve F} [W.IsElliptic] {x₀ y₀ : F}
open _root_.WeierstrassCurve.Affine
theorem isElliptic_veluQuotient2_of_isElliptic
    (hQ : W.toAffine.Equation x₀ y₀) (hgy : W.veluGy x₀ y₀ = 0) :
    (W.veluQuotient2 x₀ y₀).IsElliptic := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_isElliptic_veluQuotient2_of_isElliptic.solution
end WeierstrassCurve
