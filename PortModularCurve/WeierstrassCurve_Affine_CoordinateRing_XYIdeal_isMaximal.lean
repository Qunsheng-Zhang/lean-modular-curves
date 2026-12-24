/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Level50Port
import Mathlib
import Definitions.Def_EllipticCurve_FunctionFieldPullback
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

namespace P2MW.S_WeierstrassCurve_Affine_CoordinateRing_XYIdeal_isMaximal

open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open scoped Polynomial.Bivariate

theorem solution {K : Type*} [Field K] {W : Affine K} {a b : K} (h : W.Equation a b) : (XYIdeal W a (C b)).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _ <|
    MulEquiv.isField (Field.toIsField K) (quotientXYIdealEquiv (W' := W) h).toMulEquiv

end P2MW.S_WeierstrassCurve_Affine_CoordinateRing_XYIdeal_isMaximal

open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open scoped Polynomial.Bivariate
theorem P2M.Dup.WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal {K : Type*} [Field K] {W : Affine K} {a b : K} (h : W.Equation a b) : (XYIdeal W a (C b)).IsMaximal := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_Affine_CoordinateRing_XYIdeal_isMaximal.solution
