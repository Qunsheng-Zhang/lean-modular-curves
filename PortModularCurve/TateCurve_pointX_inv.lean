/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Definitions.Def_TateCurve_PointSeries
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

namespace P2MW.S_TateCurve_pointX_inv

open TateCurve
open scoped NNReal

theorem solution {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {q u : K} (hq0 : q ≠ 0) (hu0 : u ≠ 0)
    (hu : ∀ n : ℤ, q ^ n * u ≠ 1) :
    pointX q u⁻¹ = pointX q u := by
  have hinv : ∀ n : ℤ, xTerm q u⁻¹ (-n) = xTerm q u n := fun n => by
    rw [xTerm, xTerm, zpow_neg, ← mul_inv]
    exact xfun_inv (mul_ne_zero (zpow_ne_zero n hq0) hu0) (hu n)
  rw [pointX, pointX]
  congr 1
  calc ∑' n : ℤ, xTerm q u⁻¹ n = ∑' n : ℤ, xTerm q u⁻¹ (-n) := (tsum_comp_neg _).symm
    _ = ∑' n : ℤ, xTerm q u n := tsum_congr hinv

end P2MW.S_TateCurve_pointX_inv

open TateCurve
open scoped NNReal
theorem TateCurve.pointX_inv {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {q u : K} (hq0 : q ≠ 0) (hu0 : u ≠ 0) (hu : ∀ n : ℤ, q ^ n * u ≠ 1) : pointX q u⁻¹ = pointX q u := by level50_revert_exact @_root_.P2MW.S_TateCurve_pointX_inv.solution
