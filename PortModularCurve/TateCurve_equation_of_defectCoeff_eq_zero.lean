/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Definitions.Def_TateCurve_Defect
import PortModularCurve.TateCurve_defectCoeff_zero
import PortModularCurve.TateCurve_defect_qExpansion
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

namespace P2MW.S_TateCurve_equation_of_defectCoeff_eq_zero
open TateCurve
open scoped NNReal

theorem solution {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {q u : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0)
    (hu : ∀ n : ℤ, q ^ n * u ≠ 1) (hqu : ‖q * u‖₊ < 1) (hqu' : ‖q * u⁻¹‖₊ < 1)
    (h : ∀ N : ℕ, 0 < N → defectCoeff u N = 0) :
    pointY q u ^ 2 + pointX q u * pointY q u
      = pointX q u ^ 3 + a₄ q * pointX q u + a₆ q := by
  have hu1 : u ≠ 1 := by simpa using hu 0
  have hall : ∀ N : ℕ, defectCoeff u N = 0 := by
    intro N; cases N with
    | zero => exact TateCurve.defectCoeff_zero hu1
    | succ n => exact h (n + 1) n.succ_pos
  have hexp := TateCurve.defect_qExpansion hq0 hq hu0 hu hqu hqu'
  have hzero : ∑' N : ℕ, defectCoeff u N * q ^ N = 0 := by
    have hterm : ∀ N : ℕ, defectCoeff u N * q ^ N = 0 := fun N => by rw [hall N, zero_mul]
    rw [tsum_congr hterm, tsum_zero]
  rw [hzero] at hexp
  exact sub_eq_zero.mp hexp

end P2MW.S_TateCurve_equation_of_defectCoeff_eq_zero

open TateCurve
open scoped NNReal
theorem TateCurve.equation_of_defectCoeff_eq_zero {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {q u : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0) (hu : ∀ n : ℤ, q ^ n * u ≠ 1) (hqu : ‖q * u‖₊ < 1) (hqu' : ‖q * u⁻¹‖₊ < 1) (h : ∀ N : ℕ, 0 < N → defectCoeff u N = 0) : pointY q u ^ 2 + pointX q u * pointY q u = pointX q u ^ 3 + a₄ q * pointX q u + a₆ q := by level50_revert_exact @_root_.P2MW.S_TateCurve_equation_of_defectCoeff_eq_zero.solution
