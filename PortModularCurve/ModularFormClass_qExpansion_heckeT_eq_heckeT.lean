/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Mathlib
import Definitions.Def_FLTPrelim_Modularity
import Level50OperatorDefs
import Definitions.Def_PowerSeries_FormalHeckeOperators
import PortModularCurve.ModularFormClass_qCoeff_heckeT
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

namespace P2MW.S_ModularFormClass_qExpansion_heckeT_eq_heckeT

theorem solution {F : Type*} [FunLike F UpperHalfPlane ℂ]
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℕ} [ModularFormClass F Γ k] (f : F)
    (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) {p : ℕ} (hp : p ≠ 0) (hk : 1 ≤ k) :
    UpperHalfPlane.qExpansion 1 (ModularForm.heckeT k p ⇑f)
      = PowerSeries.heckeT p k (UpperHalfPlane.qExpansion 1 ⇑f) := by
  ext n
  have h := ModularFormClass.qCoeff_heckeT (k := (k : ℤ)) f hΓ hp n
  simp only [ModularFormClass.qCoeff] at h
  rw [PowerSeries.coeff_heckeT, h, ModularForm.coeffHeckeT, mul_comm n p]
  have hk' : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
  rw [hk', zpow_natCast]
  split_ifs <;> simp [ModularFormClass.qCoeff]

end P2MW.S_ModularFormClass_qExpansion_heckeT_eq_heckeT

theorem ModularFormClass.qExpansion_heckeT_eq_heckeT {F : Type*} [FunLike F UpperHalfPlane ℂ]
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℕ} [ModularFormClass F Γ k] (f : F)
    (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) {p : ℕ} (hp : p ≠ 0) (hk : 1 ≤ k) :
    UpperHalfPlane.qExpansion 1 (ModularForm.heckeT k p ⇑f)
      = PowerSeries.heckeT p k (UpperHalfPlane.qExpansion 1 ⇑f) := by level50_revert_exact @_root_.P2MW.S_ModularFormClass_qExpansion_heckeT_eq_heckeT.solution
