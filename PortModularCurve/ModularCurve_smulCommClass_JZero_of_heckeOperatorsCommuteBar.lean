/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Definitions.Def_ModularCurve_HeckeModule
import PortModularCurve.ModularCurve_heckeAlg_smul_comm_of_forall_gen
import PortModularCurve.ModularCurve_heckePic0Bar_smul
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

namespace P2MW.S_ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar

open ModularCurve AlgebraicCurve

theorem solution (N : ℕ) [NeZero N] (hcomm : ModularCurve.HeckeOperatorsCommuteBar N) :
    letI := ModularCurve.heckeModuleBar N
    SMulCommClass (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ModularCurve.HeckeAlg
      (ModularCurve.JZero N) := by
  letI := heckeModuleBar N
  refine ⟨fun σ T x => ?_⟩
  let sp : JZero N →+ JZero N := DistribMulAction.toAddMonoidHom (JZero N) σ
  show sp (T • x) = T • sp x
  refine heckeAlg_smul_comm_of_forall_gen sp (fun ℓ y => ?_) T x
  show σ • (heckeGen ℓ • y) = heckeGen ℓ • (σ • y)
  haveI : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩
  rw [heckeModuleBar_heckeGen_smul hcomm, heckeModuleBar_heckeGen_smul hcomm,
    heckeOperatorBar_apply, heckeOperatorBar_apply]
  by_cases hin : HeckeInputsAlong (AlgebraicClosure ℚ) N (ℓ : ℕ)
  · obtain ⟨hα, hβ, hP, hfin, hFI, hN⟩ := hin
    haveI := hP
    rw [heckeOperatorAlong_eq hα hβ hFI hfin hN]
    exact (heckePic0Bar_smul hα hβ hFI hfin hN σ y).symm
  · rw [heckeOperatorAlong_of_not hin]
    simp

end P2MW.S_ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar

theorem ModularCurve.smulCommClass_JZero_of_heckeOperatorsCommuteBar (N : ℕ) [NeZero N] (hcomm : ModularCurve.HeckeOperatorsCommuteBar N) : letI := ModularCurve.heckeModuleBar N; SMulCommClass (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ModularCurve.HeckeAlg (ModularCurve.JZero N) := by level50_revert_exact @_root_.P2MW.S_ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar.solution
