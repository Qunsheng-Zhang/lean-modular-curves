/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Mathlib
import Definitions.Def_ModularCurve_JqCoeff
import Definitions.Def_ModularCurve_X0ModL
import PortModularCurve.ModularCurve_functionFieldGeneration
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

namespace P2MW.S_ModularCurve_modularFunctionFieldC_eq_modularFunctionFieldFullC_of_charZero
attribute [-instance] ModularCurve.PhiGen.instNeZeroPhiGenCosetA
attribute [-simp] ModularCurve.evalAtJqN_X ModularCurve.qTwistFun_coeff ModularCurve.swapBivar_C_X ModularCurve.PhiGen.cosetA_succ ModularCurve.qTwist_coeff ModularCurve.PhiGen.cosetB_zero ModularCurve.PhiGen.cosetA_zero ModularCurve.qTwist_single ModularCurve.swapBivar_X ModularCurve.aeval_toRingHom_X ModularCurve.PhiGen.cosetB_succ ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL

set_option autoImplicit false

open ModularCurve IntermediateField

theorem solution (K : Type*) [Field K] [CharZero K] (N : ℕ) [NeZero N] :
    modularFunctionFieldC K N = modularFunctionFieldFullC K N := by
  refine le_antisymm (modularFunctionFieldC_le_full K N) ?_

  rw [modularFunctionFieldFullC, adjoin_le_iff]
  rintro x ⟨d, hned, hdvd, rfl⟩
  haveI := hned

  rw [show qExpand K d (jqModC K) = coeffMap (algebraMap ℚ K) (qExpand ℚ d jq) from by
    rw [← jqModC_rat, coeffMap_qExpand, coeffMap_jqModC]]

  have hmem : qExpand ℚ d jq ∈ modularFunctionField N :=
    functionFieldGeneration N d hdvd ‹NeZero d›

  have hle : (modularFunctionField N).toSubfield ≤
      Subfield.comap (coeffMap (algebraMap ℚ K)) (modularFunctionFieldC K N).toSubfield := by
    rw [modularFunctionField]
    refine adjoin_le_subfield ℚ _ ?_ ?_
    · rintro _ ⟨c, rfl⟩
      show coeffMap (algebraMap ℚ K) (algebraMap ℚ (LaurentSeries ℚ) c) ∈
        (modularFunctionFieldC K N).toSubfield
      rw [algebraMap_laurentSeries_eq_single, coeffMap_single,
        ← algebraMap_laurentSeries_eq_single]
      exact (modularFunctionFieldC K N).algebraMap_mem _
    · rintro y (rfl | rfl)
      · show coeffMap (algebraMap ℚ K) jq ∈ (modularFunctionFieldC K N).toSubfield
        rw [← jqModC_rat, coeffMap_jqModC]
        exact jqModC_mem K N
      · show coeffMap (algebraMap ℚ K) (qExpand ℚ N jq) ∈
          (modularFunctionFieldC K N).toSubfield
        rw [← jqModC_rat, coeffMap_qExpand, coeffMap_jqModC]
        exact jqNModC_mem K N
  exact hle hmem

end P2MW.S_ModularCurve_modularFunctionFieldC_eq_modularFunctionFieldFullC_of_charZero

attribute [-instance] ModularCurve.PhiGen.instNeZeroPhiGenCosetA
attribute [-simp] ModularCurve.evalAtJqN_X ModularCurve.qTwistFun_coeff ModularCurve.swapBivar_C_X ModularCurve.PhiGen.cosetA_succ ModularCurve.qTwist_coeff ModularCurve.PhiGen.cosetB_zero ModularCurve.PhiGen.cosetA_zero ModularCurve.qTwist_single ModularCurve.swapBivar_X ModularCurve.aeval_toRingHom_X ModularCurve.PhiGen.cosetB_succ ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL

theorem ModularCurve.modularFunctionFieldC_eq_modularFunctionFieldFullC_of_charZero
    (K : Type*) [Field K] [CharZero K] (N : ℕ) [NeZero N] :
    modularFunctionFieldC K N = modularFunctionFieldFullC K N := by level50_revert_exact @_root_.P2MW.S_ModularCurve_modularFunctionFieldC_eq_modularFunctionFieldFullC_of_charZero.solution
