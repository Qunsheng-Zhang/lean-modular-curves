/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Definitions.Def_ModularCurve_DegeneracyTower
import Definitions.Def_ModularCurve_HeckeModule
import PortModularCurve.ModularCurve_heckeDivBar_comm_of_heckeExchangeAt
import PortModularCurve.ModularCurve_towerInclBar_isIntegral
import PortModularCurve.ModularCurve_towerSubstBar_isIntegral
import PortModularCurve.AlgebraicCurve_Pic0_correspondence_correspondence_comm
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

namespace P2MW.S_ModularCurve_heckeOperatorBar_comm_of_heckeExchangeAt
attribute [-instance] ModularCurve.PhiGen.instNeZeroPhiGenCosetA
attribute [-simp] ModularCurve.jqNModC_one ModularCurve.evalAtJqN_X ModularCurve.qTwistFun_coeff ModularCurve.swapBivar_C_X ModularCurve.PhiGen.cosetA_succ ModularCurve.qTwist_coeff ModularCurve.PhiGen.cosetB_zero ModularCurve.PhiGen.cosetA_zero ModularCurve.qTwist_single ModularCurve.swapBivar_X ModularCurve.aeval_toRingHom_X ModularCurve.PhiGen.cosetB_succ ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL

set_option autoImplicit false

open ModularCurve AlgebraicCurve

theorem solution (N ℓ ℓ' M : ℕ) [NeZero N] [Fact ℓ.Prime] [Fact ℓ'.Prime] [NeZero M] (hM : M = N * ℓ * ℓ') (hM' : M = N * ℓ' * ℓ) [HasPrincipalDivisors (AlgebraicClosure ℚ) (modularFunctionFieldBar (N * ℓ))] [HasPrincipalDivisors (AlgebraicClosure ℚ) (modularFunctionFieldBar (N * ℓ'))] [HasPrincipalDivisors (AlgebraicClosure ℚ) (modularFunctionFieldBar M)] (hex : HeckeExchangeAt (AlgebraicClosure ℚ) N ℓ ℓ' M hM) (hex' : HeckeExchangeAt (AlgebraicClosure ℚ) N ℓ' ℓ M hM') : heckeOperatorBar N ⟨ℓ, Fact.out⟩ * heckeOperatorBar N ⟨ℓ', Fact.out⟩ = heckeOperatorBar N ⟨ℓ', Fact.out⟩ * heckeOperatorBar N ⟨ℓ, Fact.out⟩ := by
  set L := AlgebraicClosure ℚ
  by_cases h₁ : HeckeInputsAlong L N ℓ
  swap
  · have z : heckeOperatorBar N ⟨ℓ, Fact.out⟩ = 0 := by
      apply LinearMap.ext; intro x
      rw [heckeOperatorBar_apply]
      show heckeOperatorAlong L N ℓ x = 0
      rw [heckeOperatorAlong_of_not h₁]; rfl
    rw [z, mul_zero, zero_mul]
  by_cases h₂ : HeckeInputsAlong L N ℓ'
  swap
  · have z : heckeOperatorBar N ⟨ℓ', Fact.out⟩ = 0 := by
      apply LinearMap.ext; intro x
      rw [heckeOperatorBar_apply]
      show heckeOperatorAlong L N ℓ' x = 0
      rw [heckeOperatorAlong_of_not h₂]; rfl
    rw [z, mul_zero, zero_mul]
  obtain ⟨hα, hβ, _, hfin, hFI, hN⟩ := h₁
  obtain ⟨hα', hβ', _, hfin', hFI', hN'⟩ := h₂
  apply LinearMap.ext; intro x
  show heckeOperatorAlong L N ℓ (heckeOperatorAlong L N ℓ' x) = heckeOperatorAlong L N ℓ' (heckeOperatorAlong L N ℓ x)
  rw [heckeOperatorAlong_eq hα hβ hFI hfin hN, heckeOperatorAlong_eq hα' hβ' hFI' hfin' hN']
  refine AlgebraicCurve.Pic0.correspondence_correspondence_comm _ _ _ _ hβ hα hβ' hα' hFI hfin hN hFI' hfin' hN'
    (fun D => ?_) x
  exact ModularCurve.heckeDivBar_comm_of_heckeExchangeAt L hM hM' hα hβ hα' hβ'
    (ModularCurve.towerInclBar_isIntegral L _) (ModularCurve.towerSubstBar_isIntegral L ℓ _)
    (ModularCurve.towerInclBar_isIntegral L _) (ModularCurve.towerSubstBar_isIntegral L ℓ' _) hex hex' D

end P2MW.S_ModularCurve_heckeOperatorBar_comm_of_heckeExchangeAt

attribute [-instance] ModularCurve.PhiGen.instNeZeroPhiGenCosetA
attribute [-simp] ModularCurve.jqNModC_one ModularCurve.evalAtJqN_X ModularCurve.qTwistFun_coeff ModularCurve.swapBivar_C_X ModularCurve.PhiGen.cosetA_succ ModularCurve.qTwist_coeff ModularCurve.PhiGen.cosetB_zero ModularCurve.PhiGen.cosetA_zero ModularCurve.qTwist_single ModularCurve.swapBivar_X ModularCurve.aeval_toRingHom_X ModularCurve.PhiGen.cosetB_succ ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL

open ModularCurve AlgebraicCurve
theorem ModularCurve.heckeOperatorBar_comm_of_heckeExchangeAt (N ℓ ℓ' M : ℕ) [NeZero N] [Fact ℓ.Prime] [Fact ℓ'.Prime] [NeZero M] (hM : M = N * ℓ * ℓ') (hM' : M = N * ℓ' * ℓ) [HasPrincipalDivisors (AlgebraicClosure ℚ) (modularFunctionFieldBar (N * ℓ))] [HasPrincipalDivisors (AlgebraicClosure ℚ) (modularFunctionFieldBar (N * ℓ'))] [HasPrincipalDivisors (AlgebraicClosure ℚ) (modularFunctionFieldBar M)] (hex : HeckeExchangeAt (AlgebraicClosure ℚ) N ℓ ℓ' M hM) (hex' : HeckeExchangeAt (AlgebraicClosure ℚ) N ℓ' ℓ M hM') : heckeOperatorBar N ⟨ℓ, Fact.out⟩ * heckeOperatorBar N ⟨ℓ', Fact.out⟩ = heckeOperatorBar N ⟨ℓ', Fact.out⟩ * heckeOperatorBar N ⟨ℓ, Fact.out⟩ := by level50_revert_exact @_root_.P2MW.S_ModularCurve_heckeOperatorBar_comm_of_heckeExchangeAt.solution
