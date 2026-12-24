/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Definitions.Def_ModularCurve_HeckeOperator
import PortModularCurve.ModularCurve_finiteAlong_heckeBetaBar_of_modularPolynomialData
import PortModularCurve.ModularCurve_exists_modularPolynomialData_evalSymm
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

namespace P2MW.S_ModularCurve_finiteAlong_heckeBetaBar_of_prime
attribute [-simp] ModularCurve.jqNModC_one ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL

open ModularCurve AlgebraicCurve IntermediateField Polynomial

theorem solution (L : Type*) [Field L] [Algebra ℚ L] (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime] : AlgebraicCurve.FiniteAlong L (ModularCurve.heckeBetaBar L N ℓ) := by
  obtain ⟨data, hsymm⟩ := exists_modularPolynomialData_evalSymm ℓ
  exact finiteAlong_heckeBetaBar_of_modularPolynomialData L data hsymm Fact.out N

end P2MW.S_ModularCurve_finiteAlong_heckeBetaBar_of_prime

attribute [-instance] ModularCurve.PhiGen.instNeZeroPhiGenCosetA
attribute [-simp] ModularCurve.evalAtJqN_X ModularCurve.qTwistFun_coeff ModularCurve.swapBivar_C_X ModularCurve.PhiGen.cosetA_succ ModularCurve.qTwist_coeff ModularCurve.PhiGen.cosetB_zero ModularCurve.PhiGen.cosetA_zero ModularCurve.qTwist_single ModularCurve.swapBivar_X ModularCurve.aeval_toRingHom_X ModularCurve.PhiGen.cosetB_succ ModularCurve.jqNModC_one ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL

theorem ModularCurve.finiteAlong_heckeBetaBar_of_prime (L : Type*) [Field L] [Algebra ℚ L] (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime] : AlgebraicCurve.FiniteAlong L (ModularCurve.heckeBetaBar L N ℓ) := by level50_revert_exact @_root_.P2MW.S_ModularCurve_finiteAlong_heckeBetaBar_of_prime.solution
