/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Mathlib
import Definitions.Def_ModularCurve_PeriodMap
import Level50IndexDefs
import Definitions.Def_ModularCurve_CuspSpace
import PortModularCurve.ModularCurve_Period_six_mul_finrank_parabolicHoms_add_le_index
import PortModularCurve.ModularCurve_natCard_fixedPoints_S_cosets_Gamma0_eq_nuTwo
import PortModularCurve.ModularCurve_natCard_fixedPoints_ST_cosets_Gamma0_eq_nuThree
import Level50Index
import Level50Cusps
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

namespace P2MW.S_ModularCurve_finrank_parabolicHoms_le_two_mul_genusFormula
attribute [-instance] ModularCurve.instFiniteProjectiveLine ModularCurve.unimodularRowSetoid ModularCurve.PhiGen.instNeZeroPhiGenCosetA
attribute [-simp] ModularCurve.ProjectiveLine.map_mk ModularCurve.evalAtJqN_X ModularCurve.qTwistFun_coeff ModularCurve.swapBivar_C_X ModularCurve.PhiGen.cosetA_succ ModularCurve.qTwist_coeff ModularCurve.PhiGen.cosetB_zero ModularCurve.PhiGen.cosetA_zero ModularCurve.qTwist_single ModularCurve.swapBivar_X ModularCurve.aeval_toRingHom_X ModularCurve.PhiGen.cosetB_succ ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single

theorem solution (N : ℕ) [NeZero N]
    (K : Type*) [Field K] [CharZero K] :
    (Module.finrank K (ModularCurve.Period.parabolicHoms K (CongruenceSubgroup.Gamma0 N) K) : ℚ) ≤
      2 * ModularCurve.genusFormula N := by
  have hE := ModularCurve.Period.six_mul_finrank_parabolicHoms_add_le_index N K
  rw [ModularCurve.natCard_fixedPoints_S_cosets_Gamma0_eq_nuTwo N,
    ModularCurve.natCard_fixedPoints_ST_cosets_Gamma0_eq_nuThree N,
    ModularCurve.Gamma0_index N,
    ModularCurve.CuspSpace.card_cuspSpace_eq_cuspCount (NeZero.ne N)] at hE
  have hQ : (6 * Module.finrank K
        (ModularCurve.Period.parabolicHoms K (CongruenceSubgroup.Gamma0 N) K)
      + 6 * ModularCurve.cuspCount N + 3 * ModularCurve.nuTwo N + 4 * ModularCurve.nuThree N : ℚ)
      ≤ 12 + ModularCurve.dedekindPsi N := by
    exact_mod_cast hE
  unfold ModularCurve.genusFormula
  linarith

end P2MW.S_ModularCurve_finrank_parabolicHoms_le_two_mul_genusFormula

attribute [-instance] ModularCurve.CuspSpace.instNonempty ModularCurve.CuspSpace.instSubsingletonOfOne ModularCurve.CuspSpace.instFinite ModularCurve.instFiniteProjectiveLine ModularCurve.unimodularRowSetoid ModularCurve.PhiGen.instNeZeroPhiGenCosetA
attribute [-simp] ModularCurve.CuspSpace.cuspDenomAux_infty ModularCurve.CuspSpace.cuspDenomAux_coe ModularCurve.CuspSpace.cuspDenom_mk_zero ModularCurve.CuspSpace.cuspDenom_mk_infty ModularCurve.mapGL_apply_coe ModularCurve.ratPoint_one_zero ModularCurve.ratPoint_zero_right ModularCurve.CuspSpace.fromCoset_mk ModularCurve.CuspSpace.cuspDenom_mk ModularCurve.ratPoint_zero_one ModularCurve.ProjectiveLine.map_mk ModularCurve.evalAtJqN_X ModularCurve.qTwistFun_coeff ModularCurve.swapBivar_C_X ModularCurve.PhiGen.cosetA_succ ModularCurve.qTwist_coeff ModularCurve.PhiGen.cosetB_zero ModularCurve.PhiGen.cosetA_zero ModularCurve.qTwist_single ModularCurve.swapBivar_X ModularCurve.aeval_toRingHom_X ModularCurve.PhiGen.cosetB_succ ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single

theorem ModularCurve.finrank_parabolicHoms_le_two_mul_genusFormula (N : ℕ) [NeZero N]
    (K : Type*) [Field K] [CharZero K] :
    (Module.finrank K (ModularCurve.Period.parabolicHoms K (CongruenceSubgroup.Gamma0 N) K) : ℚ) ≤
      2 * ModularCurve.genusFormula N := by level50_revert_exact @_root_.P2MW.S_ModularCurve_finrank_parabolicHoms_le_two_mul_genusFormula.solution
