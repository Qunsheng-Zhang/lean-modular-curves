/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Definitions.Def_AlgebraicCurve_Correspondence
import Definitions.Def_ModularCurve_DegeneracyTower
import Level50IndexDefs
import PortModularCurve.AlgebraicCurve_Divisor_pullbackAlong_pushforwardAlong_eq_pushforwardAlong_pullbackAlong
import PortModularCurve.AlgebraicCurve_finiteAlong_comp
import PortModularCurve.ModularCurve_towerInclBar_finiteAlong
import PortModularCurve.ModularCurve_towerSubstBar_finiteAlong
import PortModularCurve.ModularCurve_heckeOperatorsCommuteBar_of_heckeExchangeAt
import PortModularCurve.ModularCurve_finrankAlong_towerSubstBar_comp_heckeAlphaBar
import PortModularCurve.ModularCurve_heckeRoof_adjoin_range_union_eq_top
import PortModularCurve.ModularCurve_hasPrincipalDivisors_modularFunctionFieldBar
import PortModularCurve.ModularCurve_modularPolynomialFamily
import PortModularCurve.ModularCurve_functionFieldGeneration
import PortModularCurve.AlgebraicCurve_separableAlong_of_charZero
import PortModularCurve.ModularCurve_heckeAlphaBarIntegral_of_prime
import PortModularCurve.ModularCurve_towerSubstBar_isIntegral
import Level50Port
import Definitions.Def_ModularCurve_HeckeModule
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

namespace P2MW.S_ModularCurve_heckeOperatorsCommuteBar
attribute [-instance] AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation ModularCurve.instIsDomainTensorProduct AlgebraicClosure.Rat.isGalois
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jqNModC_one ModularCurve.reduceModBivar_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceModBivar_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jqNMod_one ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero
attribute [-simp] ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL ModularCurve.coe_baseChangeEquiv_apply ModularCurve.baseChangeHom_tmul ModularCurve.qInftyPlaceBar_toValuationSubring ModularCurve.qSeriesBar_zero ModularCurve.qSeriesBar_add ModularCurve.cuspInftyFull_toValuationSubring ModularCurve.qInftyPlaceRat_toValuationSubring ModularCurve.qSeriesBar_mul ModularCurve.qSeriesBar_div ModularCurve.qSeriesBar_eq_zero_iff ModularCurve.coe_uniformizerBar ModularCurve.qSeriesBar_pow ModularCurve.cuspInfty_toValuationSubring ModularCurve.qSeriesBar_one ModularCurve.qSeriesBar_inv ModularCurve.qSeriesBar_sub ModularCurve.qSeriesBar_neg ModularCurve.coe_cuspidalDivisor₀ ModularCurve.eisensteinNumerator_nineteen ModularCurve.eisensteinNumerator_seventeen ModularCurve.eisensteinNumerator_eleven ModularCurve.eisensteinNumerator_five ModularCurve.eisensteinNumerator_seven ModularCurve.eisensteinNumerator_twentythree ModularCurve.eisensteinNumerator_thirteen ModularCurve.constantCoeff_dedekindEtaUnitQ

open AlgebraicCurve ModularCurve

section Discharge

variable (L : Type*) [Field L] [Algebra ℚ L] (N ℓ ℓ' M : ℕ) [NeZero N] [NeZero ℓ] [NeZero ℓ'] [NeZero M]

theorem heckeExchangeAt_of_WEX (hM : M = N * ℓ * ℓ')
    (hfin : FiniteAlong L ((towerSubstBar L (N * ℓ') ℓ (dvd_of_eq_roof N ℓ ℓ' M hM).2).comp
      (heckeAlphaBar L N ℓ')))
    (hsep : SeparableAlong L ((towerSubstBar L (N * ℓ') ℓ (dvd_of_eq_roof N ℓ ℓ' M hM).2).comp
      (heckeAlphaBar L N ℓ')))
    (hgen : Algebra.adjoin L
      (Set.range (towerSubstBar L (N * ℓ') ℓ (dvd_of_eq_roof N ℓ ℓ' M hM).2) ∪
        Set.range (towerInclBar L (dvd_of_eq_roof N ℓ ℓ' M hM).1)) = ⊤)
    (hLD : finrankAlong L ((towerSubstBar L (N * ℓ') ℓ (dvd_of_eq_roof N ℓ ℓ' M hM).2).comp
        (heckeAlphaBar L N ℓ')) =
      finrankAlong L (heckeAlphaBar L N ℓ') * finrankAlong L (heckeBetaBar L N ℓ)) :
    HeckeExchangeAt L N ℓ ℓ' M hM := by
  intro _ _ hβ hα' hu hu' D
  exact AlgebraicCurve.Divisor.pullbackAlong_pushforwardAlong_eq_pushforwardAlong_pullbackAlong
    (heckeAlphaBar L N ℓ') (heckeBetaBar L N ℓ)
    (towerSubstBar L (N * ℓ') ℓ (dvd_of_eq_roof N ℓ ℓ' M hM).2)
    (towerInclBar L (dvd_of_eq_roof N ℓ ℓ' M hM).1)
    hα' hβ hu' hu (heckeSquareBar_commutes L ℓ ℓ' _ _) hfin hsep hgen hLD D

end Discharge

section Roof

variable (L : Type*) [Field L] [Algebra ℚ L] (N ℓ ℓ' M : ℕ) [NeZero N] [Fact (Nat.Prime ℓ)]
  [Fact (Nat.Prime ℓ')] [NeZero M]

theorem hfin_of_legR (hM : M = N * ℓ * ℓ') :
    FiniteAlong L ((towerSubstBar L (N * ℓ') ℓ (dvd_of_eq_roof N ℓ ℓ' M hM).2).comp
      (heckeAlphaBar L N ℓ')) :=
  finiteAlong_comp (heckeAlphaBar L N ℓ') (towerSubstBar L (N * ℓ') ℓ (dvd_of_eq_roof N ℓ ℓ' M hM).2)
    (towerInclBar_finiteAlong L (dvd_mul_right N ℓ'))
    (towerSubstBar_finiteAlong L ℓ (dvd_of_eq_roof N ℓ ℓ' M hM).2)

theorem heckeExchangeAt_of_rows (hM : M = N * ℓ * ℓ') (hne : ℓ ≠ ℓ')
    (hgenQ : FunctionFieldGeneration M) (data' : ModularPolynomialData ℓ')
    (hsep : SeparableAlong L ((towerSubstBar L (N * ℓ') ℓ (dvd_of_eq_roof N ℓ ℓ' M hM).2).comp
      (heckeAlphaBar L N ℓ'))) :
    HeckeExchangeAt L N ℓ ℓ' M hM :=
  heckeExchangeAt_of_WEX L N ℓ ℓ' M hM (hfin_of_legR L N ℓ ℓ' M hM) hsep
    (heckeRoof_adjoin_range_union_eq_top L N ℓ ℓ' M hM hgenQ data')
    (finrankAlong_towerSubstBar_comp_heckeAlphaBar L N ℓ ℓ' M hM hne)

end Roof

theorem heckeOperatorsCommuteBar_of_rows (N : ℕ) [NeZero N]
    (hP : ∀ (M : ℕ) [NeZero M], HasPrincipalDivisors (AlgebraicClosure ℚ) (modularFunctionFieldBar M))
    (hsepS : ∀ (ℓ ℓ' M : ℕ) [Fact ℓ.Prime] [Fact ℓ'.Prime] [NeZero M] (hM : M = N * ℓ * ℓ'), ℓ ≠ ℓ' →
      SeparableAlong (AlgebraicClosure ℚ)
        ((towerSubstBar (AlgebraicClosure ℚ) (N * ℓ') ℓ (dvd_of_eq_roof N ℓ ℓ' M hM).2).comp
          (heckeAlphaBar (AlgebraicClosure ℚ) N ℓ')))
    (hgenAll : ∀ (M : ℕ) [NeZero M], FunctionFieldGeneration M)
    (dataAll : ∀ (p : ℕ) [Fact p.Prime], ModularPolynomialData p) :
    HeckeOperatorsCommuteBar N :=
  heckeOperatorsCommuteBar_of_heckeExchangeAt N hP
    (fun ℓ ℓ' M _ _ _ hM hne =>
      heckeExchangeAt_of_rows (AlgebraicClosure ℚ) N ℓ ℓ' M hM hne (hgenAll M) (dataAll ℓ')
        (hsepS ℓ ℓ' M hM hne))

section Dischargers

open ModularCurve.PhiGen

theorem hP_of_rows (M : ℕ) [NeZero M] :
    HasPrincipalDivisors (AlgebraicClosure ℚ) (modularFunctionFieldBar M) :=
  hasPrincipalDivisors_modularFunctionFieldBar modularPolynomialFamily M

noncomputable def dataAll_of_rows (p : ℕ) [hp : Fact p.Prime] : ModularPolynomialData p :=
  (modularPolynomialFamily p hp.out).choose

theorem hsepS_of_rows (N ℓ ℓ' M : ℕ) [NeZero N] [Fact ℓ.Prime] [Fact ℓ'.Prime] [NeZero M]
    (hM : M = N * ℓ * ℓ') :
    SeparableAlong (AlgebraicClosure ℚ)
      ((towerSubstBar (AlgebraicClosure ℚ) (N * ℓ') ℓ (dvd_of_eq_roof N ℓ ℓ' M hM).2).comp
        (heckeAlphaBar (AlgebraicClosure ℚ) N ℓ')) :=
  separableAlong_of_charZero _
    (RingHom.IsIntegral.trans _ _ (heckeAlphaBarIntegral_of_prime (AlgebraicClosure ℚ) N ℓ')
      (towerSubstBar_isIntegral (AlgebraicClosure ℚ) ℓ (dvd_of_eq_roof N ℓ ℓ' M hM).2))

end Dischargers

theorem solution (N : ℕ) [NeZero N] : ModularCurve.HeckeOperatorsCommuteBar N :=
  heckeOperatorsCommuteBar_of_rows N (fun M _ => hP_of_rows M)
    (fun ℓ ℓ' M _ _ _ hM _ => hsepS_of_rows N ℓ ℓ' M hM)
    (fun M _ => functionFieldGeneration M) (fun p _ => dataAll_of_rows p)

end P2MW.S_ModularCurve_heckeOperatorsCommuteBar

attribute [-instance] AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation ModularCurve.PhiGen.instNeZeroPhiGenCosetA ModularCurve.instIsDomainTensorProduct AlgebraicClosure.Rat.isGalois
attribute [-simp] ModularCurve.coe_towerInclBar ModularCurve.coe_towerSubstBar AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jqNModC_one ModularCurve.reduceModBivar_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceModBivar_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jqNMod_one ModularCurve.evalAtJqN_X ModularCurve.qTwistFun_coeff
attribute [-simp] ModularCurve.swapBivar_C_X ModularCurve.PhiGen.cosetA_succ ModularCurve.qTwist_coeff ModularCurve.PhiGen.cosetB_zero ModularCurve.PhiGen.cosetA_zero ModularCurve.qTwist_single ModularCurve.swapBivar_X ModularCurve.aeval_toRingHom_X ModularCurve.PhiGen.cosetB_succ ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL ModularCurve.coe_baseChangeEquiv_apply ModularCurve.baseChangeHom_tmul ModularCurve.qInftyPlaceBar_toValuationSubring ModularCurve.qSeriesBar_zero ModularCurve.qSeriesBar_add ModularCurve.cuspInftyFull_toValuationSubring ModularCurve.qInftyPlaceRat_toValuationSubring ModularCurve.qSeriesBar_mul ModularCurve.qSeriesBar_div ModularCurve.qSeriesBar_eq_zero_iff ModularCurve.coe_uniformizerBar ModularCurve.qSeriesBar_pow ModularCurve.cuspInfty_toValuationSubring ModularCurve.qSeriesBar_one ModularCurve.qSeriesBar_inv ModularCurve.qSeriesBar_sub ModularCurve.qSeriesBar_neg ModularCurve.coe_cuspidalDivisor₀ ModularCurve.eisensteinNumerator_nineteen ModularCurve.eisensteinNumerator_seventeen ModularCurve.eisensteinNumerator_eleven ModularCurve.eisensteinNumerator_five
attribute [-simp] ModularCurve.eisensteinNumerator_seven ModularCurve.eisensteinNumerator_twentythree ModularCurve.eisensteinNumerator_thirteen ModularCurve.constantCoeff_dedekindEtaUnitQ

theorem ModularCurve.heckeOperatorsCommuteBar (N : ℕ) [NeZero N] : ModularCurve.HeckeOperatorsCommuteBar N := by level50_revert_exact @_root_.P2MW.S_ModularCurve_heckeOperatorsCommuteBar.solution
