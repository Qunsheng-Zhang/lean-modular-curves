/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Definitions.Def_ModularCurve_X0ModL
import Definitions.Def_ModularCurve_ArithmeticGalois
import Definitions.Def_EllipticCurve_FrobeniusTrace
import Definitions.Def_AlgebraicCurve_RegularProlongation
import Definitions.Def_ModularCurve_MazurStepThreeInputs
import PortModularCurve.ModularCurve_transcendental_jqModC
import PortModularCurve.ModularCurve_finrank_adjoin_jqModC_modularFunctionFieldFullC_eq_dedekindPsi
import PortModularCurve.ModularCurve_CompEq_finrank_adjoin_jBar_eq_dedekindPsi
import PortModularCurve.ModularCurve_dedekindPsi_pos
import PortModularCurve.ValuationSubring_residueField_charP_of_liesOverPrime
import Level50Port
import Mathlib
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

namespace P2MW.S_ModularCurve_exists_mem_integers_transcendental_residue_finrank_eq_of_regularProlongation_modularFunctionFieldBar
attribute [-instance] ModularCurve.PhiGen.instNeZeroPhiGenCosetA
attribute [-simp] ModularCurve.evalAtJqN_X ModularCurve.qTwistFun_coeff ModularCurve.swapBivar_C_X ModularCurve.PhiGen.cosetA_succ ModularCurve.qTwist_coeff ModularCurve.PhiGen.cosetB_zero ModularCurve.PhiGen.cosetA_zero ModularCurve.qTwist_single ModularCurve.swapBivar_X ModularCurve.aeval_toRingHom_X ModularCurve.PhiGen.cosetB_succ ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL
open AlgebraicCurve ModularCurve IsLocalRing
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 6400000

theorem solution
    (M : ℕ) [NeZero M]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    [IsAlgClosed (ResidueField ↥A)]
    (R : RegularProlongation A (modularFunctionFieldBar M)
        (modularFunctionFieldFullC (ResidueField ↥A) M))
    (hspec : ∀ (y : LaurentSeries ↥A)
        (hy : coeffMap A.subtype y ∈ modularFunctionFieldBar M),
      ∃ hint : (⟨coeffMap A.subtype y, hy⟩ : modularFunctionFieldBar M) ∈ R.integers,
        ((R.residue ⟨_, hint⟩ : modularFunctionFieldFullC (ResidueField ↥A) M)
            : LaurentSeries (ResidueField ↥A))
          = coeffMap (IsLocalRing.residue ↥A) y) :
    ∃ x : R.integers,
      Transcendental (ResidueField ↥A) (R.residue x)
      ∧ 0 < Module.finrank
          (IntermediateField.adjoin (ResidueField ↥A)
            ({R.residue x} : Set (modularFunctionFieldFullC (ResidueField ↥A) M)))
          (modularFunctionFieldFullC (ResidueField ↥A) M)
      ∧ Module.finrank
          (IntermediateField.adjoin (AlgebraicClosure ℚ)
            ({(x : modularFunctionFieldBar M)} : Set (modularFunctionFieldBar M)))
          (modularFunctionFieldBar M)
        = Module.finrank
          (IntermediateField.adjoin (ResidueField ↥A)
            ({R.residue x} : Set (modularFunctionFieldFullC (ResidueField ↥A) M)))
          (modularFunctionFieldFullC (ResidueField ↥A) M) := by
  set k := ResidueField ↥A with hk

  haveI : CharP k ℓ := ValuationSubring.residueField_charP_of_liesOverPrime A (Fact.out : ℓ.Prime) hA
  have hMk : (M : k) ≠ 0 := fun h => hℓM ((CharP.cast_eq_zero_iff k ℓ M).mp h)

  have hjeq : coeffEmb (AlgebraicClosure ℚ) jq = jqModC (AlgebraicClosure ℚ) := by
    show coeffMap (algebraMap ℚ (AlgebraicClosure ℚ)) (jqModC ℚ) = jqModC (AlgebraicClosure ℚ)
    exact coeffMap_jqModC (algebraMap ℚ (AlgebraicClosure ℚ))

  have hy : coeffMap A.subtype (jqModC ↥A) ∈ modularFunctionFieldBar M := by
    rw [coeffMap_jqModC A.subtype, ← hjeq]
    exact coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ) (jq_mem_full M)
  obtain ⟨hint, hres⟩ := hspec (jqModC ↥A) hy
  rw [coeffMap_jqModC (IsLocalRing.residue ↥A)] at hres

  have hreseq : R.residue ⟨⟨_, hy⟩, hint⟩
      = (⟨jqModC k, jqModC_mem_full k M⟩ : modularFunctionFieldFullC k M) :=
    Subtype.ext hres

  have hxeq : ((⟨⟨_, hy⟩, hint⟩ : R.integers) : modularFunctionFieldBar M) = jBar M := by
    refine Subtype.ext ?_
    show coeffMap A.subtype (jqModC ↥A) = coeffEmb (AlgebraicClosure ℚ) jq
    rw [coeffMap_jqModC A.subtype, hjeq]
  refine ⟨⟨_, hint⟩, ?_, ?_, ?_⟩
  ·
    intro halg
    exact transcendental_jqModC k (hres ▸ halg.algebraMap)
  ·
    rw [hreseq, finrank_adjoin_jqModC_modularFunctionFieldFullC_eq_dedekindPsi k M hMk]
    exact dedekindPsi_pos M (NeZero.ne M)
  ·
    rw [hxeq, hreseq,
      CompEq.finrank_adjoin_jBar_eq_dedekindPsi M,
      finrank_adjoin_jqModC_modularFunctionFieldFullC_eq_dedekindPsi k M hMk]

end P2MW.S_ModularCurve_exists_mem_integers_transcendental_residue_finrank_eq_of_regularProlongation_modularFunctionFieldBar

attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion ModularCurve.instIsDomainTensorProduct AlgebraicClosure.Rat.isGalois ModularCurve.PhiGen.instNeZeroPhiGenCosetA
attribute [-simp] ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd ModularCurve.coe_heckeBetaBarRingHom ModularCurve.coe_heckeBetaBar ModularCurve.coe_heckeAlphaBar AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom ModularCurve.coe_cuspidalDivisor₀ ModularCurve.qInftyPlaceBar_toValuationSubring ModularCurve.qSeriesBar_zero ModularCurve.qSeriesBar_add ModularCurve.cuspInftyFull_toValuationSubring ModularCurve.qInftyPlaceRat_toValuationSubring ModularCurve.qSeriesBar_mul ModularCurve.qSeriesBar_div ModularCurve.qSeriesBar_eq_zero_iff ModularCurve.coe_uniformizerBar ModularCurve.qSeriesBar_pow ModularCurve.cuspInfty_toValuationSubring ModularCurve.qSeriesBar_one ModularCurve.qSeriesBar_inv ModularCurve.qSeriesBar_sub ModularCurve.qSeriesBar_neg ModularCurve.coe_baseChangeEquiv_apply ModularCurve.baseChangeHom_tmul ModularCurve.evalAtJqN_X ModularCurve.qTwistFun_coeff ModularCurve.swapBivar_C_X
attribute [-simp] ModularCurve.PhiGen.cosetA_succ ModularCurve.qTwist_coeff ModularCurve.PhiGen.cosetB_zero ModularCurve.PhiGen.cosetA_zero ModularCurve.qTwist_single ModularCurve.swapBivar_X ModularCurve.aeval_toRingHom_X ModularCurve.PhiGen.cosetB_succ ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL
open AlgebraicCurve ModularCurve IsLocalRing
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
theorem ModularCurve.exists_mem_integers_transcendental_residue_finrank_eq_of_regularProlongation_modularFunctionFieldBar
    (M : ℕ) [NeZero M]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    [IsAlgClosed (ResidueField ↥A)]
    (R : RegularProlongation A (modularFunctionFieldBar M)
        (modularFunctionFieldFullC (ResidueField ↥A) M))
    (hspec : ∀ (y : LaurentSeries ↥A)
        (hy : coeffMap A.subtype y ∈ modularFunctionFieldBar M),
      ∃ hint : (⟨coeffMap A.subtype y, hy⟩ : modularFunctionFieldBar M) ∈ R.integers,
        ((R.residue ⟨_, hint⟩ : modularFunctionFieldFullC (ResidueField ↥A) M)
            : LaurentSeries (ResidueField ↥A))
          = coeffMap (IsLocalRing.residue ↥A) y) :
    ∃ x : R.integers,
      Transcendental (ResidueField ↥A) (R.residue x)
      ∧ 0 < Module.finrank
          (IntermediateField.adjoin (ResidueField ↥A)
            ({R.residue x} : Set (modularFunctionFieldFullC (ResidueField ↥A) M)))
          (modularFunctionFieldFullC (ResidueField ↥A) M)
      ∧ Module.finrank
          (IntermediateField.adjoin (AlgebraicClosure ℚ)
            ({(x : modularFunctionFieldBar M)} : Set (modularFunctionFieldBar M)))
          (modularFunctionFieldBar M)
        = Module.finrank
          (IntermediateField.adjoin (ResidueField ↥A)
            ({R.residue x} : Set (modularFunctionFieldFullC (ResidueField ↥A) M)))
          (modularFunctionFieldFullC (ResidueField ↥A) M) := by level50_revert_exact @_root_.P2MW.S_ModularCurve_exists_mem_integers_transcendental_residue_finrank_eq_of_regularProlongation_modularFunctionFieldBar.solution
