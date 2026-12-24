/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Definitions.Def_ModularCurve_HeckeOperator
import PortModularCurve.AlgebraicCurve_SemilinearAut_pic0_correspondence_smul
import PortModularCurve.ModularCurve_arithmeticGalois_smul_heckeAlphaBar
import PortModularCurve.ModularCurve_arithmeticGalois_smul_heckeBetaBar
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

namespace P2MW.S_ModularCurve_heckePic0Bar_smul

open ModularCurve AlgebraicCurve AlgebraicCurve.SemilinearAut

theorem solution {L : Type*} [Field L] [Algebra ℚ L] {N ℓ : ℕ} [NeZero N] [NeZero ℓ]
    (hα : ModularCurve.HeckeAlphaBarIntegral L N ℓ) (hβ : ModularCurve.HeckeBetaBarIntegral L N ℓ)
    [AlgebraicCurve.HasPrincipalDivisors L
      (ModularCurve.laurentBaseChange L (ModularCurve.modularFunctionFieldFull (N * ℓ)))]
    (hFI : AlgebraicCurve.FundamentalIdentityAlong L (ModularCurve.heckeBetaBar L N ℓ) hβ)
    (hfin : AlgebraicCurve.FiniteAlong L (ModularCurve.heckeAlphaBar L N ℓ))
    (hN : AlgebraicCurve.NormFormulaAlong L (ModularCurve.heckeAlphaBar L N ℓ) hfin)
    (σ : L ≃ₐ[ℚ] L)
    (c : AlgebraicCurve.Pic0 L
      (ModularCurve.laurentBaseChange L (ModularCurve.modularFunctionFieldFull N))) :
    ModularCurve.heckePic0Bar hα hβ hFI hfin hN (σ • c)
      = σ • ModularCurve.heckePic0Bar hα hβ hFI hfin hN c := by

  rw [ModularCurve.galois_smul_pic0_def, ModularCurve.galois_smul_pic0_def]
  exact AlgebraicCurve.SemilinearAut.pic0_correspondence_smul
    (heckeBetaBar L N ℓ) (heckeAlphaBar L N ℓ) hβ hα hFI hfin hN
    (g' := arithmeticGalois (modularFunctionFieldFull (N * ℓ)) σ)
    (fun x => arithmeticGalois_smul_heckeBetaBar N ℓ σ x)
    (fun x => arithmeticGalois_smul_heckeAlphaBar N ℓ σ x) c

end P2MW.S_ModularCurve_heckePic0Bar_smul

theorem ModularCurve.heckePic0Bar_smul {L : Type*} [Field L] [Algebra ℚ L] {N ℓ : ℕ} [NeZero N] [NeZero ℓ] (hα : ModularCurve.HeckeAlphaBarIntegral L N ℓ) (hβ : ModularCurve.HeckeBetaBarIntegral L N ℓ) [AlgebraicCurve.HasPrincipalDivisors L (ModularCurve.laurentBaseChange L (ModularCurve.modularFunctionFieldFull (N * ℓ)))] (hFI : AlgebraicCurve.FundamentalIdentityAlong L (ModularCurve.heckeBetaBar L N ℓ) hβ) (hfin : AlgebraicCurve.FiniteAlong L (ModularCurve.heckeAlphaBar L N ℓ)) (hN : AlgebraicCurve.NormFormulaAlong L (ModularCurve.heckeAlphaBar L N ℓ) hfin) (σ : L ≃ₐ[ℚ] L) (c : AlgebraicCurve.Pic0 L (ModularCurve.laurentBaseChange L (ModularCurve.modularFunctionFieldFull N))) : ModularCurve.heckePic0Bar hα hβ hFI hfin hN (σ • c) = σ • ModularCurve.heckePic0Bar hα hβ hFI hfin hN c := by level50_revert_exact @_root_.P2MW.S_ModularCurve_heckePic0Bar_smul.solution
