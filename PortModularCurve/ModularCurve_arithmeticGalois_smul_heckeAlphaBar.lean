/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Definitions.Def_ModularCurve_HeckeOperator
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

namespace P2MW.S_ModularCurve_arithmeticGalois_smul_heckeAlphaBar

open ModularCurve AlgebraicCurve AlgebraicCurve.SemilinearAut IntermediateField HahnSeries

theorem solution {L : Type*} [Field L] [Algebra ℚ L] (N ℓ : ℕ) [NeZero N] [NeZero ℓ] (σ : L ≃ₐ[ℚ] L) (x : ModularCurve.laurentBaseChange L (ModularCurve.modularFunctionFieldFull N)) : ModularCurve.arithmeticGalois (ModularCurve.modularFunctionFieldFull (N * ℓ)) σ • (ModularCurve.heckeAlphaBar L N ℓ x) = ModularCurve.heckeAlphaBar L N ℓ (ModularCurve.arithmeticGalois (ModularCurve.modularFunctionFieldFull N) σ • x) :=
  Subtype.ext <|
    (coe_arithmeticGalois_smul (modularFunctionFieldFull (N * ℓ)) σ
        (heckeAlphaBar L N ℓ x)).trans <|
      ((congrArg (coeffMap (σ : L →+* L)) (coe_heckeAlphaBar N ℓ x)).trans
        ((coe_arithmeticGalois_smul (modularFunctionFieldFull N) σ x).symm.trans
          (coe_heckeAlphaBar N ℓ
            (arithmeticGalois (modularFunctionFieldFull N) σ • x)).symm))

end P2MW.S_ModularCurve_arithmeticGalois_smul_heckeAlphaBar

theorem ModularCurve.arithmeticGalois_smul_heckeAlphaBar {L : Type*} [Field L] [Algebra ℚ L] (N ℓ : ℕ) [NeZero N] [NeZero ℓ] (σ : L ≃ₐ[ℚ] L) (x : ModularCurve.laurentBaseChange L (ModularCurve.modularFunctionFieldFull N)) : ModularCurve.arithmeticGalois (ModularCurve.modularFunctionFieldFull (N * ℓ)) σ • (ModularCurve.heckeAlphaBar L N ℓ x) = ModularCurve.heckeAlphaBar L N ℓ (ModularCurve.arithmeticGalois (ModularCurve.modularFunctionFieldFull N) σ • x) := by level50_revert_exact @_root_.P2MW.S_ModularCurve_arithmeticGalois_smul_heckeAlphaBar.solution
