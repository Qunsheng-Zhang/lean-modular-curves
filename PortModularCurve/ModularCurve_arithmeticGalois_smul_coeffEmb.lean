/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Definitions.Def_ModularCurve_ArithmeticGalois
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

namespace P2MW.S_ModularCurve_arithmeticGalois_smul_coeffEmb

open ModularCurve AlgebraicCurve IntermediateField HahnSeries

theorem solution {L : Type*} [Field L] [Algebra ℚ L] (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) (σ : L ≃ₐ[ℚ] L) {x : LaurentSeries ℚ} (hx : x ∈ F₀) : ModularCurve.arithmeticGalois F₀ σ • (⟨ModularCurve.coeffEmb L x, ModularCurve.coeffEmb_mem_laurentBaseChange L hx⟩ : ModularCurve.laurentBaseChange L F₀) = ⟨ModularCurve.coeffEmb L x, ModularCurve.coeffEmb_mem_laurentBaseChange L hx⟩ :=
  by
  apply Subtype.ext
  rw [coe_arithmeticGalois_smul]
  exact coeffMap_coeffEmb σ x

end P2MW.S_ModularCurve_arithmeticGalois_smul_coeffEmb

theorem ModularCurve.arithmeticGalois_smul_coeffEmb {L : Type*} [Field L] [Algebra ℚ L] (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) (σ : L ≃ₐ[ℚ] L) {x : LaurentSeries ℚ} (hx : x ∈ F₀) : ModularCurve.arithmeticGalois F₀ σ • (⟨ModularCurve.coeffEmb L x, ModularCurve.coeffEmb_mem_laurentBaseChange L hx⟩ : ModularCurve.laurentBaseChange L F₀) = ⟨ModularCurve.coeffEmb L x, ModularCurve.coeffEmb_mem_laurentBaseChange L hx⟩ := by level50_revert_exact @_root_.P2MW.S_ModularCurve_arithmeticGalois_smul_coeffEmb.solution
