/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Definitions.Def_AlgebraicCurve_Correspondence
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

namespace P2MW.S_AlgebraicCurve_Place_inertiaDegAlong_comp

set_option autoImplicit false

open IsDedekindDomain AlgebraicCurve

theorem solution {K F F' F'' : Type*} [Field K] [Field F] [Field F'] [Field F''] [Algebra K F] [Algebra K F'] [Algebra K F''] (φ : F →ₐ[K] F') (χ : F' →ₐ[K] F'') (hφ : φ.toRingHom.IsIntegral) (hχ : χ.toRingHom.IsIntegral) (hχφ : (χ.comp φ).toRingHom.IsIntegral) (W : Place K F'') : W.inertiaDegAlong (χ.comp φ) hχφ = W.inertiaDegAlong χ hχ * (W.restrictAlong χ hχ).inertiaDegAlong φ hφ := by
  letI iχ : Algebra F' F'' := algebraAlong χ
  haveI := isScalarTower_along χ
  haveI := isIntegral_along χ hχ
  letI iφ : Algebra F F' := algebraAlong φ
  haveI := isScalarTower_along φ
  haveI := isIntegral_along φ hφ

  let w : Place K F' := W.restrict F'
  let v : Place K F := w.restrict F

  letI iχφ : Algebra F F'' := algebraAlong (χ.comp φ)
  haveI := isScalarTower_along (χ.comp φ)
  haveI := isIntegral_along (χ.comp φ) hχφ
  letI : Algebra v.ResidueField W.ResidueField := (Place.restrictResidueMap F W).toAlgebra
  haveI : IsScalarTower v.ResidueField w.ResidueField W.ResidueField := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    show Place.restrictResidueMap F W (IsLocalRing.residue _ a)
      = Place.restrictResidueMap F' W (Place.restrictResidueMap F w (IsLocalRing.residue _ a))
    rw [Place.restrictResidueMap_residue, Place.restrictResidueMap_residue,
      Place.restrictResidueMap_residue]
    exact congrArg _ (Subtype.ext rfl)
  show Module.finrank v.ResidueField W.ResidueField
    = Module.finrank w.ResidueField W.ResidueField * Module.finrank v.ResidueField w.ResidueField
  rw [mul_comm]
  exact (Module.finrank_mul_finrank v.ResidueField w.ResidueField W.ResidueField).symm

end P2MW.S_AlgebraicCurve_Place_inertiaDegAlong_comp

open AlgebraicCurve
theorem AlgebraicCurve.Place.inertiaDegAlong_comp {K F F' F'' : Type*} [Field K] [Field F] [Field F'] [Field F''] [Algebra K F] [Algebra K F'] [Algebra K F''] (φ : F →ₐ[K] F') (χ : F' →ₐ[K] F'') (hφ : φ.toRingHom.IsIntegral) (hχ : χ.toRingHom.IsIntegral) (hχφ : (χ.comp φ).toRingHom.IsIntegral) (W : Place K F'') : W.inertiaDegAlong (χ.comp φ) hχφ = W.inertiaDegAlong χ hχ * (W.restrictAlong χ hχ).inertiaDegAlong φ hφ := by level50_revert_exact @_root_.P2MW.S_AlgebraicCurve_Place_inertiaDegAlong_comp.solution
