/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Definitions.Def_AlgebraicCurve_DivisorClassGroup
import PortModularCurve.AlgebraicCurve_Place_mem_toValuationSubring_of_isIntegral_adjoin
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

namespace P2MW.S_AlgebraicCurve_Place_ord_eq_zero_of_isIntegral_adjoin

set_option autoImplicit false

open AlgebraicCurve

theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F) {j x : F} (hj : j ∈ v.toValuationSubring) (hx : IsIntegral (Algebra.adjoin K {j}) x) (hx' : IsIntegral (Algebra.adjoin K {j}) x⁻¹) : v.ord x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact v.ord_zero
  · have hxa : x ∈ v.toValuationSubring :=
      v.mem_toValuationSubring_of_isIntegral_adjoin hj hx
    have hxi : x⁻¹ ∈ v.toValuationSubring :=
      v.mem_toValuationSubring_of_isIntegral_adjoin hj hx'
    have hunit : IsUnit (⟨x, hxa⟩ : v.toValuationSubring) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨x⁻¹, hxi⟩, ?_⟩
      ext
      simp [mul_inv_cancel₀ hx0]
    have h1 : v.adicValuation x = 1 :=
      (v.adicValuation_coe_eq_one_iff ⟨x, hxa⟩).mpr hunit
    simp [AlgebraicCurve.Place.ord, h1]

end P2MW.S_AlgebraicCurve_Place_ord_eq_zero_of_isIntegral_adjoin

open AlgebraicCurve
theorem AlgebraicCurve.Place.ord_eq_zero_of_isIntegral_adjoin {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F) {j x : F} (hj : j ∈ v.toValuationSubring) (hx : IsIntegral (Algebra.adjoin K {j}) x) (hx' : IsIntegral (Algebra.adjoin K {j}) x⁻¹) : v.ord x = 0 := by level50_revert_exact @_root_.P2MW.S_AlgebraicCurve_Place_ord_eq_zero_of_isIntegral_adjoin.solution
