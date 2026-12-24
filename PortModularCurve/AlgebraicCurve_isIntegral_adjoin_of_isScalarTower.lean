/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Tower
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

namespace P2MW.S_AlgebraicCurve_isIntegral_adjoin_of_isScalarTower

set_option autoImplicit false

theorem solution {K L F : Type*} [CommRing K] [CommRing L] [CommRing F] [Algebra K L] [Algebra K F] [Algebra L F] [IsScalarTower K L F] {j x : F} (hx : IsIntegral (Algebra.adjoin K {j}) x) : IsIntegral (Algebra.adjoin L {j}) x := by
  have hsub : Algebra.adjoin K {j} ≤ Subalgebra.restrictScalars K (Algebra.adjoin L {j}) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr
      ((Subalgebra.mem_restrictScalars K).mpr (Algebra.subset_adjoin rfl)))
  let φ' : ↥(Algebra.adjoin K {j}) →+* ↥(Algebra.adjoin L {j}) :=
    { toFun := fun a => ⟨(a : F), (Subalgebra.mem_restrictScalars K).mp (hsub a.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ' (RingHom.id F) (by ext a; rfl) hx

end P2MW.S_AlgebraicCurve_isIntegral_adjoin_of_isScalarTower

theorem AlgebraicCurve.isIntegral_adjoin_of_isScalarTower {K L F : Type*} [CommRing K] [CommRing L] [CommRing F] [Algebra K L] [Algebra K F] [Algebra L F] [IsScalarTower K L F] {j x : F} (hx : IsIntegral (Algebra.adjoin K {j}) x) : IsIntegral (Algebra.adjoin L {j}) x := by level50_revert_exact @_root_.P2MW.S_AlgebraicCurve_isIntegral_adjoin_of_isScalarTower.solution
