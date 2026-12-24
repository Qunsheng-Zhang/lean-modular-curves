/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Level50IndexDefs
import Definitions.Def_ModularCurve_JqCoeff
import PortModularCurve.ModularCurve_coeffMap_qExpand
import PortModularCurve.ModularCurve_coeffMap_injective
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

namespace P2MW.S_ModularCurve_ModularPolynomialData_eval_jqNModC_of_mul_eq_zero

open ModularCurve IntermediateField Polynomial

private theorem coeffMap_jqNModC {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) [NeZero n] :
    coeffMap f (jqNModC R n) = jqNModC S n := by
  unfold jqNModC
  rw [coeffMap_qExpand]
  exact congrArg (qExpand S n) (map_jqModC f)

private theorem coeffMap_eval₂_jqNModC {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Φ : Polynomial (Polynomial ℤ)) (d e : ℕ) [NeZero d] [NeZero e] :
    coeffMap f (Φ.eval₂ (aeval (R := ℤ) (jqNModC R d)).toRingHom (jqNModC R e))
      = Φ.eval₂ (aeval (R := ℤ) (jqNModC S d)).toRingHom (jqNModC S e) := by
  rw [Polynomial.hom_eval₂, coeffMap_jqNModC]
  congr 1
  refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
  simp [coeffMap_jqNModC]

private theorem eval₂_rat_of_data {ℓ : ℕ} [NeZero ℓ] (data : ModularPolynomialData ℓ) (d : ℕ) [NeZero d] :
    data.Φ.eval₂ (aeval (R := ℤ) (jqNModC ℚ d)).toRingHom (jqNModC ℚ (d * ℓ)) = 0 := by
  have hcomp : (qExpand ℚ d).comp evalAtJ = (aeval (R := ℤ) (jqNModC ℚ d)).toRingHom := by
    refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
    simp [evalAtJ]
    rfl
  have := congrArg (qExpand ℚ d) data.eval_eq_zero
  rw [map_zero, Polynomial.hom_eval₂, hcomp, jqN, qExpand_qExpand] at this
  exact this

theorem solution {ℓ : ℕ} [NeZero ℓ] (data : ModularCurve.ModularPolynomialData ℓ) (hsymm : ModularCurve.EvalSymm data.Φ) (K : Type*) [CommRing K] (d : ℕ) [NeZero d] : data.Φ.eval₂ (Polynomial.aeval (R := ℤ) (ModularCurve.jqNModC K (d * ℓ))).toRingHom (ModularCurve.jqNModC K d) = 0 := by

  have hQ : data.Φ.eval₂ (aeval (R := ℤ) (jqNModC ℚ (d * ℓ))).toRingHom (jqNModC ℚ d) = 0 := by
    rw [hsymm]
    exact eval₂_rat_of_data data d
  have hZ : data.Φ.eval₂ (aeval (R := ℤ) (jqNModC ℤ (d * ℓ))).toRingHom (jqNModC ℤ d) = 0 := by
    apply coeffMap_injective (f := Int.castRingHom ℚ) Int.cast_injective
    rw [coeffMap_eval₂_jqNModC, map_zero]
    exact hQ
  have := congrArg (coeffMap (Int.castRingHom K)) hZ
  rwa [coeffMap_eval₂_jqNModC, map_zero] at this

end P2MW.S_ModularCurve_ModularPolynomialData_eval_jqNModC_of_mul_eq_zero

theorem ModularCurve.ModularPolynomialData.eval_jqNModC_of_mul_eq_zero {ℓ : ℕ} [NeZero ℓ] (data : ModularCurve.ModularPolynomialData ℓ) (hsymm : ModularCurve.EvalSymm data.Φ) (K : Type*) [CommRing K] (d : ℕ) [NeZero d] : data.Φ.eval₂ (Polynomial.aeval (R := ℤ) (ModularCurve.jqNModC K (d * ℓ))).toRingHom (ModularCurve.jqNModC K d) = 0 := by level50_revert_exact @_root_.P2MW.S_ModularCurve_ModularPolynomialData_eval_jqNModC_of_mul_eq_zero.solution
