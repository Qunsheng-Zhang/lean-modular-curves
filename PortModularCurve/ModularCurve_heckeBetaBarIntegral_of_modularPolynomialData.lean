/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Definitions.Def_ModularCurve_HeckeOperator
import Level50IndexDefs
import PortModularCurve.ModularCurve_finiteAlong_heckeBetaBar_of_modularPolynomialData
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

namespace P2MW.S_ModularCurve_heckeBetaBarIntegral_of_modularPolynomialData
attribute [-simp] ModularCurve.jqNModC_one

open ModularCurve AlgebraicCurve IntermediateField Polynomial

theorem solution (L : Type*) [Field L] [Algebra ℚ L] {ℓ : ℕ} [NeZero ℓ] (data : ModularCurve.ModularPolynomialData ℓ) (hsymm : ModularCurve.EvalSymm data.Φ) (hℓ : ℓ.Prime) (N : ℕ) [NeZero N] : ModularCurve.HeckeBetaBarIntegral L N ℓ := by
  letI : Algebra (laurentBaseChange L (modularFunctionFieldFull N))
      (laurentBaseChange L (modularFunctionFieldFull (N * ℓ))) := (heckeBetaBar L N ℓ).toRingHom.toAlgebra
  letI : Module (laurentBaseChange L (modularFunctionFieldFull N))
      (laurentBaseChange L (modularFunctionFieldFull (N * ℓ))) := Algebra.toModule
  haveI : Module.Finite (laurentBaseChange L (modularFunctionFieldFull N))
      (laurentBaseChange L (modularFunctionFieldFull (N * ℓ))) :=
    finiteAlong_heckeBetaBar_of_modularPolynomialData L data hsymm hℓ N
  haveI : Algebra.IsIntegral (laurentBaseChange L (modularFunctionFieldFull N))
      (laurentBaseChange L (modularFunctionFieldFull (N * ℓ))) := Algebra.IsIntegral.of_finite _ _
  exact fun x => Algebra.IsIntegral.isIntegral (R := laurentBaseChange L (modularFunctionFieldFull N)) x

end P2MW.S_ModularCurve_heckeBetaBarIntegral_of_modularPolynomialData

attribute [-simp] ModularCurve.jqNModC_one

theorem ModularCurve.heckeBetaBarIntegral_of_modularPolynomialData (L : Type*) [Field L] [Algebra ℚ L] {ℓ : ℕ} [NeZero ℓ] (data : ModularCurve.ModularPolynomialData ℓ) (hsymm : ModularCurve.EvalSymm data.Φ) (hℓ : ℓ.Prime) (N : ℕ) [NeZero N] : ModularCurve.HeckeBetaBarIntegral L N ℓ := by level50_revert_exact @_root_.P2MW.S_ModularCurve_heckeBetaBarIntegral_of_modularPolynomialData.solution
