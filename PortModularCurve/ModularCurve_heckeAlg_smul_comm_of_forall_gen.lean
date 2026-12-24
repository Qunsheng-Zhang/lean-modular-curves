/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Definitions.Def_HeckeGalois_EichlerShimura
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

namespace P2MW.S_ModularCurve_heckeAlg_smul_comm_of_forall_gen

open ModularCurve

theorem solution {J J' : Type*} [AddCommGroup J] [AddCommGroup J']
    [Module ModularCurve.HeckeAlg J] [Module ModularCurve.HeckeAlg J'] (sp : J →+ J')
    (hgen : ∀ (q : Nat.Primes) (x : J), sp (ModularCurve.heckeGen q • x) = ModularCurve.heckeGen q • sp x)
    (T : ModularCurve.HeckeAlg) (x : J) : sp (T • x) = T • sp x := by
  induction T using MvPolynomial.induction_on generalizing x with
  | C z =>
      have hz : (MvPolynomial.C z : HeckeAlg) = (z : HeckeAlg) :=
        eq_intCast (MvPolynomial.C : ℤ →+* HeckeAlg) z
      rw [hz]
      simp only [Int.cast_smul_eq_zsmul]
      exact map_zsmul sp z x
  | add T₁ T₂ ih₁ ih₂ =>
      rw [add_smul, add_smul, map_add, ih₁, ih₂]
  | mul_X T q ih =>
      rw [show (T * MvPolynomial.X q : HeckeAlg) = T * heckeGen q from rfl, mul_smul,
        mul_smul, ih, hgen]

end P2MW.S_ModularCurve_heckeAlg_smul_comm_of_forall_gen

theorem ModularCurve.heckeAlg_smul_comm_of_forall_gen {J J' : Type*} [AddCommGroup J] [AddCommGroup J'] [Module ModularCurve.HeckeAlg J] [Module ModularCurve.HeckeAlg J'] (sp : J →+ J') (hgen : ∀ (q : Nat.Primes) (x : J), sp (ModularCurve.heckeGen q • x) = ModularCurve.heckeGen q • sp x) (T : ModularCurve.HeckeAlg) (x : J) : sp (T • x) = T • sp x := by level50_revert_exact @_root_.P2MW.S_ModularCurve_heckeAlg_smul_comm_of_forall_gen.solution
