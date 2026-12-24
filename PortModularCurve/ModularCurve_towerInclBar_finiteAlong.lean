/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Definitions.Def_ModularCurve_DegeneracyTower
import PortModularCurve.ModularCurve_towerInclBar_surjective_of_dvd_dvd
import PortModularCurve.AlgebraicCurve_finiteAlong_comp
import PortModularCurve.AlgebraicCurve_finiteAlong_of_surjective
import PortModularCurve.ModularCurve_finiteAlong_heckeAlphaBar_of_prime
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

namespace P2MW.S_ModularCurve_towerInclBar_finiteAlong
attribute [-instance] ModularCurve.PhiGen.instNeZeroPhiGenCosetA
attribute [-simp] ModularCurve.jqNModC_one ModularCurve.evalAtJqN_X ModularCurve.qTwistFun_coeff ModularCurve.swapBivar_C_X ModularCurve.PhiGen.cosetA_succ ModularCurve.qTwist_coeff ModularCurve.PhiGen.cosetB_zero ModularCurve.PhiGen.cosetA_zero ModularCurve.qTwist_single ModularCurve.swapBivar_X ModularCurve.aeval_toRingHom_X ModularCurve.PhiGen.cosetB_succ ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL

set_option autoImplicit false

open ModularCurve AlgebraicCurve

theorem solution (L : Type*) [Field L] [Algebra ℚ L] {N M : ℕ} [NeZero N] [NeZero M] (h : N ∣ M) : FiniteAlong L (towerInclBar L h) := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strong_induction_on generalizing M with
  | _ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      exact AlgebraicCurve.finiteAlong_of_surjective _
        (ModularCurve.towerInclBar_surjective_of_dvd_dvd L _ ⟨1, by rw [hk, mul_one, mul_one]⟩)
    · have hM0 : M ≠ 0 := NeZero.ne M
      have hk0 : k ≠ 0 := by rintro rfl; exact hM0 (by rw [hk, mul_zero])
      obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
      obtain ⟨k', rfl⟩ := hpk
      have hk'0 : k' ≠ 0 := by rintro rfl; exact hk0 (mul_zero p)
      haveI : Fact p.Prime := ⟨hp⟩
      haveI : NeZero (N * k') := ⟨mul_ne_zero (NeZero.ne N) hk'0⟩
      have hlt : k' < p * k' := lt_mul_left (Nat.pos_of_ne_zero hk'0) hp.one_lt
      have h₁ : N ∣ N * k' := ⟨k', rfl⟩
      have h₃ : N * k' * p ∣ M := ⟨1, by rw [hk]; ring⟩
      have h₃' : M ∣ N * k' * p := ⟨1, by rw [hk]; ring⟩
      have i₁ : FiniteAlong L (towerInclBar L h₁) := ih k' hlt rfl
      have i₂ : FiniteAlong L (heckeAlphaBar L (N * k') p) :=
        ModularCurve.finiteAlong_heckeAlphaBar_of_prime L (N * k') p
      have i₃ : FiniteAlong L (towerInclBar L h₃) :=
        AlgebraicCurve.finiteAlong_of_surjective _ (ModularCurve.towerInclBar_surjective_of_dvd_dvd L h₃ h₃')
      have e : towerInclBar L (⟨p * k', hk⟩ : N ∣ M)
          = (towerInclBar L h₃).comp ((heckeAlphaBar L (N * k') p).comp (towerInclBar L h₁)) := by
        rw [heckeAlphaBar_eq_towerInclBar, towerInclBar_comp_towerInclBar L h₁ _
          ((dvd_mul_right N (k' * 1)).trans ⟨p, by ring⟩), towerInclBar_comp_towerInclBar]
      rw [e]
      exact AlgebraicCurve.finiteAlong_comp _ _ (AlgebraicCurve.finiteAlong_comp _ _ i₁ i₂) i₃

end P2MW.S_ModularCurve_towerInclBar_finiteAlong

attribute [-instance] ModularCurve.PhiGen.instNeZeroPhiGenCosetA
attribute [-simp] ModularCurve.jqNModC_one ModularCurve.evalAtJqN_X ModularCurve.qTwistFun_coeff ModularCurve.swapBivar_C_X ModularCurve.PhiGen.cosetA_succ ModularCurve.qTwist_coeff ModularCurve.PhiGen.cosetB_zero ModularCurve.PhiGen.cosetA_zero ModularCurve.qTwist_single ModularCurve.swapBivar_X ModularCurve.aeval_toRingHom_X ModularCurve.PhiGen.cosetB_succ ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL

open ModularCurve AlgebraicCurve
theorem ModularCurve.towerInclBar_finiteAlong (L : Type*) [Field L] [Algebra ℚ L] {N M : ℕ} [NeZero N] [NeZero M] (h : N ∣ M) : FiniteAlong L (towerInclBar L h) := by level50_revert_exact @_root_.P2MW.S_ModularCurve_towerInclBar_finiteAlong.solution
