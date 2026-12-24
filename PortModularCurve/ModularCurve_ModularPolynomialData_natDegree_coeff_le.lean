/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Mathlib
import Level50IndexDefs
import PortModularCurve.ModularCurve_ModularPolynomialData_evalSymm_of_prime
import PortModularCurve.ModularCurve_swapBivar_eq_of_evalSymm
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

namespace P2MW.S_ModularCurve_ModularPolynomialData_natDegree_coeff_le
attribute [-simp] ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL

set_option autoImplicit false

p2m_open "Polynomial ModularCurve P2MW.S_ModularCurve_ModularPolynomialData_natDegree_coeff_le.ModularCurve"

namespace ModularCurve
p2m_export "ModularCurve" "dedekindPsi ModularPolynomialData swapInner swapBivar swapBivar_X ModularPolynomialData.evalSymm_of_prime swapBivar_eq_of_evalSymm"
p2m_open "ModularCurve"

theorem swapInner_eq_map (c : Polynomial ℤ) : swapInner c = c.map (C : ℤ →+* Polynomial ℤ) := by
  show Polynomial.aeval (R := ℤ) (X : Polynomial (Polynomial ℤ)) c = _
  rw [Polynomial.aeval_def, Polynomial.map]
  congr 1

theorem swapBivar_C_mul_X_pow (c : Polynomial ℤ) (b : ℕ) :
    swapBivar (C c * X ^ b) = c.map (C : ℤ →+* Polynomial ℤ) * C (X ^ b) := by
  rw [map_mul, map_pow, swapBivar_X, ← map_pow]
  congr 1
  show Polynomial.eval₂ swapInner (C X) (C c) = _
  rw [Polynomial.eval₂_C, swapInner_eq_map]

theorem coeff_coeff_swapBivar (Φ : Polynomial (Polynomial ℤ)) (k a : ℕ) :
    ((swapBivar Φ).coeff k).coeff a = (Φ.coeff a).coeff k := by
  induction Φ using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial b c =>
    rw [← C_mul_X_pow_eq_monomial, swapBivar_C_mul_X_pow, coeff_mul_C, coeff_map, coeff_C_mul,
      coeff_X_pow, coeff_C_mul, coeff_X_pow]
    by_cases h : a = b
    · subst h; simp
    · simp [h]

namespace ModularPolynomialData p2m_export "ModularCurve.ModularPolynomialData" "natDegree_eq Φ evalSymm_of_prime" end ModularPolynomialData
p2m_open_scoped "ModularCurve.ModularPolynomialData" in
theorem ModularPolynomialData.natDegree_coeff_le' (p : ℕ) [Fact p.Prime]
    (data : ModularPolynomialData p) (k : ℕ) : (data.Φ.coeff k).natDegree ≤ p + 1 := by
  have hsymm := swapBivar_eq_of_evalSymm (ModularPolynomialData.evalSymm_of_prime p data)
  have hdeg : data.Φ.natDegree = p + 1 := by
    rw [data.natDegree_eq, dedekindPsi, Nat.Prime.divisors (Fact.out)]
    have hp := (Fact.out : p.Prime)
    rw [Finset.filter_insert, if_pos squarefree_one, Finset.filter_singleton,
      if_pos hp.squarefree, Finset.sum_insert (by simp [hp.one_lt.ne]), Finset.sum_singleton,
      Nat.div_one, Nat.div_self hp.pos, add_comm]
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro a ha
  rw [← hsymm, coeff_coeff_swapBivar]
  have : data.Φ.coeff a = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact_mod_cast ha)
  rw [this, Polynomial.coeff_zero]

end ModularCurve

theorem solution (p : ℕ) [Fact p.Prime]
    (data : ModularPolynomialData p) (k : ℕ) : (data.Φ.coeff k).natDegree ≤ p + 1 :=
  ModularCurve.ModularPolynomialData.natDegree_coeff_le' p data k

end P2MW.S_ModularCurve_ModularPolynomialData_natDegree_coeff_le

attribute [-instance] ModularCurve.PhiGen.instNeZeroPhiGenCosetA
attribute [-simp] ModularCurve.evalAtJqN_X ModularCurve.qTwistFun_coeff ModularCurve.swapBivar_C_X ModularCurve.PhiGen.cosetA_succ ModularCurve.qTwist_coeff ModularCurve.PhiGen.cosetB_zero ModularCurve.PhiGen.cosetA_zero ModularCurve.qTwist_single ModularCurve.swapBivar_X ModularCurve.aeval_toRingHom_X ModularCurve.PhiGen.cosetB_succ ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL ModularCurve.jqNModC_one

open ModularCurve Polynomial
theorem ModularCurve.ModularPolynomialData.natDegree_coeff_le (p : ℕ) [Fact p.Prime]
    (data : ModularPolynomialData p) (k : ℕ) : (data.Φ.coeff k).natDegree ≤ p + 1 := by level50_revert_exact @_root_.P2MW.S_ModularCurve_ModularPolynomialData_natDegree_coeff_le.solution
