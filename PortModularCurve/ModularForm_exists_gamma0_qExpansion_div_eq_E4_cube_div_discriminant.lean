/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.RingTheory.LaurentSeries
import PortModularCurve.ModularForm_exists_degeneracy_Gamma0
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

namespace P2MW.S_ModularForm_exists_gamma0_qExpansion_div_eq_E4_cube_div_discriminant

open UpperHalfPlane
open scoped MatrixGroups

namespace SolJJ0Aux

private theorem gamma0_one_eq_top : CongruenceSubgroup.Gamma0 1 = ⊤ := by
  ext A
  simp [CongruenceSubgroup.Gamma0_mem, eq_iff_true_of_subsingleton]

private theorem gamma0_one_coe :
    ((CongruenceSubgroup.Gamma0 1 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
  simp [gamma0_one_eq_top, MonoidHom.range_eq_map]

private theorem heckeDiagMatrix_one : ModularForm.heckeDiagMatrix 1 = 1 := by
  apply Units.ext
  simp [Matrix.one_fin_two]

private noncomputable def e4cube : ModularForm (CongruenceSubgroup.Gamma0 1) 12 :=
  ModularForm.mcast (by norm_num) (ModularForm.E₄.pow 3) gamma0_one_coe

private noncomputable def delta1 : ModularForm (CongruenceSubgroup.Gamma0 1) 12 :=
  ModularForm.mcast rfl (CuspForm.toModularFormₗ CuspForm.discriminant) gamma0_one_coe

private theorem coe_e4cube : ⇑e4cube = ⇑(ModularForm.E₄.pow 3) := rfl

private theorem coe_delta1 : ⇑delta1 = ModularForm.discriminant := rfl

end SolJJ0Aux

theorem solution (ℓ : ℕ) [NeZero ℓ] : ∃ G H : ModularForm (CongruenceSubgroup.Gamma0 ℓ) 12,
    H ≠ 0 ∧ ((qExpansion 1 (G : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) /
      ((qExpansion 1 (H : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
    (((qExpansion 1 (ModularForm.E₄ : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) ^ 3 /
      ((qExpansion 1 (ModularForm.discriminant : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)) := by
  obtain ⟨G, hG⟩ := ModularForm.exists_degeneracy_Gamma0
    (show 1 * 1 ∣ ℓ by simp) SolJJ0Aux.e4cube
  obtain ⟨H, hH⟩ := ModularForm.exists_degeneracy_Gamma0
    (show 1 * 1 ∣ ℓ by simp) SolJJ0Aux.delta1
  have hGfun : ⇑G = ⇑(ModularForm.E₄.pow 3) := by
    rw [hG, SolJJ0Aux.heckeDiagMatrix_one]
    funext τ
    rw [one_smul]
    rfl
  have hHfun : ⇑H = ModularForm.discriminant := by
    rw [hH, SolJJ0Aux.heckeDiagMatrix_one]
    funext τ
    rw [one_smul]
    rfl
  refine ⟨G, H, ?_, ?_⟩
  · intro h0
    refine ModularForm.discriminant_ne_zero UpperHalfPlane.I ?_
    rw [← hHfun, h0]
    simp
  · have hqG : qExpansion 1 (G : ℍ → ℂ) = (qExpansion 1 (ModularForm.E₄ : ℍ → ℂ)) ^ 3 := by
      rw [hGfun]
      exact ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL ModularForm.E₄ 3
    have hqH : qExpansion 1 (H : ℍ → ℂ) = qExpansion 1 (ModularForm.discriminant : ℍ → ℂ) := by
      rw [hHfun]
    rw [hqG, hqH, PowerSeries.coe_pow]

end P2MW.S_ModularForm_exists_gamma0_qExpansion_div_eq_E4_cube_div_discriminant

attribute [-simp] ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL

open UpperHalfPlane
theorem ModularForm.exists_gamma0_qExpansion_div_eq_E4_cube_div_discriminant (ℓ : ℕ) [NeZero ℓ] : ∃ G H : ModularForm (CongruenceSubgroup.Gamma0 ℓ) 12, H ≠ 0 ∧ ((qExpansion 1 (G : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) / ((qExpansion 1 (H : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) = (((qExpansion 1 (ModularForm.E₄ : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) ^ 3 / ((qExpansion 1 (ModularForm.discriminant : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)) := by level50_revert_exact @_root_.P2MW.S_ModularForm_exists_gamma0_qExpansion_div_eq_E4_cube_div_discriminant.solution
