/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Mathlib
import Definitions.Def_ModularCurve_EMD
import PortModularCurve.WeierstrassCurve_variableChange_smul_eq_self_iff_of_c4_ne_zero_of_c6_ne_zero
import PortModularCurve.WeierstrassCurve_Affine_Point_vcInvFun_neg_heq_neg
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

namespace P2MW.S_ModularCurve_sameOrbit_iff_eq_of_c4_ne_zero_of_c6_ne_zero

p2m_open "WeierstrassCurve P2MW.S_ModularCurve_sameOrbit_iff_eq_of_c4_ne_zero_of_c6_ne_zero.WeierstrassCurve WeierstrassCurve.Affine P2MW.S_ModularCurve_sameOrbit_iff_eq_of_c4_ne_zero_of_c6_ne_zero.WeierstrassCurve.Affine"
open scoped Classical

namespace WeierstrassCurve
p2m_export "WeierstrassCurve" "Affine VariableChange.one_def a₃ a₁ c₆ toAffine Affine.Point c₄ VariableChange variableChange_smul_eq_self_iff_of_c4_ne_zero_of_c6_ne_zero"
namespace Affine
p2m_export "WeierstrassCurve.Affine" "Point vcXInv vcYInv"
namespace Point
p2m_export "WeierstrassCurve.Affine.Point" "some zero vcInvFun vcInvFun_neg_heq_neg"
p2m_open "WeierstrassCurve.Affine.Point WeierstrassCurve.Affine WeierstrassCurve"

variable {F : Type*} [Field F] [DecidableEq F]

theorem vcInvFun_one_heq' (W : WeierstrassCurve F) (P : W.toAffine.Point) :
    HEq (vcInvFun (1 : VariableChange F) W.toAffine P) P := by
  have hW : ((1 : VariableChange F) • W).toAffine = W.toAffine := one_smul _ _
  cases P with
  | zero => exact ModularCurve.Point.heq_zero hW
  | some x y h =>
    simp only [vcInvFun]
    refine ModularCurve.Point.heq_some hW ?_ ?_
    · simp [vcXInv, VariableChange.one_def]
    · simp [vcYInv, VariableChange.one_def]

theorem zmultiples_eq_of_heq_vcInvFun_neg' (W : WeierstrassCurve F) (g g' : W.toAffine.Point)
    (hg : HEq g' (vcInvFun (⟨-1, 0, -W.a₁, -W.a₃⟩ : VariableChange F) W.toAffine g)) :
    AddSubgroup.zmultiples g' = AddSubgroup.zmultiples g := by
  have : g' = -g := eq_of_heq (hg.trans (vcInvFun_neg_heq_neg W g))
  rw [this, AddSubgroup.zmultiples_neg]

end WeierstrassCurve.Affine.Point

p2m_open "WeierstrassCurve.Affine.Point P2MW.S_ModularCurve_sameOrbit_iff_eq_of_c4_ne_zero_of_c6_ne_zero.WeierstrassCurve.Affine.Point"

open ModularCurve

theorem solution (E₀ : WeierstrassCurve (AlgebraicClosure ℚ))
    (hc₄ : E₀.c₄ ≠ 0) (hc₆ : E₀.c₆ ≠ 0) (H H' : AddSubgroup E₀.toAffine.Point) :
    SameOrbit E₀ H H' ↔ H' = H ∧ ∃ g : E₀.toAffine.Point, H = AddSubgroup.zmultiples g := by
  constructor
  · rintro ⟨γ, hγ, g, g', rfl, rfl, hheq⟩
    refine ⟨?_, g, rfl⟩
    have h2 : (2 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
    have h3 : (3 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
    rcases (WeierstrassCurve.variableChange_smul_eq_self_iff_of_c4_ne_zero_of_c6_ne_zero h2 h3 E₀ hc₄ hc₆ γ).mp hγ
      with rfl | rfl
    · rw [eq_of_heq (hheq.trans (vcInvFun_one_heq' E₀ g))]
    · exact zmultiples_eq_of_heq_vcInvFun_neg' E₀ g g' hheq
  · rintro ⟨rfl, g, rfl⟩
    exact ⟨1, one_smul _ _, g, g, rfl, rfl, (vcInvFun_one_heq' E₀ g).symm⟩

end P2MW.S_ModularCurve_sameOrbit_iff_eq_of_c4_ne_zero_of_c6_ne_zero

open ModularCurve WeierstrassCurve
theorem ModularCurve.sameOrbit_iff_eq_of_c4_ne_zero_of_c6_ne_zero (E₀ : WeierstrassCurve (AlgebraicClosure ℚ))
    (hc₄ : E₀.c₄ ≠ 0) (hc₆ : E₀.c₆ ≠ 0) (H H' : AddSubgroup E₀.toAffine.Point) :
    SameOrbit E₀ H H' ↔ H' = H ∧ ∃ g : E₀.toAffine.Point, H = AddSubgroup.zmultiples g := by level50_revert_exact @_root_.P2MW.S_ModularCurve_sameOrbit_iff_eq_of_c4_ne_zero_of_c6_ne_zero.solution
