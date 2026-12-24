/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Definitions.Def_ModularCurve_CycSubRootBridgeN
import Definitions.Def_Isogeny_ConditionalCurrency
import Definitions.Def_WeierstrassCurve_GenusOnePlaceGateCentred
import Definitions.Def_WeierstrassCurve_FullKernelQuotient
import Level50IndexDefs
import PortModularCurve.WeierstrassCurve_Affine_eval_modularPolynomial_map_j_eq_zero_of_isAddCyclic_ker_pointMapOfPushforward
import PortModularCurve.WeierstrassCurve_Affine_exists_genusOnePlaceGate_isCentred_abelTheorem
import PortModularCurve.WeierstrassCurve_exists_functionFieldHom_fullKernelQuotient_pointMapOfPushforward_ker_eq_zmultiples
import PortModularCurve.WeierstrassCurve_Affine_hasPrincipalDivisors_of_isAlgClosed
import PortModularCurve.AlgebraicCurve_normFormulaAlong
import PortModularCurve.AlgebraicCurve_separableAlong_of_charZero
import PortModularCurve.ModularCurve_TatePoint_fullKernelIsRootAt_of_odd
import PortModularCurve.ModularCurve_TatePoint_fullKernelDiscAt_of_odd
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

namespace P2MW.S_ModularCurve_TatePoint_fullKernelIsRootAt
attribute [-simp] WeierstrassCurve.veluPointMap2_zero

open WeierstrassCurve WeierstrassCurve.Affine AlgebraicCurve

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TatePoint.FullKernelIsRootAt"
namespace TatePoint
p2m_export "ModularCurve.TatePoint" "FullKernelIsRootAt FullKernelDiscAt isAlgClosed_H charZero_H H fullKernelIsRootAt_of_odd fullKernelDiscAt_of_odd"
p2m_open "ModularCurve.TatePoint ModularCurve"

attribute [local instance] isAlgClosed_H charZero_H

local notation "H" => HahnSeries ℚ (AlgebraicClosure ℚ)

theorem fullKernelIsRootAt_of_tower
    (N : ℕ) [NeZero N] : FullKernelIsRootAt N := by
  rcases Nat.even_or_odd N with hE | hO
  · intro _ W _ Q hQ hΔ data
    letI : (W.fullKernelQuotient Q N).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
    obtain ⟨gW, hgWc, hgWa⟩ :=
      WeierstrassCurve.Affine.exists_genusOnePlaceGate_isCentred_abelTheorem W.toAffine
    letI := gW
    haveI : GenusOnePlaceGate.IsCentred W.toAffine := hgWc
    haveI : AbelTheorem W.toAffine := hgWa
    obtain ⟨gV, hgVc, hgVa⟩ :=
      WeierstrassCurve.Affine.exists_genusOnePlaceGate_isCentred_abelTheorem
        (W.fullKernelQuotient Q N).toAffine
    letI := gV
    haveI : GenusOnePlaceGate.IsCentred (W.fullKernelQuotient Q N).toAffine := hgVc
    haveI : AbelTheorem (W.fullKernelQuotient Q N).toAffine := hgVa
    obtain ⟨ι, hι, hfin, hker⟩ :=
      WeierstrassCurve.exists_functionFieldHom_fullKernelQuotient_pointMapOfPushforward_ker_eq_zmultiples
        hQ hΔ
    haveI : HasPrincipalDivisors H W.toAffine.FunctionField :=
      WeierstrassCurve.Affine.hasPrincipalDivisors_of_isAlgClosed W.toAffine
    haveI : CharZero ((W.fullKernelQuotient Q N).toAffine.FunctionField) :=
      charZero_of_injective_algebraMap (algebraMap H _).injective
    have hsep : SeparableAlong H ι := AlgebraicCurve.separableAlong_of_charZero ι hι
    have hN : NormFormulaAlong H ι hfin := AlgebraicCurve.normFormulaAlong ι hfin hsep
    have hkerQ := hker hN
    have hcyc : IsAddCyclic (pointMapOfPushforward ι hι hfin hN).ker := by
      rw [hkerQ]; infer_instance
    have hcard : Nat.card (pointMapOfPushforward ι hι hfin hN).ker = N := by
      rw [hkerQ, Nat.card_zmultiples]; exact hQ
    exact WeierstrassCurve.Affine.eval_modularPolynomial_map_j_eq_zero_of_isAddCyclic_ker_pointMapOfPushforward
      H W.toAffine (W.fullKernelQuotient Q N).toAffine ι hι hfin hN N hcyc hcard data
  · exact fullKernelIsRootAt_of_odd N hO

theorem fullKernelDiscAt_of_tower
    (hevD : ∀ (N : ℕ) [NeZero N], Even N → FullKernelDiscAt N) (N : ℕ) [NeZero N] :
    FullKernelDiscAt N := by
  rcases Nat.even_or_odd N with hE | hO
  · exact hevD N hE
  · exact fullKernelDiscAt_of_odd N hO

end ModularCurve.TatePoint

end

namespace ModularCurve p2m_export "ModularCurve" "TatePoint.FullKernelIsRootAt" namespace TatePoint p2m_export "ModularCurve.TatePoint" "FullKernelIsRootAt FullKernelDiscAt isAlgClosed_H charZero_H H fullKernelIsRootAt_of_odd fullKernelDiscAt_of_odd" end ModularCurve.TatePoint
p2m_open_scoped "ModularCurve ModularCurve.TatePoint" in

private theorem ModularCurve.TatePoint.fullKernelIsRootAt_aux
    (N : ℕ) [NeZero N] : ModularCurve.TatePoint.FullKernelIsRootAt N :=
  ModularCurve.TatePoint.fullKernelIsRootAt_of_tower N

#check @ModularCurve.TatePoint.fullKernelIsRootAt_of_tower
#check @ModularCurve.TatePoint.fullKernelDiscAt_of_tower
#check @ModularCurve.TatePoint.fullKernelIsRootAt_aux

open scoped Classical
open _root_.ModularCurve _root_.P2MW.S_ModularCurve_TatePoint_fullKernelIsRootAt.ModularCurve _root_.ModularCurve.TatePoint _root_.P2MW.S_ModularCurve_TatePoint_fullKernelIsRootAt.ModularCurve.TatePoint in

theorem solution (N : ℕ) [NeZero N] : FullKernelIsRootAt N :=
  ModularCurve.TatePoint.fullKernelIsRootAt_aux N

#print axioms solution

end P2MW.S_ModularCurve_TatePoint_fullKernelIsRootAt

attribute [-simp] WeierstrassCurve.veluPointMap2_zero

open scoped Classical
theorem ModularCurve.TatePoint.fullKernelIsRootAt (N : ℕ) [NeZero N] : FullKernelIsRootAt N := by level50_revert_exact @_root_.P2MW.S_ModularCurve_TatePoint_fullKernelIsRootAt.solution
