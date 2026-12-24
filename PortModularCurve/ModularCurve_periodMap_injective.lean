/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Definitions.Def_ModularCurve_PeriodMapBundled
import Level50Periods
import PortModularCurve.ModularCurve_Period_CuspForm_periodHom_ne_zero_of_ne_zero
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

namespace P2MW.S_ModularCurve_periodMap_injective

set_option autoImplicit false

open scoped MatrixGroups

open ModularCurve ModularCurve.Period CongruenceSubgroup in

theorem solution {N : ℕ} [NeZero N] :
    Function.Injective (ModularCurve.periodMap N) := by
  intro f g hfg
  by_contra hne
  have hsub : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hzero : periodMap N (f - g) = 0 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ g, periodMap_add, periodMap_smul, hfg, neg_one_smul, add_neg_cancel]
  obtain ⟨F, hFf, -, hFe, -⟩ := Period.CuspForm.exists_equivariantPrimitive_gamma0 (f - g)
  exact Period.CuspForm.periodHom_ne_zero_of_ne_zero hsub hFe hFf ((periodMap_eq_periodHom hFe hFf).symm.trans hzero)

#print axioms solution

end P2MW.S_ModularCurve_periodMap_injective

open scoped MatrixGroups
theorem ModularCurve.periodMap_injective {N : ℕ} [NeZero N] :
    Function.Injective (ModularCurve.periodMap N) := by level50_revert_exact @_root_.P2MW.S_ModularCurve_periodMap_injective.solution
