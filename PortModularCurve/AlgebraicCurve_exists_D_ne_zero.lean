/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Definitions.Def_AlgebraicCurve_IsCurveOver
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

namespace P2MW.S_AlgebraicCurve_exists_D_ne_zero

theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F]
    [AlgebraicCurve.IsCurveOver K F] : ∃ t : F, KaehlerDifferential.D K F t ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[F⁄K])
  have hmem : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D K F)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  have hbot : Submodule.span F (Set.range (KaehlerDifferential.D K F)) = ⊥ :=
    Submodule.span_eq_bot.2 (by rintro _ ⟨t, rfl⟩; exact h t)
  rw [hbot, Submodule.mem_bot] at hmem
  exact hω hmem

end P2MW.S_AlgebraicCurve_exists_D_ne_zero

theorem AlgebraicCurve.exists_D_ne_zero {K F : Type*} [Field K] [Field F] [Algebra K F]
    [AlgebraicCurve.IsCurveOver K F] : ∃ t : F, KaehlerDifferential.D K F t ≠ 0 := by level50_revert_exact @_root_.P2MW.S_AlgebraicCurve_exists_D_ne_zero.solution
