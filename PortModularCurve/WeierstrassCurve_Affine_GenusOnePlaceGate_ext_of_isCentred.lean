/- Adapted from Anthropic FLT 6e837e75 (Apache-2.0). -/
import Mathlib
import Definitions.Def_WeierstrassCurve_GenusOnePic0
import Definitions.Def_WeierstrassCurve_GenusOnePlaceGateCentred
import PortModularCurve.WeierstrassCurve_Affine_placeOfPoint_some_eq_ofHeightOneSpectrum
import PortModularCurve.WeierstrassCurve_Affine_CoordinateRing_XYIdeal_isMaximal
import PortModularCurve.WeierstrassCurve_Affine_CoordinateRing_XYIdeal_ne_bot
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

namespace P2MW.S_WeierstrassCurve_Affine_GenusOnePlaceGate_ext_of_isCentred
attribute [-instance] WeierstrassCurve.Affine.CoordinateRing.moduleFinite WeierstrassCurve.Affine.instDecidableEqFunctionField WeierstrassCurve.Affine.CoordinateRing.isIntegral
attribute [-simp] WeierstrassCurve.Affine.pointHom_mk_C_C WeierstrassCurve.Affine.Point.yc_some WeierstrassCurve.Affine.Point.xc_some WeierstrassCurve.Affine.pointPull_algebraMap WeierstrassCurve.Affine.pointHom_mk_C_X WeierstrassCurve.Affine.pointHom_mk_Y WeierstrassCurve.Affine.placeOf_asIdeal

set_option autoImplicit false

open AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine

universe u

theorem solution
    {F : Type u} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F}
    [IsDedekindDomain W.CoordinateRing]
    (g₁ g₂ : WeierstrassCurve.Affine.GenusOnePlaceGate W)
    (h₁ : @WeierstrassCurve.Affine.GenusOnePlaceGate.IsCentred F _ W g₁)
    (h₂ : @WeierstrassCurve.Affine.GenusOnePlaceGate.IsCentred F _ W g₂) :
    g₁ = g₂ := by

  have hw : ∀ {x y : F} (h : W.Nonsingular x y),
      ∃ w : IsDedekindDomain.HeightOneSpectrum W.CoordinateRing,
        w.asIdeal = CoordinateRing.XYIdeal W x (Polynomial.C y) := fun {x y} h =>
    ⟨⟨CoordinateRing.XYIdeal W x (Polynomial.C y),
        (CoordinateRing.XYIdeal_isMaximal h.left).isPrime,
        CoordinateRing.XYIdeal_ne_bot x (Polynomial.C y)⟩, rfl⟩

  have hsome : ∀ {x y : F} (h : W.Nonsingular x y),
      g₁.pointEquivPlace (Point.some x y h) = g₂.pointEquivPlace (Point.some x y h) := by
    intro x y h
    obtain ⟨w, hw⟩ := hw h
    have e1 := @placeOfPoint_some_eq_ofHeightOneSpectrum F _ _ W g₁ h₁ _ x y h w hw
    have e2 := @placeOfPoint_some_eq_ofHeightOneSpectrum F _ _ W g₂ h₂ _ x y h w hw
    exact e1.trans e2.symm

  have hall : ∀ P : W.Point, g₁.pointEquivPlace P = g₂.pointEquivPlace P := by
    intro P
    cases P with
    | some x y h => exact hsome h
    | zero =>
      have key : g₁.pointEquivPlace.symm (g₂.pointEquivPlace 0) = 0 := by
        rcases hP : g₁.pointEquivPlace.symm (g₂.pointEquivPlace 0) with _ | ⟨x, y, h⟩
        · rfl
        · exfalso
          have h3 : g₂.pointEquivPlace 0 = g₁.pointEquivPlace (Point.some x y h) := by
            rw [← hP, Equiv.apply_symm_apply]
          have h5 : (Point.some x y h : W.Point) = 0 :=
            g₂.pointEquivPlace.injective ((h3.trans (hsome h)).symm)
          exact Point.some_ne_zero h h5
      have := congrArg g₁.pointEquivPlace key
      rw [Equiv.apply_symm_apply] at this
      first
        | exact this.symm
        | (rw [← Point.zero_def]; exact this.symm)
        | (rw [← Point.zero_def] at this; exact this.symm)

  cases g₁ with
  | mk e₁ d₁ =>
    cases g₂ with
    | mk e₂ d₂ =>
      congr
      exact Equiv.ext hall

end P2MW.S_WeierstrassCurve_Affine_GenusOnePlaceGate_ext_of_isCentred

attribute [-instance] WeierstrassCurve.Affine.CoordinateRing.moduleFinite WeierstrassCurve.Affine.instDecidableEqFunctionField WeierstrassCurve.Affine.CoordinateRing.isIntegral
attribute [-simp] WeierstrassCurve.Affine.pointHom_mk_C_C WeierstrassCurve.Affine.Point.yc_some WeierstrassCurve.Affine.Point.xc_some WeierstrassCurve.Affine.pointPull_algebraMap WeierstrassCurve.Affine.pointHom_mk_C_X WeierstrassCurve.Affine.pointHom_mk_Y WeierstrassCurve.Affine.placeOf_asIdeal

open AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine

theorem WeierstrassCurve.Affine.GenusOnePlaceGate.ext_of_isCentred
    {F : Type u} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F}
    [IsDedekindDomain W.CoordinateRing]
    (g₁ g₂ : WeierstrassCurve.Affine.GenusOnePlaceGate W)
    (h₁ : @WeierstrassCurve.Affine.GenusOnePlaceGate.IsCentred F _ W g₁)
    (h₂ : @WeierstrassCurve.Affine.GenusOnePlaceGate.IsCentred F _ W g₂) :
    g₁ = g₂ := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_Affine_GenusOnePlaceGate_ext_of_isCentred.solution
