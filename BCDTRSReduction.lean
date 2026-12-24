/- Adapted from Anthropic FLT, 6e837e75355538c7f80bab5b956861e86c4eacc2.
   Apache-2.0, see Definitions/LICENSE and NOTICE. Sources listed inline.
   Each solution and theorem is isolated in its own section. -/
import BCDTWeilDivision
import Level50Port
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

-- Definitions/Def_EllipticCurve_PointReduction.lean
section
set_option autoImplicit false

noncomputable section

namespace WeierstrassCurve

open IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open Classical in

def reduceCoord (x : K) : ResidueField R :=
  if h : ∃ r : R, algebraMap R K r = x then residue R h.choose else 0

open Classical in

def reducePoint_alt (W : WeierstrassCurve K) [W.IsMinimal R] :
    W.toAffine.Point → (W.reduction R).toAffine.Point
  | .zero => .zero
  | .some x y _ =>
    if _ : valuation K (maximalIdeal R) x ≤ 1 ∧ valuation K (maximalIdeal R) y ≤ 1 then
      if h' : (W.reduction R).toAffine.Nonsingular (reduceCoord R x) (reduceCoord R y)
        then .some _ _ h'
      else .zero
    else .zero

end WeierstrassCurve

end
end

-- P2M/Sol/S_WeierstrassCurve_valuation_le_one_of_equation.lean
section
namespace P2MW.S_WeierstrassCurve_valuation_le_one_of_equation

set_option autoImplicit false

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

namespace YIntegral

theorem valuation_y_le_one (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [W.IsIntegral R] {x y : K} (hE : W.toAffine.Equation x y)
    (hx : valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) y ≤ 1 := by
  by_contra hy
  rw [not_le] at hy
  rw [Affine.equation_iff] at hE
  have ha₁ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.a₁ ≤ 1 := by
    rw [← integralModel_a₁_eq R W]; exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) _
  have ha₂ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.a₂ ≤ 1 := by
    rw [← integralModel_a₂_eq R W]; exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) _
  have ha₃ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.a₃ ≤ 1 := by
    rw [← integralModel_a₃_eq R W]; exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) _
  have ha₄ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.a₄ ≤ 1 := by
    rw [← integralModel_a₄_eq R W]; exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) _
  have ha₆ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.a₆ ≤ 1 := by
    rw [← integralModel_a₆_eq R W]; exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) _
  have hy0 : valuation K (IsDiscreteValuationRing.maximalIdeal R) y ≠ 0 := (zero_lt_one.trans hy).ne'
  have h2 : valuation K (IsDiscreteValuationRing.maximalIdeal R) y < valuation K (IsDiscreteValuationRing.maximalIdeal R) (y ^ 2) := by
    rw [map_pow, pow_two]
    calc valuation K (IsDiscreteValuationRing.maximalIdeal R) y
        = valuation K (IsDiscreteValuationRing.maximalIdeal R) y * 1 := (mul_one _).symm
      _ < valuation K (IsDiscreteValuationRing.maximalIdeal R) y * valuation K (IsDiscreteValuationRing.maximalIdeal R) y :=
          mul_lt_mul_of_pos_left hy (zero_lt_iff.2 hy0)
  have hxy : valuation K (IsDiscreteValuationRing.maximalIdeal R) (W.a₁ * x * y) ≤ valuation K (IsDiscreteValuationRing.maximalIdeal R) y := by
    rw [map_mul, map_mul]
    calc valuation K (IsDiscreteValuationRing.maximalIdeal R) W.a₁ * valuation K (IsDiscreteValuationRing.maximalIdeal R) x
          * valuation K (IsDiscreteValuationRing.maximalIdeal R) y
        ≤ 1 * 1 * valuation K (IsDiscreteValuationRing.maximalIdeal R) y :=
          mul_le_mul' (mul_le_mul' ha₁ hx) le_rfl
      _ = valuation K (IsDiscreteValuationRing.maximalIdeal R) y := by rw [one_mul, one_mul]
  have ha₃y : valuation K (IsDiscreteValuationRing.maximalIdeal R) (W.a₃ * y) ≤ valuation K (IsDiscreteValuationRing.maximalIdeal R) y := by
    rw [map_mul]
    calc valuation K (IsDiscreteValuationRing.maximalIdeal R) W.a₃ * valuation K (IsDiscreteValuationRing.maximalIdeal R) y
        ≤ 1 * valuation K (IsDiscreteValuationRing.maximalIdeal R) y := mul_le_mul' ha₃ le_rfl
      _ = valuation K (IsDiscreteValuationRing.maximalIdeal R) y := one_mul _
  have e1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (y ^ 2 + W.a₁ * x * y)
      = valuation K (IsDiscreteValuationRing.maximalIdeal R) (y ^ 2) :=
    Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt hxy h2)
  have e2 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (y ^ 2 + W.a₁ * x * y + W.a₃ * y)
      = valuation K (IsDiscreteValuationRing.maximalIdeal R) (y ^ 2) := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [e1]; exact lt_of_le_of_lt ha₃y h2), e1]
  have hR : valuation K (IsDiscreteValuationRing.maximalIdeal R) (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) ≤ 1 := by
    have hx3 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (x ^ 3) ≤ 1 := by
      rw [map_pow]; exact pow_le_one' hx 3
    have hax2 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (W.a₂ * x ^ 2) ≤ 1 := by
      rw [map_mul, map_pow]; exact mul_le_one' ha₂ (pow_le_one' hx 2)
    have hax : valuation K (IsDiscreteValuationRing.maximalIdeal R) (W.a₄ * x) ≤ 1 := by
      rw [map_mul]; exact mul_le_one' ha₄ hx
    exact Valuation.map_add_le _
      (Valuation.map_add_le _ (Valuation.map_add_le _ hx3 hax2) hax) ha₆
  rw [hE] at e2
  exact absurd (hy.trans (h2.trans_le (e2 ▸ hR))) (lt_irrefl 1)

end YIntegral

theorem solution
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsIntegral R] {x y : K} (h : W.toAffine.Equation x y)
    (hx : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1) :
    IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) y ≤ 1 :=
  YIntegral.valuation_y_le_one R W h hx
end P2MW.S_WeierstrassCurve_valuation_le_one_of_equation
end

-- Theorems/Thm_WeierstrassCurve_valuation_le_one_of_equation.lean
section
theorem WeierstrassCurve.valuation_le_one_of_equation
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsIntegral R] {x y : K} (h : W.toAffine.Equation x y)
    (hx : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1) :
    IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) y ≤ 1 := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_valuation_le_one_of_equation.solution
end

#print axioms WeierstrassCurve.valuation_le_one_of_equation

-- P2M/Sol/S_WeierstrassCurve_reducePoint_some.lean
section
namespace P2MW.S_WeierstrassCurve_reducePoint_some

set_option autoImplicit false

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

namespace ReduceSome

theorem reducePoint_some' (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [W.HasGoodReduction R] {x y : K} (h : W.toAffine.Nonsingular x y)
    (hx : valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1) (hy : valuation K (IsDiscreteValuationRing.maximalIdeal R) y ≤ 1) :
    ∃ h', reducePoint_alt R W (.some x y h) = .some (reduceCoord R x) (reduceCoord R y) h' := by
  obtain ⟨rx, hrx⟩ := exists_lift_of_le_one hx
  obtain ⟨ry, hry⟩ := exists_lift_of_le_one hy
  have hex : ∃ r : R, algebraMap R K r = x := ⟨rx, hrx⟩
  have hey : ∃ r : R, algebraMap R K r = y := ⟨ry, hry⟩

  have hcx : reduceCoord R x = residue R rx := by
    rw [reduceCoord, dif_pos hex]
    exact congrArg _ (IsFractionRing.injective R K (hex.choose_spec.trans hrx.symm))
  have hcy : reduceCoord R y = residue R ry := by
    rw [reduceCoord, dif_pos hey]
    exact congrArg _ (IsFractionRing.injective R K (hey.choose_spec.trans hry.symm))

  have heqK : ((integralModel R W).map (algebraMap R K)).toAffine.Equation
      (algebraMap R K rx) (algebraMap R K ry) := by
    have hbc : (integralModel R W).map (algebraMap R K) = W := baseChange_integralModel_eq R W
    rw [hbc, hrx, hry]
    exact h.1
  have heqR : (integralModel R W).toAffine.Equation rx ry :=
    (Affine.map_equation _ (IsFractionRing.injective R K) _ _).mp heqK

  have heqk : (reduction R W).toAffine.Equation (residue R rx) (residue R ry) :=
    heqR.map (residue R)

  haveI hell : (reduction R W).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).mp ‹W.HasGoodReduction R›
  have hns : (reduction R W).toAffine.Nonsingular (reduceCoord R x) (reduceCoord R y) := by
    rw [hcx, hcy]
    exact Affine.equation_iff_nonsingular.mp heqk
  have hxy : valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 ∧ valuation K (IsDiscreteValuationRing.maximalIdeal R) y ≤ 1 := ⟨hx, hy⟩
  refine ⟨hns, ?_⟩
  simp only [reducePoint_alt, dif_pos hxy, dif_pos hns]

end ReduceSome

theorem solution
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.HasGoodReduction R] {x y : K} (h : W.toAffine.Nonsingular x y)
    (hx : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1)
    (hy : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) y ≤ 1) :
    ∃ h', WeierstrassCurve.reducePoint_alt R W (.some x y h)
      = .some (WeierstrassCurve.reduceCoord R x) (WeierstrassCurve.reduceCoord R y) h' :=
  ReduceSome.reducePoint_some' R W h hx hy
end P2MW.S_WeierstrassCurve_reducePoint_some
end

-- Theorems/Thm_WeierstrassCurve_reducePoint_some.lean
section
theorem WeierstrassCurve.reducePoint_some
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.HasGoodReduction R] {x y : K} (h : W.toAffine.Nonsingular x y)
    (hx : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1)
    (hy : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) y ≤ 1) :
    ∃ h', WeierstrassCurve.reducePoint_alt R W (.some x y h)
      = .some (WeierstrassCurve.reduceCoord R x) (WeierstrassCurve.reduceCoord R y) h' := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_reducePoint_some.solution
end

#print axioms WeierstrassCurve.reducePoint_some

-- P2M/Sol/S_WeierstrassCurve_reducePoint_some_eq_zero_iff.lean
section
namespace P2MW.S_WeierstrassCurve_reducePoint_some_eq_zero_iff

set_option autoImplicit false

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

theorem solution
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.HasGoodReduction R] {x y : K} (h : W.toAffine.Nonsingular x y) :
    WeierstrassCurve.reducePoint_alt R W (.some x y h) = .zero ↔
      ¬ IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 := by
  classical
  constructor
  · intro h0 hx
    have hy : valuation K (IsDiscreteValuationRing.maximalIdeal R) y ≤ 1 :=
      WeierstrassCurve.valuation_le_one_of_equation R W h.left hx
    obtain ⟨h', hsome⟩ := WeierstrassCurve.reducePoint_some R W h hx hy
    rw [hsome] at h0
    exact Affine.Point.some_ne_zero h' (h0.trans (Affine.Point.zero_def).symm)
  · intro hx
    show (if _ : valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 ∧
        valuation K (IsDiscreteValuationRing.maximalIdeal R) y ≤ 1
        then _ else Affine.Point.zero) = Affine.Point.zero
    rw [dif_neg (fun hc => hx hc.1)]
end P2MW.S_WeierstrassCurve_reducePoint_some_eq_zero_iff
end

-- Theorems/Thm_WeierstrassCurve_reducePoint_some_eq_zero_iff.lean
section
theorem WeierstrassCurve.reducePoint_some_eq_zero_iff
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.HasGoodReduction R] {x y : K} (h : W.toAffine.Nonsingular x y) :
    WeierstrassCurve.reducePoint_alt R W (.some x y h) = .zero ↔
      ¬ IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_reducePoint_some_eq_zero_iff.solution
end

#print axioms WeierstrassCurve.reducePoint_some_eq_zero_iff

-- P2M/Sol/S_WeierstrassCurve_reducePoint_some_add_some_of_le_one.lean
section
namespace P2MW.S_WeierstrassCurve_reducePoint_some_add_some_of_le_one

namespace WeierstrassCurve
p2m_export "WeierstrassCurve" "integralModel_a₂_eq Affine Affine.negY HasGoodReduction Affine.Y_eq_of_Y_ne Affine.slope_of_X_ne hasGoodReduction_iff_isElliptic_reduction a₃ Affine.Point.add_of_Y_eq a₁ map a₄ a₂ Affine.map_equation a₆ Affine.Point.some Affine.nonsingular_iff' Affine.Point.some.injEq integralModel_a₃_eq integralModel_a₁_eq reduction Affine.map_addY integralModel integralModel_a₆_eq Affine.map_addX Affine.nonsingular_add toAffine Affine.slope_of_Y_ne Affine.Point baseChange_integralModel_eq Affine.addX Affine.Point.add_some map_a₆ map_a₁ Affine.equation_iff_nonsingular map_a₄ Affine.equation_iff integralModel_a₄_eq map_a₂ map_a₃ reduceCoord reducePoint_alt valuation_le_one_of_equation reducePoint_some reducePoint_some_eq_zero_iff"
p2m_open "WeierstrassCurve"

namespace ReducePointAddPort

open IsDiscreteValuationRing IsLocalRing
open IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

variable (R) (W : WeierstrassCurve K)

theorem exists_algebraMap_eq_of_valuation_le_one {x : K}
    (hx : valuation K (maximalIdeal R) x ≤ 1) : ∃ r : R, algebraMap R K r = x :=
  exists_lift_of_le_one hx

variable [W.HasGoodReduction R]

theorem reduceCoord_algebraMap (r : R) :
    reduceCoord R (algebraMap R K r) = residue R r := by
  have hex : ∃ r' : R, algebraMap R K r' = algebraMap R K r := ⟨r, rfl⟩
  rw [reduceCoord, dif_pos hex]
  exact congrArg _ (IsFractionRing.injective R K hex.choose_spec)

theorem reduceCoord_eq_zero_iff_lt {x : K}
    (hx : valuation K (maximalIdeal R) x ≤ 1) :
    reduceCoord R x = 0 ↔ valuation K (maximalIdeal R) x < 1 := by
  obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_valuation_le_one R hx
  rw [← hr, reduceCoord_algebraMap, residue_eq_zero_iff]
  exact (valuation_lt_one_iff_mem (K := K) (maximalIdeal R) r).symm

theorem reduction_a₁ : (reduction R W).a₁ = residue R (integralModel R W).a₁ := by
  simp only [reduction, map_a₁]

theorem reduction_a₂ : (reduction R W).a₂ = residue R (integralModel R W).a₂ := by
  simp only [reduction, map_a₂]

theorem reduction_a₃ : (reduction R W).a₃ = residue R (integralModel R W).a₃ := by
  simp only [reduction, map_a₃]

theorem reduction_a₄ : (reduction R W).a₄ = residue R (integralModel R W).a₄ := by
  simp only [reduction, map_a₄]

theorem reduction_a₆ : (reduction R W).a₆ = residue R (integralModel R W).a₆ := by
  simp only [reduction, map_a₆]

theorem equation_lift {x y : K} (h : W.toAffine.Equation x y) {rx ry : R}
    (hrx : algebraMap R K rx = x) (hry : algebraMap R K ry = y) :
    (integralModel R W).toAffine.Equation rx ry := by
  have heqK : ((integralModel R W).map (algebraMap R K)).toAffine.Equation
      (algebraMap R K rx) (algebraMap R K ry) := by
    have hbc : (integralModel R W).map (algebraMap R K) = W := baseChange_integralModel_eq R W
    rw [hbc, hrx, hry]
    exact h
  exact (Affine.map_equation _ (IsFractionRing.injective R K) _ _).mp heqK

theorem reduced_nonsingular {rx ry : R} (h : (integralModel R W).toAffine.Equation rx ry) :
    (reduction R W).toAffine.Nonsingular (residue R rx) (residue R ry) := by
  haveI hell : (reduction R W).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).mp ‹W.HasGoodReduction R›
  have heqk : (reduction R W).toAffine.Equation (residue R rx) (residue R ry) :=
    h.map (residue R)
  exact Affine.equation_iff_nonsingular.mp heqk

theorem slope_identity {x₁ y₁ x₂ y₂ : K} (h₁ : W.toAffine.Equation x₁ y₁)
    (h₂ : W.toAffine.Equation x₂ y₂) :
    (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x₁ + W.a₃)
      = (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂) := by
  rw [Affine.equation_iff] at h₁ h₂
  linear_combination h₁ - h₂

theorem slope_spec [DecidableEq K] [DecidableEq (ResidueField R)]
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : valuation K (maximalIdeal R) x₁ ≤ 1) (hy₁ : valuation K (maximalIdeal R) y₁ ≤ 1)
    (hx₂ : valuation K (maximalIdeal R) x₂ ≤ 1) (hy₂ : valuation K (maximalIdeal R) y₂ ≤ 1)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂))
    (hcol : ¬(reduceCoord R x₁ = reduceCoord R x₂ ∧
      reduceCoord R y₁ = (reduction R W).toAffine.negY (reduceCoord R x₂) (reduceCoord R y₂))) :
    valuation K (maximalIdeal R) (W.toAffine.slope x₁ x₂ y₁ y₂) ≤ 1 ∧
      reduceCoord R (W.toAffine.slope x₁ x₂ y₁ y₂)
        = (reduction R W).toAffine.slope (reduceCoord R x₁) (reduceCoord R x₂)
            (reduceCoord R y₁) (reduceCoord R y₂) := by
  obtain ⟨r1x, h1x⟩ := exists_algebraMap_eq_of_valuation_le_one R hx₁
  obtain ⟨r1y, h1y⟩ := exists_algebraMap_eq_of_valuation_le_one R hy₁
  obtain ⟨r2x, h2x⟩ := exists_algebraMap_eq_of_valuation_le_one R hx₂
  obtain ⟨r2y, h2y⟩ := exists_algebraMap_eq_of_valuation_le_one R hy₂
  have hc1x : reduceCoord R x₁ = residue R r1x := by rw [← h1x, reduceCoord_algebraMap]
  have hc1y : reduceCoord R y₁ = residue R r1y := by rw [← h1y, reduceCoord_algebraMap]
  have hc2x : reduceCoord R x₂ = residue R r2x := by rw [← h2x, reduceCoord_algebraMap]
  have hc2y : reduceCoord R y₂ = residue R r2y := by rw [← h2y, reduceCoord_algebraMap]
  rw [hc1x, hc1y, hc2x, hc2y] at hcol ⊢
  have hE1k : (reduction R W).toAffine.Equation (residue R r1x) (residue R r1y) :=
    (equation_lift R W h₁.1 h1x h1y).map (residue R)
  have hE2k : (reduction R W).toAffine.Equation (residue R r2x) (residue R r2y) :=
    (equation_lift R W h₂.1 h2x h2y).map (residue R)
  by_cases hxK : x₁ = x₂
  ·
    have hyne : y₁ ≠ W.toAffine.negY x₂ y₂ := fun hy => hxy ⟨hxK, hy⟩
    have hy12 : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hxK hyne
    have hr12x : r1x = r2x := IsFractionRing.injective R K (by rw [h1x, h2x, hxK])
    have hr12y : r1y = r2y := IsFractionRing.injective R K (by rw [h1y, h2y, hy12])
    rw [Affine.slope_of_Y_ne hxK hyne]

    have hdK : y₁ - W.toAffine.negY x₁ y₁
        = algebraMap R K (r1y - (integralModel R W).toAffine.negY r1x r1y) := by
      simp only [Affine.negY, map_sub, map_neg, map_mul, h1x, h1y,
        integralModel_a₁_eq, integralModel_a₃_eq]
    have hdbar : residue R (r1y - (integralModel R W).toAffine.negY r1x r1y)
        = residue R r1y - (reduction R W).toAffine.negY (residue R r1x) (residue R r1y) := by
      simp only [Affine.negY, map_sub, map_neg, map_mul, reduction_a₁, reduction_a₃]
    have hdne : residue R r1y
        - (reduction R W).toAffine.negY (residue R r1x) (residue R r1y) ≠ 0 := by
      rw [sub_ne_zero]
      intro hcontra
      exact hcol ⟨congrArg _ hr12x,
        by rw [← congrArg (residue R) hr12x, ← congrArg (residue R) hr12y]; exact hcontra⟩
    have hvd_le : valuation K (maximalIdeal R) (y₁ - W.toAffine.negY x₁ y₁) ≤ 1 := by
      rw [hdK]; exact valuation_le_one _ _
    have hvd_one : valuation K (maximalIdeal R) (y₁ - W.toAffine.negY x₁ y₁) = 1 := by
      rcases lt_or_eq_of_le hvd_le with hlt | heq
      · have h0 := (reduceCoord_eq_zero_iff_lt R hvd_le).mpr hlt
        rw [hdK, reduceCoord_algebraMap, hdbar] at h0
        exact absurd h0 hdne
      · exact heq
    have hd0 : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 :=
      (Valuation.ne_zero_iff _).mp (by rw [hvd_one]; exact one_ne_zero)

    have hnK : 3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁
        = algebraMap R K (3 * r1x ^ 2 + 2 * (integralModel R W).a₂ * r1x
            + (integralModel R W).a₄ - (integralModel R W).a₁ * r1y) := by
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, h1x, h1y,
        integralModel_a₁_eq, integralModel_a₂_eq, integralModel_a₄_eq]
    have hvn_le : valuation K (maximalIdeal R)
        (3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁) ≤ 1 := by
      rw [hnK]; exact valuation_le_one _ _
    have hvℓ : valuation K (maximalIdeal R)
        ((3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁)
          / (y₁ - W.toAffine.negY x₁ y₁)) ≤ 1 := by
      rw [map_div₀, hvd_one, div_one]; exact hvn_le
    refine ⟨hvℓ, ?_⟩

    obtain ⟨rl, hrl⟩ := exists_algebraMap_eq_of_valuation_le_one R hvℓ
    have hld : rl * (r1y - (integralModel R W).toAffine.negY r1x r1y)
        = 3 * r1x ^ 2 + 2 * (integralModel R W).a₂ * r1x
            + (integralModel R W).a₄ - (integralModel R W).a₁ * r1y := by
      apply IsFractionRing.injective R K
      rw [map_mul, hrl, ← hdK, div_mul_cancel₀ _ hd0, hnK]
    have hlres : residue R rl
        * (residue R r1y - (reduction R W).toAffine.negY (residue R r1x) (residue R r1y))
        = residue R (3 * r1x ^ 2 + 2 * (integralModel R W).a₂ * r1x
            + (integralModel R W).a₄ - (integralModel R W).a₁ * r1y) := by
      rw [← hdbar, ← map_mul, hld]
    have hnbar : residue R (3 * r1x ^ 2 + 2 * (integralModel R W).a₂ * r1x
            + (integralModel R W).a₄ - (integralModel R W).a₁ * r1y)
        = 3 * residue R r1x ^ 2 + 2 * (reduction R W).toAffine.a₂ * residue R r1x
            + (reduction R W).toAffine.a₄ - (reduction R W).toAffine.a₁ * residue R r1y := by
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat,
        reduction_a₁, reduction_a₂, reduction_a₄]
    rw [← hrl, reduceCoord_algebraMap,
      Affine.slope_of_Y_ne (congrArg _ hr12x) (fun h => hcol ⟨congrArg _ hr12x, h⟩),
      eq_div_iff hdne]
    exact hlres.trans hnbar
  ·
    rw [Affine.slope_of_X_ne hxK]
    by_cases hxbar : residue R r1x = residue R r2x
    ·
      have hybarne : residue R r1y
          ≠ (reduction R W).toAffine.negY (residue R r2x) (residue R r2y) :=
        fun h => hcol ⟨hxbar, h⟩
      have hy12bar : residue R r1y = residue R r2y :=
        Affine.Y_eq_of_Y_ne hE1k hE2k hxbar hybarne
      have hd₂K : y₁ + y₂ + W.toAffine.a₁ * x₁ + W.toAffine.a₃
          = algebraMap R K (r1y + r2y + (integralModel R W).a₁ * r1x
              + (integralModel R W).a₃) := by
        simp only [map_add, map_mul, h1x, h1y, h2y, integralModel_a₁_eq, integralModel_a₃_eq]
      have hd₂bar : residue R (r1y + r2y + (integralModel R W).a₁ * r1x
              + (integralModel R W).a₃)
          = residue R r1y + residue R r2y
              + (reduction R W).toAffine.a₁ * residue R r1x
              + (reduction R W).toAffine.a₃ := by
        simp only [map_add, map_mul, reduction_a₁, reduction_a₃]
      have hd₂ne : residue R r1y + residue R r2y
          + (reduction R W).toAffine.a₁ * residue R r1x + (reduction R W).toAffine.a₃ ≠ 0 := by
        intro h0
        apply hybarne
        simp only [Affine.negY]
        rw [← hxbar]
        linear_combination h0
      have hvd₂_le : valuation K (maximalIdeal R)
          (y₁ + y₂ + W.toAffine.a₁ * x₁ + W.toAffine.a₃) ≤ 1 := by
        rw [hd₂K]; exact valuation_le_one _ _
      have hvd₂_one : valuation K (maximalIdeal R)
          (y₁ + y₂ + W.toAffine.a₁ * x₁ + W.toAffine.a₃) = 1 := by
        rcases lt_or_eq_of_le hvd₂_le with hlt | heq
        · have h0 := (reduceCoord_eq_zero_iff_lt R hvd₂_le).mpr hlt
          rw [hd₂K, reduceCoord_algebraMap, hd₂bar] at h0
          exact absurd h0 hd₂ne
        · exact heq
      have hd₂0 : y₁ + y₂ + W.toAffine.a₁ * x₁ + W.toAffine.a₃ ≠ 0 :=
        (Valuation.ne_zero_iff _).mp (by rw [hvd₂_one]; exact one_ne_zero)
      have hℓeq : (y₁ - y₂) / (x₁ - x₂)
          = (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.toAffine.a₂ * (x₁ + x₂) + W.toAffine.a₄
              - W.toAffine.a₁ * y₂)
            / (y₁ + y₂ + W.toAffine.a₁ * x₁ + W.toAffine.a₃) := by
        rw [div_eq_div_iff (sub_ne_zero.mpr hxK) hd₂0]
        linear_combination slope_identity W h₁.1 h₂.1
      rw [hℓeq]
      have hNK : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.toAffine.a₂ * (x₁ + x₂) + W.toAffine.a₄
              - W.toAffine.a₁ * y₂
          = algebraMap R K (r1x ^ 2 + r1x * r2x + r2x ^ 2
              + (integralModel R W).a₂ * (r1x + r2x) + (integralModel R W).a₄
              - (integralModel R W).a₁ * r2y) := by
        simp only [map_sub, map_add, map_mul, map_pow, h1x, h2x, h2y,
          integralModel_a₁_eq, integralModel_a₂_eq, integralModel_a₄_eq]
      have hvN_le : valuation K (maximalIdeal R) (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2
          + W.toAffine.a₂ * (x₁ + x₂) + W.toAffine.a₄ - W.toAffine.a₁ * y₂) ≤ 1 := by
        rw [hNK]; exact valuation_le_one _ _
      have hvℓ : valuation K (maximalIdeal R) ((x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2
          + W.toAffine.a₂ * (x₁ + x₂) + W.toAffine.a₄ - W.toAffine.a₁ * y₂)
            / (y₁ + y₂ + W.toAffine.a₁ * x₁ + W.toAffine.a₃)) ≤ 1 := by
        rw [map_div₀, hvd₂_one, div_one]; exact hvN_le
      refine ⟨hvℓ, ?_⟩
      obtain ⟨rl, hrl⟩ := exists_algebraMap_eq_of_valuation_le_one R hvℓ
      have hld : rl * (r1y + r2y + (integralModel R W).a₁ * r1x + (integralModel R W).a₃)
          = r1x ^ 2 + r1x * r2x + r2x ^ 2 + (integralModel R W).a₂ * (r1x + r2x)
              + (integralModel R W).a₄ - (integralModel R W).a₁ * r2y := by
        apply IsFractionRing.injective R K
        rw [map_mul, hrl, ← hd₂K, div_mul_cancel₀ _ hd₂0, hNK]
      have hNbar : residue R (r1x ^ 2 + r1x * r2x + r2x ^ 2
              + (integralModel R W).a₂ * (r1x + r2x) + (integralModel R W).a₄
              - (integralModel R W).a₁ * r2y)
          = residue R r1x ^ 2 + residue R r1x * residue R r2x + residue R r2x ^ 2
              + (reduction R W).toAffine.a₂ * (residue R r1x + residue R r2x)
              + (reduction R W).toAffine.a₄
              - (reduction R W).toAffine.a₁ * residue R r2y := by
        simp only [map_sub, map_add, map_mul, map_pow, reduction_a₁, reduction_a₂, reduction_a₄]
      have h1 : residue R r1y
            - (reduction R W).toAffine.negY (residue R r1x) (residue R r1y)
          = residue R r1y + residue R r2y + (reduction R W).toAffine.a₁ * residue R r1x
              + (reduction R W).toAffine.a₃ := by
        simp only [Affine.negY]
        linear_combination hy12bar
      have h2 : 3 * residue R r1x ^ 2 + 2 * (reduction R W).toAffine.a₂ * residue R r1x
              + (reduction R W).toAffine.a₄ - (reduction R W).toAffine.a₁ * residue R r1y
          = residue R r1x ^ 2 + residue R r1x * residue R r2x + residue R r2x ^ 2
              + (reduction R W).toAffine.a₂ * (residue R r1x + residue R r2x)
              + (reduction R W).toAffine.a₄
              - (reduction R W).toAffine.a₁ * residue R r2y := by
        linear_combination (2 * residue R r1x + residue R r2x
            + (reduction R W).toAffine.a₂) * hxbar
          - (reduction R W).toAffine.a₁ * hy12bar
      have htdne : residue R r1y
          - (reduction R W).toAffine.negY (residue R r1x) (residue R r1y) ≠ 0 := by
        rw [h1]; exact hd₂ne
      rw [← hrl, reduceCoord_algebraMap, Affine.slope_of_Y_ne hxbar hybarne,
        eq_div_iff htdne, h1, h2, ← hd₂bar, ← hNbar, ← map_mul, hld]
    ·
      have hdxK : x₁ - x₂ = algebraMap R K (r1x - r2x) := by
        simp only [map_sub, h1x, h2x]
      have hdxne : residue R r1x - residue R r2x ≠ 0 := sub_ne_zero.mpr hxbar
      have hvdx_le : valuation K (maximalIdeal R) (x₁ - x₂) ≤ 1 := by
        rw [hdxK]; exact valuation_le_one _ _
      have hvdx_one : valuation K (maximalIdeal R) (x₁ - x₂) = 1 := by
        rcases lt_or_eq_of_le hvdx_le with hlt | heq
        · have h0 := (reduceCoord_eq_zero_iff_lt R hvdx_le).mpr hlt
          rw [hdxK, reduceCoord_algebraMap, map_sub] at h0
          exact absurd h0 hdxne
        · exact heq
      have hdx0 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxK
      have hdyK : y₁ - y₂ = algebraMap R K (r1y - r2y) := by
        simp only [map_sub, h1y, h2y]
      have hvdy_le : valuation K (maximalIdeal R) (y₁ - y₂) ≤ 1 := by
        rw [hdyK]; exact valuation_le_one _ _
      have hvℓ : valuation K (maximalIdeal R) ((y₁ - y₂) / (x₁ - x₂)) ≤ 1 := by
        rw [map_div₀, hvdx_one, div_one]; exact hvdy_le
      refine ⟨hvℓ, ?_⟩
      obtain ⟨rl, hrl⟩ := exists_algebraMap_eq_of_valuation_le_one R hvℓ
      have hld : rl * (r1x - r2x) = r1y - r2y := by
        apply IsFractionRing.injective R K
        rw [map_mul, hrl, ← hdxK, div_mul_cancel₀ _ hdx0, hdyK]
      rw [← hrl, reduceCoord_algebraMap, Affine.slope_of_X_ne hxbar, eq_div_iff hdxne]
      calc residue R rl * (residue R r1x - residue R r2x)
          = residue R (rl * (r1x - r2x)) := by rw [map_mul, map_sub]
        _ = residue R (r1y - r2y) := by rw [hld]
        _ = residue R r1y - residue R r2y := map_sub _ _ _

theorem slope_pole [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : valuation K (maximalIdeal R) x₁ ≤ 1) (hy₁ : valuation K (maximalIdeal R) y₁ ≤ 1)
    (hx₂ : valuation K (maximalIdeal R) x₂ ≤ 1) (hy₂ : valuation K (maximalIdeal R) y₂ ≤ 1)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂))
    (hcolx : reduceCoord R x₁ = reduceCoord R x₂)
    (hcoly : reduceCoord R y₁
      = (reduction R W).toAffine.negY (reduceCoord R x₂) (reduceCoord R y₂)) :
    1 < valuation K (maximalIdeal R) (W.toAffine.slope x₁ x₂ y₁ y₂) := by
  obtain ⟨r1x, h1x⟩ := exists_algebraMap_eq_of_valuation_le_one R hx₁
  obtain ⟨r1y, h1y⟩ := exists_algebraMap_eq_of_valuation_le_one R hy₁
  obtain ⟨r2x, h2x⟩ := exists_algebraMap_eq_of_valuation_le_one R hx₂
  obtain ⟨r2y, h2y⟩ := exists_algebraMap_eq_of_valuation_le_one R hy₂
  have hc1x : reduceCoord R x₁ = residue R r1x := by rw [← h1x, reduceCoord_algebraMap]
  have hc1y : reduceCoord R y₁ = residue R r1y := by rw [← h1y, reduceCoord_algebraMap]
  have hc2x : reduceCoord R x₂ = residue R r2x := by rw [← h2x, reduceCoord_algebraMap]
  have hc2y : reduceCoord R y₂ = residue R r2y := by rw [← h2y, reduceCoord_algebraMap]
  rw [hc1x, hc2x] at hcolx
  rw [hc1y, hc2x, hc2y] at hcoly
  have hns1k : (reduction R W).toAffine.Nonsingular (residue R r1x) (residue R r1y) :=
    reduced_nonsingular R W (equation_lift R W h₁.1 h1x h1y)
  by_cases hxK : x₁ = x₂
  ·
    have hyne : y₁ ≠ W.toAffine.negY x₂ y₂ := fun hy => hxy ⟨hxK, hy⟩
    have hy12 : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hxK hyne
    have hr12x : r1x = r2x := IsFractionRing.injective R K (by rw [h1x, h2x, hxK])
    have hr12y : r1y = r2y := IsFractionRing.injective R K (by rw [h1y, h2y, hy12])
    rw [Affine.slope_of_Y_ne hxK hyne]
    have hdK : y₁ - W.toAffine.negY x₁ y₁
        = algebraMap R K (r1y - (integralModel R W).toAffine.negY r1x r1y) := by
      simp only [Affine.negY, map_sub, map_neg, map_mul, h1x, h1y,
        integralModel_a₁_eq, integralModel_a₃_eq]
    have hdbar : residue R (r1y - (integralModel R W).toAffine.negY r1x r1y)
        = residue R r1y - (reduction R W).toAffine.negY (residue R r1x) (residue R r1y) := by
      simp only [Affine.negY, map_sub, map_neg, map_mul, reduction_a₁, reduction_a₃]
    have hdbar0 : residue R r1y
        - (reduction R W).toAffine.negY (residue R r1x) (residue R r1y) = 0 := by
      rw [← congrArg (residue R) hr12x, ← congrArg (residue R) hr12y] at hcoly
      rw [sub_eq_zero]
      exact hcoly
    have hvd_le : valuation K (maximalIdeal R) (y₁ - W.toAffine.negY x₁ y₁) ≤ 1 := by
      rw [hdK]; exact valuation_le_one _ _
    have hvd_lt : valuation K (maximalIdeal R) (y₁ - W.toAffine.negY x₁ y₁) < 1 := by
      refine (reduceCoord_eq_zero_iff_lt R hvd_le).mp ?_
      rw [hdK, reduceCoord_algebraMap, hdbar, hdbar0]
    have hd0 : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 :=
      sub_ne_zero.mpr (fun hcon => hyne (hcon.trans (by rw [hxK, hy12])))
    have hvd0 : valuation K (maximalIdeal R) (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hd0

    have hnK : 3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁
        = algebraMap R K (3 * r1x ^ 2 + 2 * (integralModel R W).a₂ * r1x
            + (integralModel R W).a₄ - (integralModel R W).a₁ * r1y) := by
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, h1x, h1y,
        integralModel_a₁_eq, integralModel_a₂_eq, integralModel_a₄_eq]
    have hvn_le : valuation K (maximalIdeal R)
        (3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁) ≤ 1 := by
      rw [hnK]; exact valuation_le_one _ _
    have hnbar : residue R (3 * r1x ^ 2 + 2 * (integralModel R W).a₂ * r1x
            + (integralModel R W).a₄ - (integralModel R W).a₁ * r1y)
        = 3 * residue R r1x ^ 2 + 2 * (reduction R W).toAffine.a₂ * residue R r1x
            + (reduction R W).toAffine.a₄ - (reduction R W).toAffine.a₁ * residue R r1y := by
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat,
        reduction_a₁, reduction_a₂, reduction_a₄]
    have h2tor : 2 * residue R r1y + (reduction R W).toAffine.a₁ * residue R r1x
        + (reduction R W).toAffine.a₃ = 0 := by
      have h0 := hdbar0
      simp only [Affine.negY] at h0
      linear_combination h0
    have hnbarne : 3 * residue R r1x ^ 2 + 2 * (reduction R W).toAffine.a₂ * residue R r1x
        + (reduction R W).toAffine.a₄ - (reduction R W).toAffine.a₁ * residue R r1y ≠ 0 := by
      obtain ⟨-, hdisj⟩ := (Affine.nonsingular_iff' _ _).mp hns1k
      rcases hdisj with h | h
      · intro hcon
        apply h
        linear_combination -hcon
      · exact absurd h2tor h
    have hvn_one : valuation K (maximalIdeal R)
        (3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁) = 1 := by
      rcases lt_or_eq_of_le hvn_le with hlt | heq
      · have h0 := (reduceCoord_eq_zero_iff_lt R hvn_le).mpr hlt
        rw [hnK, reduceCoord_algebraMap, hnbar] at h0
        exact absurd h0 hnbarne
      · exact heq
    by_contra hle
    rw [not_lt] at hle
    have hlt : valuation K (maximalIdeal R) (3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁
        + W.toAffine.a₄ - W.toAffine.a₁ * y₁) < 1 := by
      calc valuation K (maximalIdeal R) (3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁
              + W.toAffine.a₄ - W.toAffine.a₁ * y₁)
          = valuation K (maximalIdeal R) ((3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁
              + W.toAffine.a₄ - W.toAffine.a₁ * y₁) / (y₁ - W.toAffine.negY x₁ y₁))
            * valuation K (maximalIdeal R) (y₁ - W.toAffine.negY x₁ y₁) := by
            rw [map_div₀, div_mul_cancel₀ _ hvd0]
        _ ≤ 1 * valuation K (maximalIdeal R) (y₁ - W.toAffine.negY x₁ y₁) :=
            mul_le_mul_left hle _
        _ = valuation K (maximalIdeal R) (y₁ - W.toAffine.negY x₁ y₁) := one_mul _
        _ < 1 := hvd_lt
    rw [hvn_one] at hlt
    exact lt_irrefl _ hlt
  ·
    rw [Affine.slope_of_X_ne hxK]
    have hdxK : x₁ - x₂ = algebraMap R K (r1x - r2x) := by
      simp only [map_sub, h1x, h2x]
    have hvdx_le : valuation K (maximalIdeal R) (x₁ - x₂) ≤ 1 := by
      rw [hdxK]; exact valuation_le_one _ _
    have hvdx_lt : valuation K (maximalIdeal R) (x₁ - x₂) < 1 := by
      refine (reduceCoord_eq_zero_iff_lt R hvdx_le).mp ?_
      rw [hdxK, reduceCoord_algebraMap, map_sub, sub_eq_zero]
      exact hcolx
    have hdx0 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxK
    have hvdx0 : valuation K (maximalIdeal R) (x₁ - x₂) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hdx0
    by_cases hybar : residue R r1y = residue R r2y
    ·
      simp only [Affine.negY] at hcoly
      have hd₂K : y₁ + y₂ + W.toAffine.a₁ * x₁ + W.toAffine.a₃
          = algebraMap R K (r1y + r2y + (integralModel R W).a₁ * r1x
              + (integralModel R W).a₃) := by
        simp only [map_add, map_mul, h1x, h1y, h2y, integralModel_a₁_eq, integralModel_a₃_eq]
      have hd₂bar : residue R (r1y + r2y + (integralModel R W).a₁ * r1x
              + (integralModel R W).a₃)
          = residue R r1y + residue R r2y
              + (reduction R W).toAffine.a₁ * residue R r1x
              + (reduction R W).toAffine.a₃ := by
        simp only [map_add, map_mul, reduction_a₁, reduction_a₃]
      have hd₂bar0 : residue R r1y + residue R r2y
          + (reduction R W).toAffine.a₁ * residue R r1x
          + (reduction R W).toAffine.a₃ = 0 := by
        linear_combination hcoly + (reduction R W).toAffine.a₁ * hcolx
      have hvd₂_le : valuation K (maximalIdeal R)
          (y₁ + y₂ + W.toAffine.a₁ * x₁ + W.toAffine.a₃) ≤ 1 := by
        rw [hd₂K]; exact valuation_le_one _ _
      have hvd₂_lt : valuation K (maximalIdeal R)
          (y₁ + y₂ + W.toAffine.a₁ * x₁ + W.toAffine.a₃) < 1 := by
        refine (reduceCoord_eq_zero_iff_lt R hvd₂_le).mp ?_
        rw [hd₂K, reduceCoord_algebraMap, hd₂bar, hd₂bar0]

      have hNK : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.toAffine.a₂ * (x₁ + x₂) + W.toAffine.a₄
              - W.toAffine.a₁ * y₂
          = algebraMap R K (r1x ^ 2 + r1x * r2x + r2x ^ 2
              + (integralModel R W).a₂ * (r1x + r2x) + (integralModel R W).a₄
              - (integralModel R W).a₁ * r2y) := by
        simp only [map_sub, map_add, map_mul, map_pow, h1x, h2x, h2y,
          integralModel_a₁_eq, integralModel_a₂_eq, integralModel_a₄_eq]
      have hvN_le : valuation K (maximalIdeal R) (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2
          + W.toAffine.a₂ * (x₁ + x₂) + W.toAffine.a₄ - W.toAffine.a₁ * y₂) ≤ 1 := by
        rw [hNK]; exact valuation_le_one _ _
      have hNbar : residue R (r1x ^ 2 + r1x * r2x + r2x ^ 2
              + (integralModel R W).a₂ * (r1x + r2x) + (integralModel R W).a₄
              - (integralModel R W).a₁ * r2y)
          = residue R r1x ^ 2 + residue R r1x * residue R r2x + residue R r2x ^ 2
              + (reduction R W).toAffine.a₂ * (residue R r1x + residue R r2x)
              + (reduction R W).toAffine.a₄
              - (reduction R W).toAffine.a₁ * residue R r2y := by
        simp only [map_sub, map_add, map_mul, map_pow, reduction_a₁, reduction_a₂, reduction_a₄]
      have h2tor : 2 * residue R r1y + (reduction R W).toAffine.a₁ * residue R r1x
          + (reduction R W).toAffine.a₃ = 0 := by
        linear_combination hd₂bar0 + hybar
      have hNbarne : residue R r1x ^ 2 + residue R r1x * residue R r2x + residue R r2x ^ 2
          + (reduction R W).toAffine.a₂ * (residue R r1x + residue R r2x)
          + (reduction R W).toAffine.a₄
          - (reduction R W).toAffine.a₁ * residue R r2y ≠ 0 := by
        obtain ⟨-, hdisj⟩ := (Affine.nonsingular_iff' _ _).mp hns1k
        rcases hdisj with h | h
        · intro hcon
          apply h
          linear_combination -hcon - (2 * residue R r1x + residue R r2x
              + (reduction R W).toAffine.a₂) * hcolx + (reduction R W).toAffine.a₁ * hybar
        · exact absurd h2tor h
      have hvN_one : valuation K (maximalIdeal R) (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2
          + W.toAffine.a₂ * (x₁ + x₂) + W.toAffine.a₄ - W.toAffine.a₁ * y₂) = 1 := by
        rcases lt_or_eq_of_le hvN_le with hlt | heq
        · have h0 := (reduceCoord_eq_zero_iff_lt R hvN_le).mpr hlt
          rw [hNK, reduceCoord_algebraMap, hNbar] at h0
          exact absurd h0 hNbarne
        · exact heq
      have hd₂0 : y₁ + y₂ + W.toAffine.a₁ * x₁ + W.toAffine.a₃ ≠ 0 := by
        intro h0
        have hid := slope_identity W h₁.1 h₂.1
        rw [h0, mul_zero] at hid
        have hN0 := (mul_eq_zero.mp hid.symm).resolve_left hdx0
        rw [hN0, map_zero] at hvN_one
        exact zero_ne_one hvN_one
      have hvd₂0 : valuation K (maximalIdeal R)
          (y₁ + y₂ + W.toAffine.a₁ * x₁ + W.toAffine.a₃) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr hd₂0
      have hℓeq : (y₁ - y₂) / (x₁ - x₂)
          = (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.toAffine.a₂ * (x₁ + x₂) + W.toAffine.a₄
              - W.toAffine.a₁ * y₂)
            / (y₁ + y₂ + W.toAffine.a₁ * x₁ + W.toAffine.a₃) := by
        rw [div_eq_div_iff (sub_ne_zero.mpr hxK) hd₂0]
        linear_combination slope_identity W h₁.1 h₂.1
      rw [hℓeq]
      by_contra hle
      rw [not_lt] at hle
      have hlt : valuation K (maximalIdeal R) (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2
          + W.toAffine.a₂ * (x₁ + x₂) + W.toAffine.a₄ - W.toAffine.a₁ * y₂) < 1 := by
        calc valuation K (maximalIdeal R) (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2
                + W.toAffine.a₂ * (x₁ + x₂) + W.toAffine.a₄ - W.toAffine.a₁ * y₂)
            = valuation K (maximalIdeal R) ((x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2
                + W.toAffine.a₂ * (x₁ + x₂) + W.toAffine.a₄ - W.toAffine.a₁ * y₂)
                  / (y₁ + y₂ + W.toAffine.a₁ * x₁ + W.toAffine.a₃))
              * valuation K (maximalIdeal R)
                  (y₁ + y₂ + W.toAffine.a₁ * x₁ + W.toAffine.a₃) := by
              rw [map_div₀, div_mul_cancel₀ _ hvd₂0]
          _ ≤ 1 * valuation K (maximalIdeal R)
                (y₁ + y₂ + W.toAffine.a₁ * x₁ + W.toAffine.a₃) :=
              mul_le_mul_left hle _
          _ = valuation K (maximalIdeal R)
                (y₁ + y₂ + W.toAffine.a₁ * x₁ + W.toAffine.a₃) := one_mul _
          _ < 1 := hvd₂_lt
      rw [hvN_one] at hlt
      exact lt_irrefl _ hlt
    ·
      have hdyK : y₁ - y₂ = algebraMap R K (r1y - r2y) := by
        simp only [map_sub, h1y, h2y]
      have hvdy_le : valuation K (maximalIdeal R) (y₁ - y₂) ≤ 1 := by
        rw [hdyK]; exact valuation_le_one _ _
      have hvdy_one : valuation K (maximalIdeal R) (y₁ - y₂) = 1 := by
        rcases lt_or_eq_of_le hvdy_le with hlt | heq
        · have h0 := (reduceCoord_eq_zero_iff_lt R hvdy_le).mpr hlt
          rw [hdyK, reduceCoord_algebraMap, map_sub, sub_eq_zero] at h0
          exact absurd h0 hybar
        · exact heq
      by_contra hle
      rw [not_lt] at hle
      have hlt : valuation K (maximalIdeal R) (y₁ - y₂) < 1 := by
        calc valuation K (maximalIdeal R) (y₁ - y₂)
            = valuation K (maximalIdeal R) ((y₁ - y₂) / (x₁ - x₂))
              * valuation K (maximalIdeal R) (x₁ - x₂) := by
              rw [map_div₀, div_mul_cancel₀ _ hvdx0]
          _ ≤ 1 * valuation K (maximalIdeal R) (x₁ - x₂) := mul_le_mul_left hle _
          _ = valuation K (maximalIdeal R) (x₁ - x₂) := one_mul _
          _ < 1 := hvdx_lt
      rw [hvdy_one] at hlt
      exact lt_irrefl _ hlt

theorem valuation_a₁_le_one : valuation K (maximalIdeal R) W.a₁ ≤ 1 := by
  rw [← integralModel_a₁_eq R W]; exact valuation_le_one (maximalIdeal R) _

theorem valuation_a₂_le_one : valuation K (maximalIdeal R) W.a₂ ≤ 1 := by
  rw [← integralModel_a₂_eq R W]; exact valuation_le_one (maximalIdeal R) _

theorem valuation_a₃_le_one : valuation K (maximalIdeal R) W.a₃ ≤ 1 := by
  rw [← integralModel_a₃_eq R W]; exact valuation_le_one (maximalIdeal R) _

theorem valuation_a₄_le_one : valuation K (maximalIdeal R) W.a₄ ≤ 1 := by
  rw [← integralModel_a₄_eq R W]; exact valuation_le_one (maximalIdeal R) _

theorem valuation_a₆_le_one : valuation K (maximalIdeal R) W.a₆ ≤ 1 := by
  rw [← integralModel_a₆_eq R W]; exact valuation_le_one (maximalIdeal R) _

theorem reducePoint_add_int_int [DecidableEq K] [DecidableEq (ResidueField R)]
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : valuation K (maximalIdeal R) x₁ ≤ 1) (hx₂ : valuation K (maximalIdeal R) x₂ ≤ 1) :
    reducePoint_alt R W (.some x₁ y₁ h₁ + .some x₂ y₂ h₂)
      = reducePoint_alt R W (.some x₁ y₁ h₁) + reducePoint_alt R W (.some x₂ y₂ h₂) := by
  have hy₁ : valuation K (maximalIdeal R) y₁ ≤ 1 := valuation_le_one_of_equation R W h₁.1 hx₁
  have hy₂ : valuation K (maximalIdeal R) y₂ ≤ 1 := valuation_le_one_of_equation R W h₂.1 hx₂
  obtain ⟨h₁', hrP⟩ := reducePoint_some R W h₁ hx₁ hy₁
  obtain ⟨h₂', hrQ⟩ := reducePoint_some R W h₂ hx₂ hy₂
  obtain ⟨r2x, h2x⟩ := exists_algebraMap_eq_of_valuation_le_one R hx₂
  obtain ⟨r2y, h2y⟩ := exists_algebraMap_eq_of_valuation_le_one R hy₂
  have hc2x : reduceCoord R x₂ = residue R r2x := by rw [← h2x, reduceCoord_algebraMap]
  have hc2y : reduceCoord R y₂ = residue R r2y := by rw [← h2y, reduceCoord_algebraMap]
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  ·
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2, hrP, hrQ]
    have hx' : reduceCoord R x₁ = reduceCoord R x₂ := by rw [hxy.1]
    have hnegK : W.toAffine.negY x₂ y₂
        = algebraMap R K ((integralModel R W).toAffine.negY r2x r2y) := by
      simp only [Affine.negY, map_sub, map_neg, map_mul, h2x, h2y,
        integralModel_a₁_eq, integralModel_a₃_eq]
    have hnegbar : residue R ((integralModel R W).toAffine.negY r2x r2y)
        = (reduction R W).toAffine.negY (residue R r2x) (residue R r2y) := by
      simp only [Affine.negY, map_sub, map_neg, map_mul, reduction_a₁, reduction_a₃]
    have hy' : reduceCoord R y₁
        = (reduction R W).toAffine.negY (reduceCoord R x₂) (reduceCoord R y₂) := by
      rw [hxy.2, hnegK, reduceCoord_algebraMap, hnegbar, ← hc2x, ← hc2y]
    have h0 : reducePoint_alt R W (0 : W.toAffine.Point) = 0 := rfl
    rw [h0]
    exact (Affine.Point.add_of_Y_eq hx' hy').symm
  · rw [Affine.Point.add_some hxy]
    by_cases hcol : reduceCoord R x₁ = reduceCoord R x₂ ∧
        reduceCoord R y₁ = (reduction R W).toAffine.negY (reduceCoord R x₂) (reduceCoord R y₂)
    ·
      have hℓ := slope_pole R W h₁ h₂ hx₁ hy₁ hx₂ hy₂ hxy hcol.1 hcol.2
      have hℓ0 : valuation K (maximalIdeal R) (W.toAffine.slope x₁ x₂ y₁ y₂) ≠ 0 :=
        (zero_lt_one.trans hℓ).ne'
      have hℓ2 : valuation K (maximalIdeal R) (W.toAffine.slope x₁ x₂ y₁ y₂)
          < valuation K (maximalIdeal R) ((W.toAffine.slope x₁ x₂ y₁ y₂) ^ 2) := by
        rw [map_pow, sq]
        calc valuation K (maximalIdeal R) (W.toAffine.slope x₁ x₂ y₁ y₂)
            = valuation K (maximalIdeal R) (W.toAffine.slope x₁ x₂ y₁ y₂) * 1 :=
              (mul_one _).symm
          _ < valuation K (maximalIdeal R) (W.toAffine.slope x₁ x₂ y₁ y₂)
              * valuation K (maximalIdeal R) (W.toAffine.slope x₁ x₂ y₁ y₂) :=
              mul_lt_mul_of_pos_left hℓ (zero_lt_iff.2 hℓ0)
      have h1lt2 : (1 : Multiplicative ℤ) = 1 := rfl
      have hone : (1 : WithZero (Multiplicative ℤ))
          < valuation K (maximalIdeal R) ((W.toAffine.slope x₁ x₂ y₁ y₂) ^ 2) :=
        hℓ.trans hℓ2
      have hrest : valuation K (maximalIdeal R)
          (W.toAffine.a₁ * W.toAffine.slope x₁ x₂ y₁ y₂ + -W.toAffine.a₂ + -x₁ + -x₂)
          < valuation K (maximalIdeal R) ((W.toAffine.slope x₁ x₂ y₁ y₂) ^ 2) := by
        have t1 : valuation K (maximalIdeal R)
            (W.toAffine.a₁ * W.toAffine.slope x₁ x₂ y₁ y₂)
            < valuation K (maximalIdeal R) ((W.toAffine.slope x₁ x₂ y₁ y₂) ^ 2) := by
          rw [map_mul]
          calc valuation K (maximalIdeal R) W.toAffine.a₁
                * valuation K (maximalIdeal R) (W.toAffine.slope x₁ x₂ y₁ y₂)
              ≤ 1 * valuation K (maximalIdeal R) (W.toAffine.slope x₁ x₂ y₁ y₂) :=
                mul_le_mul_left (valuation_a₁_le_one R W) _
            _ = valuation K (maximalIdeal R) (W.toAffine.slope x₁ x₂ y₁ y₂) := one_mul _
            _ < _ := hℓ2
        have t2 : valuation K (maximalIdeal R) (-W.toAffine.a₂)
            < valuation K (maximalIdeal R) ((W.toAffine.slope x₁ x₂ y₁ y₂) ^ 2) := by
          rw [Valuation.map_neg]
          exact lt_of_le_of_lt (valuation_a₂_le_one R W) hone
        have t3 : valuation K (maximalIdeal R) (-x₁)
            < valuation K (maximalIdeal R) ((W.toAffine.slope x₁ x₂ y₁ y₂) ^ 2) := by
          rw [Valuation.map_neg]
          exact lt_of_le_of_lt hx₁ hone
        have t4 : valuation K (maximalIdeal R) (-x₂)
            < valuation K (maximalIdeal R) ((W.toAffine.slope x₁ x₂ y₁ y₂) ^ 2) := by
          rw [Valuation.map_neg]
          exact lt_of_le_of_lt hx₂ hone
        exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ t1 t2) t3) t4
      have haddXeq : W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)
          = (W.toAffine.slope x₁ x₂ y₁ y₂) ^ 2
            + (W.toAffine.a₁ * W.toAffine.slope x₁ x₂ y₁ y₂ + -W.toAffine.a₂ + -x₁ + -x₂) := by
        simp only [Affine.addX]
        ring
      have haddX : ¬ valuation K (maximalIdeal R)
          (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)) ≤ 1 := by
        rw [not_le, haddXeq, Valuation.map_add_eq_of_lt_left _ hrest]
        exact hone
      rw [hrP, hrQ, Affine.Point.add_of_Y_eq hcol.1 hcol.2]
      exact (reducePoint_some_eq_zero_iff R W _).mpr haddX
    ·
      obtain ⟨hvℓ, hℓbar⟩ := slope_spec R W h₁ h₂ hx₁ hy₁ hx₂ hy₂ hxy hcol
      obtain ⟨r1x, h1x⟩ := exists_algebraMap_eq_of_valuation_le_one R hx₁
      obtain ⟨r1y, h1y⟩ := exists_algebraMap_eq_of_valuation_le_one R hy₁
      obtain ⟨rl, hrl⟩ := exists_algebraMap_eq_of_valuation_le_one R hvℓ
      have hc1x : reduceCoord R x₁ = residue R r1x := by rw [← h1x, reduceCoord_algebraMap]
      have hcl : reduceCoord R (W.toAffine.slope x₁ x₂ y₁ y₂) = residue R rl := by
        rw [← hrl, reduceCoord_algebraMap]
      have hbc : (integralModel R W).map (algebraMap R K) = W :=
        baseChange_integralModel_eq R W
      have haddXK : W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)
          = algebraMap R K ((integralModel R W).toAffine.addX r1x r2x rl) := by
        conv_lhs => rw [← hrl, ← h1x, ← h2x, ← hbc]
        exact Affine.map_addX (algebraMap R K) r1x r2x rl
      have haddYK : W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)
          = algebraMap R K ((integralModel R W).toAffine.addY r1x r2x r1y rl) := by
        conv_lhs => rw [← hrl, ← h1x, ← h2x, ← h1y, ← hbc]
        exact Affine.map_addY (algebraMap R K) r1x r1y r2x rl
      have hvaddX : valuation K (maximalIdeal R)
          (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)) ≤ 1 := by
        rw [haddXK]; exact valuation_le_one _ _
      have hvaddY : valuation K (maximalIdeal R)
          (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) ≤ 1 := by
        rw [haddYK]; exact valuation_le_one _ _
      obtain ⟨h₃', hrS⟩ := reducePoint_some R W (Affine.nonsingular_add h₁ h₂ hxy) hvaddX hvaddY
      rw [hrS, hrP, hrQ, Affine.Point.add_some hcol]
      have hbarX : (reduction R W).toAffine.addX (residue R r1x) (residue R r2x)
            (residue R rl)
          = residue R ((integralModel R W).toAffine.addX r1x r2x rl) :=
        Affine.map_addX (residue R) r1x r2x rl
      have hbarY : (reduction R W).toAffine.addY (residue R r1x) (residue R r2x)
            (residue R r1y) (residue R rl)
          = residue R ((integralModel R W).toAffine.addY r1x r2x r1y rl) :=
        Affine.map_addY (residue R) r1x r1y r2x rl
      have hc1y : reduceCoord R y₁ = residue R r1y := by rw [← h1y, reduceCoord_algebraMap]
      simp only [Affine.Point.some.injEq]
      constructor
      · rw [haddXK, reduceCoord_algebraMap, ← hbarX, ← hc1x, ← hc2x, ← hcl, hℓbar]
      · rw [haddYK, reduceCoord_algebraMap, ← hbarY, ← hc1x, ← hc2x, ← hc1y, ← hcl, hℓbar]

end ReducePointAddPort

end WeierstrassCurve

theorem solution
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [DecidableEq K] [Algebra R K] [IsFractionRing R K]
    [DecidableEq (IsLocalRing.ResidueField R)]
    (W : WeierstrassCurve K) [W.HasGoodReduction R] {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x₁ ≤ 1)
    (hx₂ : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x₂ ≤ 1) :
    WeierstrassCurve.reducePoint_alt R W (.some x₁ y₁ h₁ + .some x₂ y₂ h₂)
      = WeierstrassCurve.reducePoint_alt R W (.some x₁ y₁ h₁)
        + WeierstrassCurve.reducePoint_alt R W (.some x₂ y₂ h₂) :=
  WeierstrassCurve.ReducePointAddPort.reducePoint_add_int_int R W h₁ h₂ hx₁ hx₂
end P2MW.S_WeierstrassCurve_reducePoint_some_add_some_of_le_one
end

-- Theorems/Thm_WeierstrassCurve_reducePoint_some_add_some_of_le_one.lean
section
theorem WeierstrassCurve.reducePoint_some_add_some_of_le_one
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [DecidableEq K] [Algebra R K] [IsFractionRing R K]
    [DecidableEq (IsLocalRing.ResidueField R)]
    (W : WeierstrassCurve K) [W.HasGoodReduction R] {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x₁ ≤ 1)
    (hx₂ : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x₂ ≤ 1) :
    WeierstrassCurve.reducePoint_alt R W (.some x₁ y₁ h₁ + .some x₂ y₂ h₂)
      = WeierstrassCurve.reducePoint_alt R W (.some x₁ y₁ h₁)
        + WeierstrassCurve.reducePoint_alt R W (.some x₂ y₂ h₂) := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_reducePoint_some_add_some_of_le_one.solution
end

#print axioms WeierstrassCurve.reducePoint_some_add_some_of_le_one

-- P2M/Sol/S_WeierstrassCurve_exists_valuation_eq_exp_of_not_le_one.lean
section
namespace P2MW.S_WeierstrassCurve_exists_valuation_eq_exp_of_not_le_one

set_option autoImplicit false

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

namespace PoleDichotomy

theorem valuation_dichotomy (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [W.IsIntegral R] {x y : K} (h : W.toAffine.Equation x y)
    (hx : ¬ valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1) :
    ∃ s : ℕ, 0 < s ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) x
        = WithZero.exp (2 * (s : ℤ)) ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) y
        = WithZero.exp (3 * (s : ℤ)) := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R) with hv

  have key : ∀ z : K, (∃ r : R, algebraMap R K r = z) → v z ≤ 1 := by
    rintro z ⟨r, rfl⟩; exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) r
  have ha1 : v W.toAffine.a₁ ≤ 1 := key _ ⟨_, integralModel_a₁_eq R W⟩
  have ha2 : v W.toAffine.a₂ ≤ 1 := key _ ⟨_, integralModel_a₂_eq R W⟩
  have ha3 : v W.toAffine.a₃ ≤ 1 := key _ ⟨_, integralModel_a₃_eq R W⟩
  have ha4 : v W.toAffine.a₄ ≤ 1 := key _ ⟨_, integralModel_a₄_eq R W⟩
  have ha6 : v W.toAffine.a₆ ≤ 1 := key _ ⟨_, integralModel_a₆_eq R W⟩

  have hpow : ∀ (n : ℕ) (c : ℤ), WithZero.exp c ^ n = WithZero.exp ((n : ℤ) * c) := by
    intro n c
    rw [← WithZero.exp_nsmul, nsmul_eq_mul]

  have hvx1 : 1 < v x := not_le.mp hx
  have hvx0 : v x ≠ 0 := (zero_lt_one.trans hvx1).ne'
  obtain ⟨a, hax⟩ : ∃ a : ℤ, v x = WithZero.exp a := ⟨_, (WithZero.exp_log hvx0).symm⟩
  have ha0 : 0 < a := by
    have h1 : WithZero.exp (0 : ℤ) < WithZero.exp a := by
      rw [WithZero.exp_zero, ← hax]; exact hvx1
    exact WithZero.exp_lt_exp.mp h1

  have hx3 : v (x ^ 3) = WithZero.exp (3 * a) := by
    rw [map_pow, hax, hpow]; norm_num
  have hA2 : v (W.toAffine.a₂ * x ^ 2) ≤ WithZero.exp (2 * a) := by
    calc v (W.toAffine.a₂ * x ^ 2) = v W.toAffine.a₂ * WithZero.exp (2 * a) := by
          rw [map_mul, map_pow, hax, hpow]; norm_num
      _ ≤ 1 * WithZero.exp (2 * a) := mul_le_mul' ha2 le_rfl
      _ = WithZero.exp (2 * a) := one_mul _
  have hA4 : v (W.toAffine.a₄ * x) ≤ WithZero.exp a := by
    calc v (W.toAffine.a₄ * x) = v W.toAffine.a₄ * WithZero.exp a := by rw [map_mul, hax]
      _ ≤ 1 * WithZero.exp a := mul_le_mul' ha4 le_rfl
      _ = WithZero.exp a := one_mul _
  have h1 : v (x ^ 3 + W.toAffine.a₂ * x ^ 2) = WithZero.exp (3 * a) := by
    rw [← hx3]
    exact v.map_add_eq_of_lt_left
      (hx3 ▸ lt_of_le_of_lt hA2 (WithZero.exp_lt_exp.mpr (by omega)))
  have h2 : v (x ^ 3 + W.toAffine.a₂ * x ^ 2 + W.toAffine.a₄ * x) = WithZero.exp (3 * a) := by
    rw [← h1]
    exact v.map_add_eq_of_lt_left
      (h1 ▸ lt_of_le_of_lt hA4 (WithZero.exp_lt_exp.mpr (by omega)))
  have hRHS : v (x ^ 3 + W.toAffine.a₂ * x ^ 2 + W.toAffine.a₄ * x + W.toAffine.a₆)
      = WithZero.exp (3 * a) := by
    rw [← h2]
    refine v.map_add_eq_of_lt_left (h2 ▸ lt_of_le_of_lt ha6 ?_)
    rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by omega)

  rw [Affine.equation_iff] at h
  have hLHS : v (y ^ 2 + W.toAffine.a₁ * x * y + W.toAffine.a₃ * y) = WithZero.exp (3 * a) := by
    rw [h]; exact hRHS

  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, mul_zero, mul_zero, add_zero, add_zero, map_zero] at hLHS
    exact WithZero.exp_ne_zero hLHS.symm
  have hvy0 : v y ≠ 0 := fun h0 => hy0 (v.zero_iff.mp h0)
  obtain ⟨b, hby⟩ : ∃ b : ℤ, v y = WithZero.exp b := ⟨_, (WithZero.exp_log hvy0).symm⟩
  have hy2 : v (y ^ 2) = WithZero.exp (2 * b) := by
    rw [map_pow, hby, hpow]; norm_num
  have hA1 : v (W.toAffine.a₁ * x * y) ≤ WithZero.exp (a + b) := by
    calc v (W.toAffine.a₁ * x * y)
        = v W.toAffine.a₁ * (WithZero.exp a * WithZero.exp b) := by
          rw [map_mul, map_mul, mul_assoc, hax, hby]
      _ ≤ 1 * (WithZero.exp a * WithZero.exp b) := mul_le_mul' ha1 le_rfl
      _ = WithZero.exp (a + b) := by rw [one_mul, ← WithZero.exp_add]
  have hA3 : v (W.toAffine.a₃ * y) ≤ WithZero.exp b := by
    calc v (W.toAffine.a₃ * y) = v W.toAffine.a₃ * WithZero.exp b := by rw [map_mul, hby]
      _ ≤ 1 * WithZero.exp b := mul_le_mul' ha3 le_rfl
      _ = WithZero.exp b := one_mul _

  rcases lt_trichotomy (2 * b) (3 * a) with hlt | heq2 | hgt
  ·
    exfalso
    have ht1 : v (y ^ 2) < WithZero.exp (3 * a) := by
      rw [hy2]; exact WithZero.exp_lt_exp.mpr hlt
    have ht2 : v (W.toAffine.a₁ * x * y) < WithZero.exp (3 * a) :=
      lt_of_le_of_lt hA1 (WithZero.exp_lt_exp.mpr (by omega))
    have ht3 : v (W.toAffine.a₃ * y) < WithZero.exp (3 * a) :=
      lt_of_le_of_lt hA3 (WithZero.exp_lt_exp.mpr (by omega))
    exact (v.map_add_lt (v.map_add_lt ht1 ht2) ht3).ne hLHS
  ·
    refine ⟨(b - a).toNat, by omega, ?_, ?_⟩
    · rw [hax]; congr 1; omega
    · rw [hby]; congr 1; omega
  ·
    exfalso
    have ht2 : v (W.toAffine.a₁ * x * y) < v (y ^ 2) := by
      rw [hy2]; exact lt_of_le_of_lt hA1 (WithZero.exp_lt_exp.mpr (by omega))
    have ht3 : v (W.toAffine.a₃ * y) < v (y ^ 2) := by
      rw [hy2]; exact lt_of_le_of_lt hA3 (WithZero.exp_lt_exp.mpr (by omega))
    rw [add_assoc] at hLHS
    have hdom : v (y ^ 2 + (W.toAffine.a₁ * x * y + W.toAffine.a₃ * y)) = v (y ^ 2) :=
      v.map_add_eq_of_lt_left (v.map_add_lt ht2 ht3)
    rw [hdom, hy2] at hLHS
    exact absurd (WithZero.exp_inj.mp hLHS) (by omega)

end PoleDichotomy

theorem solution
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsIntegral R] {x y : K} (h : W.toAffine.Equation x y)
    (hx : ¬ IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1) :
    ∃ s : ℕ, 0 < s ∧
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x = WithZero.exp (2 * (s : ℤ)) ∧
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) y = WithZero.exp (3 * (s : ℤ)) :=
  PoleDichotomy.valuation_dichotomy R W h hx
end P2MW.S_WeierstrassCurve_exists_valuation_eq_exp_of_not_le_one
end

-- Theorems/Thm_WeierstrassCurve_exists_valuation_eq_exp_of_not_le_one.lean
section
theorem WeierstrassCurve.exists_valuation_eq_exp_of_not_le_one
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsIntegral R] {x y : K} (h : W.toAffine.Equation x y)
    (hx : ¬ IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1) :
    ∃ s : ℕ, 0 < s ∧
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x = WithZero.exp (2 * (s : ℤ)) ∧
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) y = WithZero.exp (3 * (s : ℤ)) := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_exists_valuation_eq_exp_of_not_le_one.solution
end

#print axioms WeierstrassCurve.exists_valuation_eq_exp_of_not_le_one

-- P2M/Sol/S_WeierstrassCurve_reducePoint_some_add_some_of_not_le_one.lean
section
namespace P2MW.S_WeierstrassCurve_reducePoint_some_add_some_of_not_le_one

set_option autoImplicit false

open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
open IsLocalRing hiding maximalIdeal
open scoped WeierstrassCurve.Affine

namespace Deep

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

variable (R) (W : WeierstrassCurve K)

theorem exists_algebraMap_eq_of_valuation_le_one {x : K}
    (hx : valuation K (maximalIdeal R) x ≤ 1) : ∃ r : R, algebraMap R K r = x :=
  exists_lift_of_le_one hx

theorem valuation_dichotomy [W.IsIntegral R] {x y : K} (h : W.toAffine.Equation x y)
    (hx : ¬ valuation K (maximalIdeal R) x ≤ 1) :
    ∃ s : ℕ, 0 < s ∧
      valuation K (maximalIdeal R) x = WithZero.exp (2 * (s : ℤ)) ∧
      valuation K (maximalIdeal R) y = WithZero.exp (3 * (s : ℤ)) :=
  WeierstrassCurve.exists_valuation_eq_exp_of_not_le_one R W h hx

variable [W.HasGoodReduction R]

private theorem _root_.Deep.reducePoint_some {x y : K} (h : W.toAffine.Nonsingular x y)
    (hx : valuation K (maximalIdeal R) x ≤ 1) (hy : valuation K (maximalIdeal R) y ≤ 1) :
    ∃ h', reducePoint_alt R W (.some x y h) = .some (reduceCoord R x) (reduceCoord R y) h' :=
  WeierstrassCurve.reducePoint_some R W h hx hy

p2m_export "Deep" "reducePoint_some"

theorem valuation_y_le_one {x y : K} (hE : W.toAffine.Equation x y)
    (hx : valuation K (maximalIdeal R) x ≤ 1) :
    valuation K (maximalIdeal R) y ≤ 1 :=
  WeierstrassCurve.valuation_le_one_of_equation R W hE hx

theorem reduceCoord_algebraMap (r : R) :
    reduceCoord R (algebraMap R K r) = residue R r := by
  have hex : ∃ r' : R, algebraMap R K r' = algebraMap R K r := ⟨r, rfl⟩
  rw [reduceCoord, dif_pos hex]
  exact congrArg _ (IsFractionRing.injective R K hex.choose_spec)

theorem reduceCoord_eq_zero_iff_lt {x : K}
    (hx : valuation K (maximalIdeal R) x ≤ 1) :
    reduceCoord R x = 0 ↔ valuation K (maximalIdeal R) x < 1 := by
  obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_valuation_le_one R hx
  rw [← hr, reduceCoord_algebraMap, residue_eq_zero_iff]
  exact (valuation_lt_one_iff_mem (K := K) (maximalIdeal R) r).symm

theorem reduction_a₁ : (reduction R W).a₁ = residue R (integralModel R W).a₁ := by
  simp only [reduction, map_a₁]

theorem reduction_a₂ : (reduction R W).a₂ = residue R (integralModel R W).a₂ := by
  simp only [reduction, map_a₂]

theorem reduction_a₃ : (reduction R W).a₃ = residue R (integralModel R W).a₃ := by
  simp only [reduction, map_a₃]

theorem reduction_a₄ : (reduction R W).a₄ = residue R (integralModel R W).a₄ := by
  simp only [reduction, map_a₄]

theorem reduction_a₆ : (reduction R W).a₆ = residue R (integralModel R W).a₆ := by
  simp only [reduction, map_a₆]

theorem equation_lift {x y : K} (h : W.toAffine.Equation x y) {rx ry : R}
    (hrx : algebraMap R K rx = x) (hry : algebraMap R K ry = y) :
    (integralModel R W).toAffine.Equation rx ry := by
  have heqK : ((integralModel R W).map (algebraMap R K)).toAffine.Equation
      (algebraMap R K rx) (algebraMap R K ry) := by
    have hbc : (integralModel R W).map (algebraMap R K) = W := baseChange_integralModel_eq R W
    rw [hbc, hrx, hry]
    exact h
  exact (Affine.map_equation _ (IsFractionRing.injective R K) _ _).mp heqK

theorem reduced_nonsingular {rx ry : R} (h : (integralModel R W).toAffine.Equation rx ry) :
    (reduction R W).toAffine.Nonsingular (residue R rx) (residue R ry) := by
  haveI hell : (reduction R W).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).mp ‹W.HasGoodReduction R›
  have heqk : (reduction R W).toAffine.Equation (residue R rx) (residue R ry) :=
    h.map (residue R)
  exact Affine.equation_iff_nonsingular.mp heqk

theorem slope_identity {x₁ y₁ x₂ y₂ : K} (h₁ : W.toAffine.Equation x₁ y₁)
    (h₂ : W.toAffine.Equation x₂ y₂) :
    (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x₁ + W.a₃)
      = (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂) := by
  rw [Affine.equation_iff] at h₁ h₂
  linear_combination h₁ - h₂

theorem valuation_a₁_le_one : valuation K (maximalIdeal R) W.a₁ ≤ 1 := by
  rw [← integralModel_a₁_eq R W]; exact valuation_le_one (maximalIdeal R) _

theorem valuation_a₂_le_one : valuation K (maximalIdeal R) W.a₂ ≤ 1 := by
  rw [← integralModel_a₂_eq R W]; exact valuation_le_one (maximalIdeal R) _

theorem valuation_a₃_le_one : valuation K (maximalIdeal R) W.a₃ ≤ 1 := by
  rw [← integralModel_a₃_eq R W]; exact valuation_le_one (maximalIdeal R) _

theorem valuation_a₄_le_one : valuation K (maximalIdeal R) W.a₄ ≤ 1 := by
  rw [← integralModel_a₄_eq R W]; exact valuation_le_one (maximalIdeal R) _

theorem valuation_a₆_le_one : valuation K (maximalIdeal R) W.a₆ ≤ 1 := by
  rw [← integralModel_a₆_eq R W]; exact valuation_le_one (maximalIdeal R) _

theorem le_exp_sub {a b : ℤ} {A : WithZero (Multiplicative ℤ)}
    (h : WithZero.exp a * A ≤ WithZero.exp b) : A ≤ WithZero.exp (b - a) := by
  have h2 := mul_le_mul_right h (WithZero.exp (-a))
  rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul,
    ← WithZero.exp_add] at h2
  rw [show (b - a : ℤ) = -a + b by omega]
  exact h2

theorem reducePoint_add_int_pole [DecidableEq K] [DecidableEq (ResidueField R)]
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : valuation K (maximalIdeal R) x₁ ≤ 1) (hx₂ : ¬ valuation K (maximalIdeal R) x₂ ≤ 1) :
    reducePoint_alt R W (.some x₁ y₁ h₁ + .some x₂ y₂ h₂)
      = reducePoint_alt R W (.some x₁ y₁ h₁) := by
  obtain ⟨s, hs, hvx₂, hvy₂⟩ := valuation_dichotomy R W h₂.1 hx₂
  have hy₁ : valuation K (maximalIdeal R) y₁ ≤ 1 := valuation_y_le_one R W h₁.1 hx₁
  have hxne : x₁ ≠ x₂ := fun h => hx₂ (h ▸ hx₁)
  have hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := fun hc => hxne hc.1
  rw [Affine.Point.add_some hxy]

  have h1lt2s : (1 : WithZero (Multiplicative ℤ)) < WithZero.exp (2 * (s : ℤ)) := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have h1lt3s : (1 : WithZero (Multiplicative ℤ)) < WithZero.exp (3 * (s : ℤ)) := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hnegs1 : WithZero.exp (-(s : ℤ)) < 1 := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)

  have hvdx : valuation K (maximalIdeal R) (x₁ - x₂) = WithZero.exp (2 * (s : ℤ)) := by
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_right _
      (by rw [Valuation.map_neg, hvx₂]; exact lt_of_le_of_lt hx₁ h1lt2s),
      Valuation.map_neg, hvx₂]
  have hvdy : valuation K (maximalIdeal R) (y₁ - y₂) = WithZero.exp (3 * (s : ℤ)) := by
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_right _
      (by rw [Valuation.map_neg, hvy₂]; exact lt_of_le_of_lt hy₁ h1lt3s),
      Valuation.map_neg, hvy₂]
  have hpow2 : valuation K (maximalIdeal R) ((x₁ - x₂) ^ 2)
      = WithZero.exp (4 * (s : ℤ)) := by
    rw [map_pow, hvdx, ← WithZero.exp_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  have hpow3 : valuation K (maximalIdeal R) ((x₁ - x₂) ^ 3)
      = WithZero.exp (6 * (s : ℤ)) := by
    rw [map_pow, hvdx, ← WithZero.exp_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    ring

  have hℓx : W.toAffine.slope x₁ x₂ y₁ y₂ * (x₁ - x₂) = y₁ - y₂ := by
    rw [Affine.slope_of_X_ne hxne, div_mul_cancel₀ _ (sub_ne_zero.mpr hxne)]

  have e₁ := h₁.1
  have e₂ := h₂.1
  rw [Affine.equation_iff] at e₁ e₂

  obtain ⟨r1x, h1x⟩ := exists_algebraMap_eq_of_valuation_le_one R hx₁
  obtain ⟨r1y, h1y⟩ := exists_algebraMap_eq_of_valuation_le_one R hy₁
  have hAK : -x₁ ^ 3 + W.toAffine.a₄ * x₁ + 2 * W.toAffine.a₆ + -(W.toAffine.a₃ * y₁)
      = algebraMap R K (-r1x ^ 3 + (integralModel R W).a₄ * r1x
          + 2 * (integralModel R W).a₆ + -((integralModel R W).a₃ * r1y)) := by
    simp only [map_add, map_neg, map_mul, map_pow, map_ofNat, h1x, h1y,
      integralModel_a₃_eq, integralModel_a₄_eq, integralModel_a₆_eq]
  have hvA : valuation K (maximalIdeal R)
      (-x₁ ^ 3 + W.toAffine.a₄ * x₁ + 2 * W.toAffine.a₆ + -(W.toAffine.a₃ * y₁)) ≤ 1 := by
    rw [hAK]; exact valuation_le_one _ _
  have hnK : 3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁
      = algebraMap R K (3 * r1x ^ 2 + 2 * (integralModel R W).a₂ * r1x
          + (integralModel R W).a₄ - (integralModel R W).a₁ * r1y) := by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, h1x, h1y,
      integralModel_a₁_eq, integralModel_a₂_eq, integralModel_a₄_eq]
  have hvn : valuation K (maximalIdeal R)
      (3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁) ≤ 1 := by
    rw [hnK]; exact valuation_le_one _ _
  have hdK : 2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃
      = algebraMap R K (2 * r1y + (integralModel R W).a₁ * r1x
          + (integralModel R W).a₃) := by
    simp only [map_add, map_mul, map_ofNat, h1x, h1y,
      integralModel_a₁_eq, integralModel_a₃_eq]
  have hvd : valuation K (maximalIdeal R)
      (2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃) ≤ 1 := by
    rw [hdK]; exact valuation_le_one _ _

  have hM : (x₁ - x₂) ^ 2
        * (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁)
      = (-x₁ ^ 3 + W.toAffine.a₄ * x₁ + 2 * W.toAffine.a₆ + -(W.toAffine.a₃ * y₁))
        + (3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁) * x₂
        + -((2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃) * y₂) := by
    have hexp : (x₁ - x₂) ^ 2
          * (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁)
        = (W.toAffine.slope x₁ x₂ y₁ y₂ * (x₁ - x₂)) ^ 2
          + W.toAffine.a₁ * (W.toAffine.slope x₁ x₂ y₁ y₂ * (x₁ - x₂)) * (x₁ - x₂)
          - (W.toAffine.a₂ + 2 * x₁ + x₂) * (x₁ - x₂) ^ 2 := by
      simp only [Affine.addX]
      ring
    rw [hexp, hℓx]
    linear_combination e₁ + e₂

  have hvM : valuation K (maximalIdeal R)
      ((-x₁ ^ 3 + W.toAffine.a₄ * x₁ + 2 * W.toAffine.a₆ + -(W.toAffine.a₃ * y₁))
        + (3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁) * x₂
        + -((2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃) * y₂))
      ≤ WithZero.exp (3 * (s : ℤ)) := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
    · exact le_trans hvA (le_of_lt h1lt3s)
    · rw [map_mul]
      calc valuation K (maximalIdeal R)
            (3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁)
            * valuation K (maximalIdeal R) x₂
          ≤ 1 * WithZero.exp (2 * (s : ℤ)) := mul_le_mul' hvn (le_of_eq hvx₂)
        _ = WithZero.exp (2 * (s : ℤ)) := one_mul _
        _ ≤ WithZero.exp (3 * (s : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
    · rw [Valuation.map_neg, map_mul]
      calc valuation K (maximalIdeal R) (2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃)
            * valuation K (maximalIdeal R) y₂
          ≤ 1 * WithZero.exp (3 * (s : ℤ)) := mul_le_mul' hvd (le_of_eq hvy₂)
        _ = WithZero.exp (3 * (s : ℤ)) := one_mul _

  have hv31 : valuation K (maximalIdeal R)
      (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁)
      ≤ WithZero.exp (-(s : ℤ)) := by
    have h0 : WithZero.exp (4 * (s : ℤ))
        * valuation K (maximalIdeal R)
            (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁)
        ≤ WithZero.exp (3 * (s : ℤ)) := by
      rw [← hpow2, ← map_mul, hM]
      exact hvM
    have h1 := le_exp_sub h0
    rw [show (3 * (s : ℤ) - 4 * (s : ℤ)) = -(s : ℤ) by omega] at h1
    exact h1
  have hvx₃ : valuation K (maximalIdeal R)
      (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)) ≤ 1 := by
    rw [← sub_add_cancel (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)) x₁]
    exact Valuation.map_add_le _ (le_trans hv31 (le_of_lt hnegs1)) hx₁

  have hM₂ : (x₁ - x₂) ^ 3
        * (W.toAffine.slope x₁ x₂ y₁ y₂
            * (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁)
          + (2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃))
      = (-x₁ ^ 3 + W.toAffine.a₄ * x₁ + 2 * W.toAffine.a₆ + -(W.toAffine.a₃ * y₁))
          * (y₁ - y₂)
        + (3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁)
          * (x₂ * (y₁ - y₂))
        + -((2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃) * (y₁ * y₂))
        + (2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃)
          * (W.toAffine.a₂ * x₂ ^ 2 + W.toAffine.a₄ * x₂ + W.toAffine.a₆
            + -(W.toAffine.a₁ * (x₂ * y₂)) + -(W.toAffine.a₃ * y₂))
        + (2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃)
          * (x₁ ^ 3 + -(3 * (x₁ ^ 2 * x₂)) + 3 * (x₁ * x₂ ^ 2)) := by
    have h0 : (x₁ - x₂) ^ 3
          * (W.toAffine.slope x₁ x₂ y₁ y₂
              * (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁)
            + (2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃))
        = (W.toAffine.slope x₁ x₂ y₁ y₂ * (x₁ - x₂))
            * ((x₁ - x₂) ^ 2
              * (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁))
          + (2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃) * (x₁ - x₂) ^ 3 := by
      ring
    rw [h0, hℓx, hM]
    linear_combination (2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃) * e₂

  have hvM₂ : valuation K (maximalIdeal R)
      ((-x₁ ^ 3 + W.toAffine.a₄ * x₁ + 2 * W.toAffine.a₆ + -(W.toAffine.a₃ * y₁))
          * (y₁ - y₂)
        + (3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁)
          * (x₂ * (y₁ - y₂))
        + -((2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃) * (y₁ * y₂))
        + (2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃)
          * (W.toAffine.a₂ * x₂ ^ 2 + W.toAffine.a₄ * x₂ + W.toAffine.a₆
            + -(W.toAffine.a₁ * (x₂ * y₂)) + -(W.toAffine.a₃ * y₂))
        + (2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃)
          * (x₁ ^ 3 + -(3 * (x₁ ^ 2 * x₂)) + 3 * (x₁ * x₂ ^ 2)))
      ≤ WithZero.exp (5 * (s : ℤ)) := by
    have hx₂2 : valuation K (maximalIdeal R) (x₂ ^ 2)
        = WithZero.exp (4 * (s : ℤ)) := by
      rw [map_pow, hvx₂, ← WithZero.exp_nsmul, nsmul_eq_mul]
      congr 1
      push_cast
      ring
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_add_le _ ?_ ?_) ?_) ?_) ?_
    ·
      rw [map_mul]
      calc valuation K (maximalIdeal R)
            (-x₁ ^ 3 + W.toAffine.a₄ * x₁ + 2 * W.toAffine.a₆ + -(W.toAffine.a₃ * y₁))
            * valuation K (maximalIdeal R) (y₁ - y₂)
          ≤ 1 * WithZero.exp (3 * (s : ℤ)) := mul_le_mul' hvA (le_of_eq hvdy)
        _ = WithZero.exp (3 * (s : ℤ)) := one_mul _
        _ ≤ WithZero.exp (5 * (s : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
    ·
      rw [map_mul, map_mul]
      calc valuation K (maximalIdeal R)
            (3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁)
            * (valuation K (maximalIdeal R) x₂ * valuation K (maximalIdeal R) (y₁ - y₂))
          ≤ 1 * (WithZero.exp (2 * (s : ℤ)) * WithZero.exp (3 * (s : ℤ))) :=
            mul_le_mul' hvn (mul_le_mul' (le_of_eq hvx₂) (le_of_eq hvdy))
        _ = WithZero.exp (5 * (s : ℤ)) := by
            rw [one_mul, ← WithZero.exp_add]
            congr 1
            ring
    ·
      rw [Valuation.map_neg, map_mul, map_mul]
      calc valuation K (maximalIdeal R) (2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃)
            * (valuation K (maximalIdeal R) y₁ * valuation K (maximalIdeal R) y₂)
          ≤ 1 * (1 * WithZero.exp (3 * (s : ℤ))) :=
            mul_le_mul' hvd (mul_le_mul' hy₁ (le_of_eq hvy₂))
        _ = WithZero.exp (3 * (s : ℤ)) := by rw [one_mul, one_mul]
        _ ≤ WithZero.exp (5 * (s : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
    ·
      rw [map_mul]
      have hinner : valuation K (maximalIdeal R)
          (W.toAffine.a₂ * x₂ ^ 2 + W.toAffine.a₄ * x₂ + W.toAffine.a₆
            + -(W.toAffine.a₁ * (x₂ * y₂)) + -(W.toAffine.a₃ * y₂))
          ≤ WithZero.exp (5 * (s : ℤ)) := by
        refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
          (Valuation.map_add_le _ ?_ ?_) ?_) ?_) ?_
        · rw [map_mul]
          calc valuation K (maximalIdeal R) W.toAffine.a₂
                * valuation K (maximalIdeal R) (x₂ ^ 2)
              ≤ 1 * WithZero.exp (4 * (s : ℤ)) :=
                mul_le_mul' (valuation_a₂_le_one R W) (le_of_eq hx₂2)
            _ = WithZero.exp (4 * (s : ℤ)) := one_mul _
            _ ≤ WithZero.exp (5 * (s : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
        · rw [map_mul]
          calc valuation K (maximalIdeal R) W.toAffine.a₄
                * valuation K (maximalIdeal R) x₂
              ≤ 1 * WithZero.exp (2 * (s : ℤ)) :=
                mul_le_mul' (valuation_a₄_le_one R W) (le_of_eq hvx₂)
            _ = WithZero.exp (2 * (s : ℤ)) := one_mul _
            _ ≤ WithZero.exp (5 * (s : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
        · exact le_trans (valuation_a₆_le_one R W)
            (le_of_lt (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)))
        · rw [Valuation.map_neg, map_mul, map_mul]
          calc valuation K (maximalIdeal R) W.toAffine.a₁
                * (valuation K (maximalIdeal R) x₂ * valuation K (maximalIdeal R) y₂)
              ≤ 1 * (WithZero.exp (2 * (s : ℤ)) * WithZero.exp (3 * (s : ℤ))) :=
                mul_le_mul' (valuation_a₁_le_one R W)
                  (mul_le_mul' (le_of_eq hvx₂) (le_of_eq hvy₂))
            _ = WithZero.exp (5 * (s : ℤ)) := by
                rw [one_mul, ← WithZero.exp_add]
                congr 1
                ring
        · rw [Valuation.map_neg, map_mul]
          calc valuation K (maximalIdeal R) W.toAffine.a₃
                * valuation K (maximalIdeal R) y₂
              ≤ 1 * WithZero.exp (3 * (s : ℤ)) :=
                mul_le_mul' (valuation_a₃_le_one R W) (le_of_eq hvy₂)
            _ = WithZero.exp (3 * (s : ℤ)) := one_mul _
            _ ≤ WithZero.exp (5 * (s : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
      calc valuation K (maximalIdeal R) (2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃)
            * valuation K (maximalIdeal R)
              (W.toAffine.a₂ * x₂ ^ 2 + W.toAffine.a₄ * x₂ + W.toAffine.a₆
                + -(W.toAffine.a₁ * (x₂ * y₂)) + -(W.toAffine.a₃ * y₂))
          ≤ 1 * WithZero.exp (5 * (s : ℤ)) := mul_le_mul' hvd hinner
        _ = WithZero.exp (5 * (s : ℤ)) := one_mul _
    ·
      rw [map_mul]
      have hinner : valuation K (maximalIdeal R)
          (x₁ ^ 3 + -(3 * (x₁ ^ 2 * x₂)) + 3 * (x₁ * x₂ ^ 2))
          ≤ WithZero.exp (4 * (s : ℤ)) := by
        have h3le : valuation K (maximalIdeal R) (3 : K) ≤ 1 := by
          rw [show ((3 : K)) = algebraMap R K 3 from (map_ofNat _ 3).symm]
          exact valuation_le_one _ _
        have hx₂2 : valuation K (maximalIdeal R) (x₂ ^ 2)
            = WithZero.exp (4 * (s : ℤ)) := by
          rw [map_pow, hvx₂, ← WithZero.exp_nsmul, nsmul_eq_mul]
          congr 1
          push_cast
          ring
        refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
        · rw [map_pow]
          exact le_trans (pow_le_one' hx₁ 3)
            (le_of_lt (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)))
        · rw [Valuation.map_neg, map_mul, map_mul, map_pow]
          calc valuation K (maximalIdeal R) (3 : K)
                * (valuation K (maximalIdeal R) x₁ ^ 2 * valuation K (maximalIdeal R) x₂)
              ≤ 1 * (1 * WithZero.exp (2 * (s : ℤ))) :=
                mul_le_mul' h3le (mul_le_mul' (pow_le_one' hx₁ 2) (le_of_eq hvx₂))
            _ = WithZero.exp (2 * (s : ℤ)) := by rw [one_mul, one_mul]
            _ ≤ WithZero.exp (4 * (s : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
        · rw [map_mul, map_mul]
          calc valuation K (maximalIdeal R) (3 : K)
                * (valuation K (maximalIdeal R) x₁ * valuation K (maximalIdeal R) (x₂ ^ 2))
              ≤ 1 * (1 * WithZero.exp (4 * (s : ℤ))) :=
                mul_le_mul' h3le (mul_le_mul' hx₁ (le_of_eq hx₂2))
            _ = WithZero.exp (4 * (s : ℤ)) := by rw [one_mul, one_mul]
      calc valuation K (maximalIdeal R) (2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃)
            * valuation K (maximalIdeal R)
              (x₁ ^ 3 + -(3 * (x₁ ^ 2 * x₂)) + 3 * (x₁ * x₂ ^ 2))
          ≤ 1 * WithZero.exp (4 * (s : ℤ)) := mul_le_mul' hvd hinner
        _ = WithZero.exp (4 * (s : ℤ)) := one_mul _
        _ ≤ WithZero.exp (5 * (s : ℤ)) := WithZero.exp_le_exp.mpr (by omega)

  have hvly : valuation K (maximalIdeal R)
      (W.toAffine.slope x₁ x₂ y₁ y₂
          * (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁)
        + (2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃))
      ≤ WithZero.exp (-(s : ℤ)) := by
    have h0 : WithZero.exp (6 * (s : ℤ))
        * valuation K (maximalIdeal R)
            (W.toAffine.slope x₁ x₂ y₁ y₂
                * (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁)
              + (2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃))
        ≤ WithZero.exp (5 * (s : ℤ)) := by
      rw [← hpow3, ← map_mul, hM₂]
      exact hvM₂
    have h1 := le_exp_sub h0
    rw [show (5 * (s : ℤ) - 6 * (s : ℤ)) = -(s : ℤ) by omega] at h1
    exact h1

  have hy₃eq : W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) - y₁
      = -(W.toAffine.slope x₁ x₂ y₁ y₂
            * (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁)
          + (2 * y₁ + W.toAffine.a₁ * x₁ + W.toAffine.a₃))
        + -(W.toAffine.a₁
            * (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁)) := by
    simp only [Affine.addY, Affine.negAddY, Affine.negY]
    ring
  have hvy₃1 : valuation K (maximalIdeal R)
      (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) - y₁)
      ≤ WithZero.exp (-(s : ℤ)) := by
    rw [hy₃eq]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [Valuation.map_neg]
      exact hvly
    · rw [Valuation.map_neg, map_mul]
      calc valuation K (maximalIdeal R) W.toAffine.a₁
            * valuation K (maximalIdeal R)
                (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁)
          ≤ 1 * WithZero.exp (-(s : ℤ)) := mul_le_mul' (valuation_a₁_le_one R W) hv31
        _ = WithZero.exp (-(s : ℤ)) := one_mul _
  have hvy₃ : valuation K (maximalIdeal R)
      (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) ≤ 1 := by
    rw [← sub_add_cancel (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) y₁]
    exact Valuation.map_add_le _ (le_trans hvy₃1 (le_of_lt hnegs1)) hy₁

  obtain ⟨h₃', hrS⟩ := reducePoint_some R W (Affine.nonsingular_add h₁ h₂ hxy) hvx₃ hvy₃
  obtain ⟨h₁', hrP⟩ := reducePoint_some R W h₁ hx₁ hy₁
  rw [hrS, hrP]
  obtain ⟨r3x, h3x⟩ := exists_algebraMap_eq_of_valuation_le_one R hvx₃
  obtain ⟨r3y, h3y⟩ := exists_algebraMap_eq_of_valuation_le_one R hvy₃
  simp only [Affine.Point.some.injEq]
  constructor
  · have hsubK : W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁
        = algebraMap R K (r3x - r1x) := by
      simp only [map_sub, h3x, h1x]
    have hsub_le : valuation K (maximalIdeal R)
        (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁) ≤ 1 := by
      rw [hsubK]; exact valuation_le_one _ _
    have h0 : reduceCoord R
        (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁) = 0 :=
      (reduceCoord_eq_zero_iff_lt R hsub_le).mpr (lt_of_le_of_lt hv31 hnegs1)
    rw [hsubK, reduceCoord_algebraMap, map_sub, sub_eq_zero] at h0
    rw [← h3x, ← h1x, reduceCoord_algebraMap, reduceCoord_algebraMap]
    exact h0
  · have hsubK : W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) - y₁
        = algebraMap R K (r3y - r1y) := by
      simp only [map_sub, h3y, h1y]
    have hsub_le : valuation K (maximalIdeal R)
        (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) - y₁) ≤ 1 := by
      rw [hsubK]; exact valuation_le_one _ _
    have h0 : reduceCoord R
        (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) - y₁) = 0 :=
      (reduceCoord_eq_zero_iff_lt R hsub_le).mpr (lt_of_le_of_lt hvy₃1 hnegs1)
    rw [hsubK, reduceCoord_algebraMap, map_sub, sub_eq_zero] at h0
    rw [← h3y, ← h1y, reduceCoord_algebraMap, reduceCoord_algebraMap]
    exact h0

end Deep

theorem solution
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [DecidableEq K] [Algebra R K] [IsFractionRing R K]
    [DecidableEq (IsLocalRing.ResidueField R)]
    (W : WeierstrassCurve K) [W.HasGoodReduction R] {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x₁ ≤ 1)
    (hx₂ : ¬ IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x₂ ≤ 1) :
    WeierstrassCurve.reducePoint_alt R W (.some x₁ y₁ h₁ + .some x₂ y₂ h₂)
      = WeierstrassCurve.reducePoint_alt R W (.some x₁ y₁ h₁) :=
  Deep.reducePoint_add_int_pole R W h₁ h₂ hx₁ hx₂
end P2MW.S_WeierstrassCurve_reducePoint_some_add_some_of_not_le_one
end

-- Theorems/Thm_WeierstrassCurve_reducePoint_some_add_some_of_not_le_one.lean
section
theorem WeierstrassCurve.reducePoint_some_add_some_of_not_le_one
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [DecidableEq K] [Algebra R K] [IsFractionRing R K]
    [DecidableEq (IsLocalRing.ResidueField R)]
    (W : WeierstrassCurve K) [W.HasGoodReduction R] {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x₁ ≤ 1)
    (hx₂ : ¬ IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) x₂ ≤ 1) :
    WeierstrassCurve.reducePoint_alt R W (.some x₁ y₁ h₁ + .some x₂ y₂ h₂)
      = WeierstrassCurve.reducePoint_alt R W (.some x₁ y₁ h₁) := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_reducePoint_some_add_some_of_not_le_one.solution
end

#print axioms WeierstrassCurve.reducePoint_some_add_some_of_not_le_one

-- P2M/Sol/S_WeierstrassCurve_reducePoint_add.lean
section
namespace P2MW.S_WeierstrassCurve_reducePoint_add

set_option autoImplicit false

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

theorem solution
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [DecidableEq K] [Algebra R K] [IsFractionRing R K]
    [DecidableEq (IsLocalRing.ResidueField R)]
    (W : WeierstrassCurve K) [W.HasGoodReduction R] (P Q : W.toAffine.Point) :
    WeierstrassCurve.reducePoint_alt R W (P + Q)
      = WeierstrassCurve.reducePoint_alt R W P + WeierstrassCurve.reducePoint_alt R W Q := by
  cases P with
  | zero =>
    show reducePoint_alt R W (0 + Q) = reducePoint_alt R W 0 + reducePoint_alt R W Q
    rw [zero_add, show reducePoint_alt R W (0 : W.toAffine.Point) = 0 from rfl, zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      show reducePoint_alt R W (_ + 0) = _ + reducePoint_alt R W 0
      rw [add_zero, show reducePoint_alt R W (0 : W.toAffine.Point) = 0 from rfl, add_zero]
    | some x₂ y₂ h₂ =>
      by_cases hx₁ : valuation K (IsDiscreteValuationRing.maximalIdeal R) x₁ ≤ 1
      · by_cases hx₂ : valuation K (IsDiscreteValuationRing.maximalIdeal R) x₂ ≤ 1
        · exact WeierstrassCurve.reducePoint_some_add_some_of_le_one R W h₁ h₂ hx₁ hx₂
        ·
          rw [WeierstrassCurve.reducePoint_some_add_some_of_not_le_one R W h₁ h₂ hx₁ hx₂,
            (WeierstrassCurve.reducePoint_some_eq_zero_iff R W h₂).mpr hx₂,
            show (Affine.Point.zero : (reduction R W).toAffine.Point) = 0 from rfl,
            add_zero]
      · by_cases hx₂ : valuation K (IsDiscreteValuationRing.maximalIdeal R) x₂ ≤ 1
        ·
          rw [show Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂
              = Affine.Point.some x₂ y₂ h₂ + Affine.Point.some x₁ y₁ h₁ from add_comm _ _,
            WeierstrassCurve.reducePoint_some_add_some_of_not_le_one R W h₂ h₁ hx₂ hx₁,
            (WeierstrassCurve.reducePoint_some_eq_zero_iff R W h₁).mpr hx₁,
            show (Affine.Point.zero : (reduction R W).toAffine.Point) = 0 from rfl,
            zero_add]
        ·
          rw [(WeierstrassCurve.reducePoint_some_eq_zero_iff R W h₁).mpr hx₁,
            (WeierstrassCurve.reducePoint_some_eq_zero_iff R W h₂).mpr hx₂,
            show (Affine.Point.zero + Affine.Point.zero
              : (reduction R W).toAffine.Point) = Affine.Point.zero from rfl]
          rcases hS : Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂
            with _ | ⟨x₃, y₃, h₃⟩
          · rfl
          · rw [WeierstrassCurve.reducePoint_some_eq_zero_iff R W h₃]
            intro hx₃
            have hy₃ : valuation K (IsDiscreteValuationRing.maximalIdeal R) y₃ ≤ 1 :=
              WeierstrassCurve.valuation_le_one_of_equation R W h₃.1 hx₃
            rcases hQ' : -(Affine.Point.some x₁ y₁ h₁) with _ | ⟨xn, yn, hn⟩
            · exact Affine.Point.some_ne_zero h₁ (neg_eq_zero.mp hQ')
            · have hQeq : Affine.Point.some x₂ y₂ h₂
                  = Affine.Point.some x₃ y₃ h₃ + Affine.Point.some xn yn hn := by
                rw [← hQ', ← hS]
                abel
              rw [Affine.Point.neg_some] at hQ'
              simp only [Affine.Point.some.injEq] at hQ'
              have hpole_n : ¬ valuation K (IsDiscreteValuationRing.maximalIdeal R) xn ≤ 1 := by
                rw [← hQ'.1]
                exact hx₁
              have h0 := congrArg (reducePoint_alt R W) hQeq
              rw [WeierstrassCurve.reducePoint_some_add_some_of_not_le_one R W h₃ hn hx₃ hpole_n] at h0
              obtain ⟨h₃'', hrS⟩ := WeierstrassCurve.reducePoint_some R W h₃ hx₃ hy₃
              rw [hrS, (WeierstrassCurve.reducePoint_some_eq_zero_iff R W h₂).mpr hx₂] at h0
              exact Affine.Point.some_ne_zero h₃'' h0.symm
end P2MW.S_WeierstrassCurve_reducePoint_add
end

-- Theorems/Thm_WeierstrassCurve_reducePoint_add.lean
section
theorem WeierstrassCurve.reducePoint_add
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [DecidableEq K] [Algebra R K] [IsFractionRing R K]
    [DecidableEq (IsLocalRing.ResidueField R)]
    (W : WeierstrassCurve K) [W.HasGoodReduction R] (P Q : W.toAffine.Point) :
    WeierstrassCurve.reducePoint_alt R W (P + Q)
      = WeierstrassCurve.reducePoint_alt R W P + WeierstrassCurve.reducePoint_alt R W Q := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_reducePoint_add.solution
end

#print axioms WeierstrassCurve.reducePoint_add

-- P2M/Sol/S_WeierstrassCurve_eq_zero_of_smul_eq_zero_of_reducePoint_eq_zero.lean
section
namespace P2MW.S_WeierstrassCurve_eq_zero_of_smul_eq_zero_of_reducePoint_eq_zero

set_option autoImplicit false

p2m_open "WeierstrassCurve~evalEval_ψ_sq IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum"
open Polynomial
open scoped Polynomial.Bivariate

namespace TorsionInjectivity

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem valuation_eval_of_pole {f : Polynomial K} {x : K}
    (hc : ∀ i, valuation K (IsDiscreteValuationRing.maximalIdeal R) (f.coeff i) ≤ 1)
    (hl : valuation K (IsDiscreteValuationRing.maximalIdeal R) f.leadingCoeff = 1)
    (hx : 1 < valuation K (IsDiscreteValuationRing.maximalIdeal R) x) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (f.eval x)
      = valuation K (IsDiscreteValuationRing.maximalIdeal R) x ^ f.natDegree := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R) with hv
  have hx0 : v x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hl' : v (f.coeff f.natDegree) = 1 := hl
  have htop : v (f.coeff f.natDegree * x ^ f.natDegree) = v x ^ f.natDegree := by
    rw [map_mul, map_pow, hl', one_mul]
  have hlower : v (∑ i ∈ Finset.range f.natDegree, f.coeff i * x ^ i)
      < v x ^ f.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ hx0) ?_
    intro i hi
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow]
    calc v (f.coeff i) * v x ^ i ≤ 1 * v x ^ i := mul_le_mul' (hc i) le_rfl
      _ = v x ^ i := one_mul _
      _ < v x ^ f.natDegree := pow_lt_pow_right₀ hx hi
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ,
    Valuation.map_add_eq_of_lt_right _ (htop ▸ hlower), htop]

theorem valuation_coeff_ΨSq_le_one (W : WeierstrassCurve K) [W.IsIntegral R] (n : ℤ) (i : ℕ) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) ((W.ΨSq n).coeff i) ≤ 1 := by
  have h : W.ΨSq n = ((integralModel R W).ΨSq n).map (algebraMap R K) := by
    conv_lhs => rw [← baseChange_integralModel_eq R W]
    exact map_ΨSq (integralModel R W) (algebraMap R K) n
  rw [h, Polynomial.coeff_map]
  exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) _

theorem valuation_natCast_eq_one {n : ℕ} (hn : (n : ResidueField R) ≠ 0) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (n : K) = 1 ∧ (n : K) ≠ 0 := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R) with hv
  have hmem : (n : R) ∉ IsLocalRing.maximalIdeal R := by
    intro hmem
    exact hn (by rw [← map_natCast (residue R) n]; exact (residue_eq_zero_iff _).mpr hmem)
  have hu : IsUnit (n : R) := by
    by_contra h
    exact hmem ((mem_maximalIdeal _).mpr h)
  obtain ⟨u, hu⟩ := hu
  have hnK : (n : K) = algebraMap R K (n : R) := by rw [map_natCast]
  have hprod : v (algebraMap R K (u : R)) * v (algebraMap R K ((u⁻¹ : Rˣ) : R)) = 1 := by
    rw [← v.map_mul, ← map_mul, Units.mul_inv, map_one, v.map_one]
  have h1 : v (algebraMap R K (u : R)) = 1 := by
    refine le_antisymm (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) _) ?_
    calc (1 : WithZero (Multiplicative ℤ))
          = v (algebraMap R K (u : R)) * v (algebraMap R K ((u⁻¹ : Rˣ) : R)) :=
          hprod.symm
      _ ≤ v (algebraMap R K (u : R)) * 1 :=
          mul_le_mul' le_rfl (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) _)
      _ = v (algebraMap R K (u : R)) := mul_one _
  have hveq : v (n : K) = 1 := by rw [hnK, ← hu]; exact h1
  refine ⟨hveq, fun h0 => ?_⟩
  rw [h0, v.map_zero] at hveq
  exact zero_ne_one hveq

theorem evalEval_ψ_sq {F : Type*} [Field F] (W : WeierstrassCurve F) {x y : F}
    (h : W.toAffine.Equation x y) (n : ℤ) :
    ((W.ψ n).evalEval x y) ^ 2 = (W.ΨSq n).eval x := by
  have h0 : W.toAffine.polynomial.eval₂ (evalRingHom x) y = 0 := by
    rw [eval₂_evalRingHom]; exact h
  let e : W.toAffine.CoordinateRing →+* F := AdjoinRoot.lift (evalRingHom x) y h0
  have he : ∀ p : F[X][Y], e (Affine.CoordinateRing.mk W p) = p.evalEval x y := fun p ↦ by
    show AdjoinRoot.lift (evalRingHom x) y h0 (AdjoinRoot.mk _ p) = _
    rw [AdjoinRoot.lift_mk, eval₂_evalRingHom]
  calc ((W.ψ n).evalEval x y) ^ 2
      = e (Affine.CoordinateRing.mk W (W.ψ n)) ^ 2 := by rw [he]
    _ = e (Affine.CoordinateRing.mk W (W.ψ n) ^ 2) := (map_pow e _ 2).symm
    _ = e (Affine.CoordinateRing.mk W (C (W.ΨSq n))) := by
        rw [Affine.CoordinateRing.mk_ψ, Affine.CoordinateRing.mk_Ψ_sq]
    _ = (C (W.ΨSq n)).evalEval x y := he _
    _ = (W.ΨSq n).eval x := evalEval_C x y _

end TorsionInjectivity

open TorsionInjectivity in

theorem solution
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [DecidableEq K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.HasGoodReduction R] {n : ℕ} (hn : (n : IsLocalRing.ResidueField R) ≠ 0)
    (P : W.toAffine.Point) (hP : n • P = 0) (h0 : WeierstrassCurve.reducePoint_alt R W P = 0) :
    P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    exfalso
    have hx : ¬ valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 :=
      (WeierstrassCurve.reducePoint_some_eq_zero_iff R W h).mp h0
    have hx1 : 1 < valuation K (IsDiscreteValuationRing.maximalIdeal R) x := not_le.mp hx

    have hz : (n : ℤ) • (Affine.Point.some x y h) = 0 := by
      rw [natCast_zsmul]; exact hP
    have hψ : (W.ψ (n : ℤ)).evalEval x y = 0 :=
      (WeierstrassCurve.Affine.Point.smul_some_eq_zero_iff W h (n : ℤ)).mp hz
    have hΨSq : (W.ΨSq (n : ℤ)).eval x = 0 := by
      have h2 := evalEval_ψ_sq W h.1 (n : ℤ)
      rw [hψ, zero_pow two_ne_zero] at h2
      exact h2.symm

    obtain ⟨hvn, hn0⟩ := valuation_natCast_eq_one R (K := K) hn
    have hnK : ((n : ℤ) : K) ≠ 0 := by push_cast; exact hn0
    have hl : valuation K (IsDiscreteValuationRing.maximalIdeal R)
        (W.ΨSq (n : ℤ)).leadingCoeff = 1 := by
      rw [W.leadingCoeff_ΨSq hnK]
      push_cast
      rw [map_pow, hvn, one_pow]
    have hval := valuation_eval_of_pole R
      (valuation_coeff_ΨSq_le_one R W (n : ℤ)) hl hx1
    rw [hΨSq, map_zero] at hval
    exact pow_ne_zero _ ((zero_lt_one.trans hx1).ne') hval.symm
end P2MW.S_WeierstrassCurve_eq_zero_of_smul_eq_zero_of_reducePoint_eq_zero
end

-- Theorems/Thm_WeierstrassCurve_eq_zero_of_smul_eq_zero_of_reducePoint_eq_zero.lean
section

theorem WeierstrassCurve.eq_zero_of_smul_eq_zero_of_reducePoint_eq_zero
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [DecidableEq K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.HasGoodReduction R] {n : ℕ} (hn : (n : IsLocalRing.ResidueField R) ≠ 0)
    (P : W.toAffine.Point) (hP : n • P = 0) (h0 : WeierstrassCurve.reducePoint_alt R W P = 0) :
    P = 0 := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_eq_zero_of_smul_eq_zero_of_reducePoint_eq_zero.solution
end

#print axioms WeierstrassCurve.eq_zero_of_smul_eq_zero_of_reducePoint_eq_zero
