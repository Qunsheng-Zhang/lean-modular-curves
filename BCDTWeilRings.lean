/- Adapted from Anthropic FLT, 6e837e75355538c7f80bab5b956861e86c4eacc2.
   Apache-2.0, see Definitions/LICENSE and NOTICE. Sources listed inline.
   Each solution and theorem is isolated in its own section. -/
import Level50Port
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

-- P2M/Sol/S_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain.lean
section
namespace P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain

p2m_open "Polynomial WeierstrassCurve P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain.WeierstrassCurve WeierstrassCurve.Affine P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain.WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain.WeierstrassCurve.Affine.CoordinateRing"
open scoped Polynomial.Bivariate

local macro "C_simp" : tactic =>
  `(tactic| simp only [map_ofNat, C_0, C_1, C_neg, C_add, C_sub, C_mul, C_pow])

namespace WeierstrassCurve
p2m_export "WeierstrassCurve" "Affine a₃ a₁ map Affine.CoordinateRing mk a₄ a₂ toAffine Affine.Point Δ"
namespace Affine
p2m_export "WeierstrassCurve.Affine" "Equation negY CoordinateRing map evalEval_polynomialX Nonsingular Point evalEval_polynomialY equation_iff_nonsingular CoordinateRing.basis equation_iff polynomial"
namespace CoordinateRing
p2m_export "WeierstrassCurve.Affine.CoordinateRing" "XYIdeal quotientXYIdealEquiv XClass_ne_zero YClass mk map XClass"
namespace DetInfra
p2m_open "WeierstrassCurve.Affine.CoordinateRing WeierstrassCurve.Affine WeierstrassCurve"

open IsLocalRing

variable {F : Type*} [Field F] {W : Affine F}

lemma XYIdeal_eq_map (x : F) (y : F[X]) :
    XYIdeal W x y = Ideal.map (mk W) (Ideal.span {C (X - C x), Y - C y}) := by
  simp only [XYIdeal, XClass, YClass, ← Set.image_pair, ← Ideal.map_span]

lemma mk_mem_XYIdeal_of_evalEval_eq_zero (x y : F) {p : F[X][Y]} (hp : p.evalEval x y = 0) :
    mk W p ∈ XYIdeal W x (C y) := by
  rw [XYIdeal_eq_map]
  exact Ideal.mem_map_of_mem _ (mem_span_C_X_sub_C_X_sub_C_iff_eval_eval_eq_zero.mpr hp)

lemma mk_mem_XYIdeal_iff' {x y : F} (h : W.Equation x y) (p : F[X][Y]) :
    mk W p ∈ XYIdeal W x (C y) ↔ p.evalEval x y = 0 := by
  refine ⟨fun hp => ?_, mk_mem_XYIdeal_of_evalEval_eq_zero x y⟩
  rw [XYIdeal_eq_map, Ideal.mem_map_iff_of_surjective _ AdjoinRoot.mk_surjective] at hp
  obtain ⟨q, hq, hqp⟩ := hp
  obtain ⟨r, hr⟩ := AdjoinRoot.mk_eq_mk.mp hqp
  have hW : W.polynomial ∈ Ideal.span {C (X - C x), Y - C (C y)} :=
    mem_span_C_X_sub_C_X_sub_C_iff_eval_eval_eq_zero.mpr h
  have : p = q - W.polynomial * r := by rw [← hr]; ring
  rw [this]
  exact mem_span_C_X_sub_C_X_sub_C_iff_eval_eval_eq_zero.mp
    (Ideal.sub_mem _ hq (Ideal.mul_mem_right _ _ hW))

lemma isMaximal_XYIdeal' {x y : F} (h : W.Equation x y) : (XYIdeal W x (C y)).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _ <|
    MulEquiv.isField (Field.toIsField F) (quotientXYIdealEquiv (W' := W) h).toMulEquiv

lemma XYIdeal_ne_bot (x : F) (y : F[X]) : XYIdeal W x y ≠ ⊥ := fun h0 =>
  XClass_ne_zero (W' := W) x <| by
    have : XClass W x ∈ XYIdeal W x y := Ideal.subset_span (by simp)
    rwa [h0, Ideal.mem_bot] at this

theorem isMaximal_iff_exists_eq_XYIdeal' [IsAlgClosed F] (I : Ideal W.CoordinateRing) :
    I.IsMaximal ↔ ∃ x y : F, W.Equation x y ∧ I = XYIdeal W x (C y) := by
  constructor
  · intro hI
    let := Ideal.Quotient.field I
    have : Module.Finite F (W.CoordinateRing ⧸ I) :=
      finite_of_finite_type_of_isJacobsonRing F _
    have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F)
      (K := W.CoordinateRing ⧸ I)
    obtain ⟨x, hx⟩ := hbij.2 (Ideal.Quotient.mk I (mk W (C X)))
    obtain ⟨y, hy⟩ := hbij.2 (Ideal.Quotient.mk I (mk W Y))
    have hxI : XClass W x ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp only [XClass, map_sub, ← hx, sub_eq_zero]
      rfl
    have hyI : YClass W (C y) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp only [YClass, map_sub, ← hy, sub_eq_zero]
      rfl
    have hle : XYIdeal W x (C y) ≤ I :=
      Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨hxI, Set.singleton_subset_iff.mpr hyI⟩)
    have heq : W.Equation x y := by
      by_contra hne
      refine hI.ne_top (I.eq_top_of_isUnit_mem (hle <| mk_mem_XYIdeal_of_evalEval_eq_zero x y
        (p := W.polynomial - C (C (W.polynomial.evalEval x y))) ?_) ?_)
      · simp only [evalEval_sub, evalEval_CC, sub_self]
      · rw [map_sub, AdjoinRoot.mk_self, zero_sub, IsUnit.neg_iff]
        exact (Ne.isUnit hne).map (algebraMap F W.CoordinateRing)
    exact ⟨x, y, heq, ((isMaximal_XYIdeal' heq).eq_of_le hI.ne_top hle).symm⟩
  · rintro ⟨x, y, h, rfl⟩
    exact isMaximal_XYIdeal' h

lemma span_pair_eq_span_singleton_of_mul_eq {R : Type*} [CommRing R] {a b c u : R}
    (hu : IsUnit u) (h : b * u = a * c) : Ideal.span {a, b} = Ideal.span {a} := by
  refine le_antisymm (Ideal.span_le.mpr <| Set.insert_subset_iff.mpr
    ⟨Ideal.mem_span_singleton_self a, Set.singleton_subset_iff.mpr ?_⟩)
    (Ideal.span_mono <| Set.singleton_subset_iff.mpr <| Set.mem_insert _ _)
  obtain ⟨u, rfl⟩ := hu
  exact Ideal.mem_span_singleton'.mpr ⟨c * ↑u⁻¹, by
    rw [show c * ↑u⁻¹ * a = a * c * ↑u⁻¹ by ring, ← h, Units.mul_inv_cancel_right]⟩

lemma map_XYIdeal {S : Type*} [CommRing S] (f : W.CoordinateRing →+* S) (x : F) (y : F[X]) :
    (XYIdeal W x y).map f = Ideal.span {f (XClass W x), f (YClass W y)} := by
  rw [XYIdeal, Ideal.map_span, Set.image_pair]

theorem isPrincipal_maximalIdeal_localization {x y : F} (h : W.Nonsingular x y)
    [(XYIdeal W x (C y)).IsPrime] :
    (maximalIdeal (Localization.AtPrime (XYIdeal W x (C y)))).IsPrincipal := by
  set L := Localization.AtPrime (XYIdeal W x (C y))
  have hI : maximalIdeal L =
      Ideal.span {algebraMap _ L (XClass W x), algebraMap _ L (YClass W (C y))} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, map_XYIdeal]

  set g : F[X][Y] := C (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)) - C (C W.a₁) * Y
    with hg
  have key : YClass W (C y) * YClass W (C (W.negY x y)) = XClass W x * mk W g := by
    simp only [YClass, XClass, ← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr ⟨1, by
      linear_combination (norm := (rw [hg, negY, polynomial]; C_simp; ring1))
        congr_arg C (congr_arg C ((equation_iff ..).mp h.left).symm)⟩
  have key' : algebraMap _ L (YClass W (C y)) * algebraMap _ L (YClass W (C (W.negY x y))) =
      algebraMap _ L (XClass W x) * algebraMap _ L (mk W g) := by
    rw [← map_mul, ← map_mul, key]
  have hmem : ∀ p : F[X][Y], mk W p ∈ XYIdeal W x (C y) ↔ p.evalEval x y = 0 :=
    mk_mem_XYIdeal_iff' h.left
  rcases h.right with hx | hy
  ·
    have hgu : IsUnit (algebraMap _ L (mk W g)) := by
      rw [IsLocalization.AtPrime.isUnit_to_map_iff L (XYIdeal W x (C y))]
      intro (hgI : mk W g ∈ XYIdeal W x (C y))
      apply hx
      have h0 := (hmem g).mp hgI
      rw [evalEval_polynomialX]
      simp only [hg, evalEval_sub, evalEval_mul, evalEval_C, evalEval_X, eval_add, eval_mul,
        eval_pow, eval_C, eval_X] at h0
      linear_combination -h0
    refine ⟨⟨algebraMap _ L (YClass W (C y)), ?_⟩⟩
    rw [hI, Ideal.span_insert, sup_comm, ← Ideal.span_insert]
    exact span_pair_eq_span_singleton_of_mul_eq hgu key'.symm
  ·
    have hyu : IsUnit (algebraMap _ L (YClass W (C (W.negY x y)))) := by
      rw [IsLocalization.AtPrime.isUnit_to_map_iff L (XYIdeal W x (C y))]
      intro (hyI : mk W (Y - C (C (W.negY x y))) ∈ XYIdeal W x (C y))
      apply hy
      have h0 := (hmem _).mp hyI
      rw [evalEval_polynomialY]
      simp only [evalEval_sub, evalEval_CC, evalEval_X, negY] at h0
      linear_combination h0
    refine ⟨⟨algebraMap _ L (XClass W x), ?_⟩⟩
    rw [hI]
    exact span_pair_eq_span_singleton_of_mul_eq hyu key'

theorem isDiscreteValuationRing_localization_XYIdeal' {x y : F} (h : W.Nonsingular x y)
    [(XYIdeal W x (C y)).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (XYIdeal W x (C y))) := by
  have hnf := IsLocalization.AtPrime.not_isField W.CoordinateRing (XYIdeal_ne_bot x (C y))
    (Localization.AtPrime (XYIdeal W x (C y)))
  have : IsNoetherianRing (Localization.AtPrime (XYIdeal W x (C y))) :=
    IsLocalization.isNoetherianRing (XYIdeal W x (C y)).primeCompl _ inferInstance
  exact ((IsDiscreteValuationRing.TFAE _ hnf).out 0 4).mpr
    (isPrincipal_maximalIdeal_localization h)

scoped instance : Module.Finite F[X] W.CoordinateRing := Module.Finite.of_basis (CoordinateRing.basis W)

lemma isMaximal_of_isPrime_of_ne_bot (P : Ideal W.CoordinateRing) [P.IsPrime] (hP : P ≠ ⊥) :
    P.IsMaximal :=
  Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := F[X]) P <|
    IsPrime.to_maximal_ideal (Ideal.under_ne_bot F[X] hP)

theorem isDedekindDomain_of_isAlgClosed' [IsAlgClosed F] [W.IsElliptic] :
    IsDedekindDomain W.CoordinateRing := by
  have : IsDedekindDomainDvr W.CoordinateRing := by
    refine ⟨fun P hP hPp => ?_⟩
    have hmax : P.IsMaximal := isMaximal_of_isPrime_of_ne_bot P hP
    obtain ⟨x, y, hxy, rfl⟩ := (isMaximal_iff_exists_eq_XYIdeal' P).mp hmax
    exact isDiscreteValuationRing_localization_XYIdeal' (equation_iff_nonsingular.mp hxy)
  infer_instance

end WeierstrassCurve.Affine.CoordinateRing.DetInfra
p2m_reactivate "P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain.WeierstrassCurve P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain.WeierstrassCurve.Affine P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain.WeierstrassCurve.Affine.CoordinateRing P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain.WeierstrassCurve.Affine.CoordinateRing.DetInfra"
p2m_reactivate "P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain.WeierstrassCurve P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain.WeierstrassCurve.Affine P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain.WeierstrassCurve.Affine.CoordinateRing"
p2m_reactivate "P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain.WeierstrassCurve P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain.WeierstrassCurve.Affine"
p2m_reactivate "P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain.WeierstrassCurve"

open WeierstrassCurve.Affine.CoordinateRing.DetInfra

theorem solution {K : Type*} [Field K] [IsAlgClosed K] (W : WeierstrassCurve K) [W.IsElliptic] : IsDedekindDomain W.toAffine.CoordinateRing :=
  isDedekindDomain_of_isAlgClosed' (W := W.toAffine)
end P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain
end

-- Theorems/Thm_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain.lean
section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open scoped Polynomial.Bivariate
theorem WeierstrassCurve.Affine.CoordinateRing.isDedekindDomain {K : Type*} [Field K] [IsAlgClosed K] (W : WeierstrassCurve K) [W.IsElliptic] : IsDedekindDomain W.toAffine.CoordinateRing := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain.solution
end

#print axioms WeierstrassCurve.Affine.CoordinateRing.isDedekindDomain

-- P2M/Sol/S_IsDedekindDomain_HeightOneSpectrum_exists_eq_span_singleton_of_map_eq.lean
section
namespace P2MW.S_IsDedekindDomain_HeightOneSpectrum_exists_eq_span_singleton_of_map_eq

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

namespace WeilPairingND

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

lemma le_exp_neg_one_of_lt_one {x : ℤᵐ⁰} (hx : x < 1) : x ≤ exp (-1) := by
  by_cases h0 : x = 0
  · rw [h0]; exact zero_le
  · rw [← exp_log h0] at hx ⊢
    rw [← exp_zero, exp_lt_exp] at hx
    rw [exp_le_exp]
    omega

omit [IsDedekindDomain R] in

lemma isUnit_of_forall_not_mem [IsDomain R] {r : R} (hr : ∀ w : HeightOneSpectrum R, r ∉ w.asIdeal)
    (w₀ : HeightOneSpectrum R) : IsUnit r := by
  by_contra hu
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal (Ideal.span {r}) (Ideal.span_singleton_ne_top hu)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hr w₀ (Submodule.zero_mem _)
  have h𝔪0 : 𝔪 ≠ ⊥ := fun h => by
    rw [h, le_bot_iff, Ideal.span_singleton_eq_bot] at hle
    exact hr0 hle
  exact hr ⟨𝔪, h𝔪.isPrime, h𝔪0⟩ (hle (Ideal.mem_span_singleton_self r))

theorem exists_eq_span_of_eq_pullback (μ : K →+* K)
    (N : HeightOneSpectrum R → Option (HeightOneSpectrum R)) (hN : ∀ w, ∃ v, N v = some w)
    (hμ : ∀ v w, N v = some w → ∀ (h : K) (k : ℕ),
      w.valuation K h ≤ exp (-(k : ℤ)) → v.valuation K (μ h) ≤ exp (-(k : ℤ)))
    (g : K) (t₀ : HeightOneSpectrum R) (hg₀ : ∀ v, N v = some t₀ → v.valuation K g = exp (-1))
    (hg₁ : ∀ v w, N v = some w → w ≠ t₀ → v.valuation K g = 1) (hgμ : ∃ h, μ h = g) :
    ∃ r : R, t₀.asIdeal = Ideal.span {r} := by
  obtain ⟨h, rfl⟩ := hgμ
  obtain ⟨v₀, hv₀⟩ := hN t₀

  have hg_le : ∀ v w, N v = some w → v.valuation K (μ h) ≤ 1 := by
    intro v w hvw
    by_cases hw : w = t₀
    · subst hw; rw [hg₀ v hvw, ← exp_zero, exp_le_exp]; norm_num
    · rw [hg₁ v w hvw hw]
  have hμ0 : ∀ v w, N v = some w → ∀ x : K, w.valuation K x ≤ 1 → v.valuation K (μ x) ≤ 1 := by
    intro v w hvw x hx
    have := hμ v w hvw x 0 (by rwa [Nat.cast_zero, neg_zero, exp_zero])
    rwa [Nat.cast_zero, neg_zero, exp_zero] at this
  have hh0 : h ≠ 0 := by
    rintro rfl
    have := hg₀ v₀ hv₀
    rw [map_zero, Valuation.map_zero] at this
    exact WithZero.zero_ne_coe this
  have hμh0 : μ h ≠ 0 := (map_ne_zero μ).mpr hh0

  have h1 : ∀ w : HeightOneSpectrum R, w.valuation K h ≤ 1 := by
    intro w
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨v, hv⟩ := hN w
    have hinv : w.valuation K h⁻¹ ≤ exp (-((1 : ℕ) : ℤ)) := by
      rw [Nat.cast_one, map_inv₀]
      exact le_exp_neg_one_of_lt_one ((inv_lt_one₀ (lt_trans zero_lt_one hlt)).mpr hlt)
    have := hμ v w hv h⁻¹ 1 hinv
    rw [map_inv₀, map_inv₀, Nat.cast_one] at this
    have hlt' : (v.valuation K (μ h))⁻¹ < 1 := lt_of_le_of_lt this (by
      rw [← exp_zero, exp_lt_exp]; norm_num)
    have hpos : 0 < v.valuation K (μ h) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hμh0)
    exact absurd ((inv_lt_one₀ hpos).mp hlt') (not_lt.mpr (hg_le v w hv))

  obtain ⟨r, hr⟩ := mem_integers_of_valuation_le_one K h h1
  subst hr
  have hr0 : r ≠ 0 := fun h0 => hh0 (by rw [h0, map_zero])

  have h3 : ∀ w : HeightOneSpectrum R, w ≠ t₀ → r ∉ w.asIdeal := by
    intro w hw hmem
    obtain ⟨v, hv⟩ := hN w
    have hlt : w.valuation K (algebraMap R K r) ≤ exp (-((1 : ℕ) : ℤ)) := by
      rw [Nat.cast_one]
      exact le_exp_neg_one_of_lt_one ((valuation_lt_one_iff_mem w r).mpr hmem)
    have := hμ v w hv _ 1 hlt
    rw [hg₁ v w hv hw, Nat.cast_one, ← exp_zero, exp_le_exp] at this
    norm_num at this

  have h4a : r ∈ t₀.asIdeal := by
    by_contra hnot
    have hunit : IsUnit r := isUnit_of_forall_not_mem
      (fun w => by by_cases hw : w = t₀ <;> [exact hw ▸ hnot; exact h3 w hw]) t₀
    obtain ⟨u, hu⟩ := hunit
    have hprod : v₀.valuation K (μ (algebraMap R K r)) *
        v₀.valuation K (μ (algebraMap R K ((u⁻¹ : Rˣ) : R))) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, ← hu, Units.mul_inv, map_one, map_one, map_one]
    have hle : v₀.valuation K (μ (algebraMap R K ((u⁻¹ : Rˣ) : R))) ≤ 1 :=
      hμ0 v₀ t₀ hv₀ _ (valuation_le_one t₀ _)
    have key : v₀.valuation K (μ (algebraMap R K r)) *
        v₀.valuation K (μ (algebraMap R K ((u⁻¹ : Rˣ) : R))) ≤ exp (-1) * 1 := by
      rw [hg₀ v₀ hv₀]
      gcongr
    rw [hprod, mul_one, ← exp_zero, exp_le_exp] at key
    norm_num at key

  have h4b : r ∉ t₀.asIdeal ^ 2 := by
    intro hmem
    have hle : t₀.valuation K (algebraMap R K r) ≤ exp (-((2 : ℕ) : ℤ)) := by
      rw [valuation_of_algebraMap]
      exact (intValuation_le_pow_iff_mem t₀ r 2).mpr hmem
    have := hμ v₀ t₀ hv₀ _ 2 hle
    rw [hg₀ v₀ hv₀, exp_le_exp] at this
    norm_num at this

  refine ⟨r, ?_⟩
  have hdvd : t₀.asIdeal ∣ Ideal.span {r} :=
    (Ideal.dvd_span_singleton).mpr h4a
  obtain ⟨J, hJ⟩ := hdvd
  suffices hJtop : J = ⊤ by rw [hJ, hJtop, Ideal.mul_top]
  by_contra hJtop
  obtain ⟨𝔪, h𝔪, hJle⟩ := Ideal.exists_le_maximal J hJtop
  have hJ0 : J ≠ ⊥ := by
    intro hJ0
    rw [hJ0, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ
    exact hr0 hJ
  have h𝔪0 : 𝔪 ≠ ⊥ := fun h => hJ0 (le_bot_iff.mp (h ▸ hJle))
  set w : HeightOneSpectrum R := ⟨𝔪, h𝔪.isPrime, h𝔪0⟩
  have hrw : r ∈ t₀.asIdeal * w.asIdeal := by
    have : t₀.asIdeal * w.asIdeal ∣ Ideal.span {r} := by
      rw [hJ]; exact mul_dvd_mul_left _ ((Ideal.dvd_iff_le).mpr hJle)
    exact (Ideal.dvd_span_singleton).mp this
  by_cases hw : w = t₀
  · apply h4b
    rw [sq, ← hw]
    nth_rewrite 1 [hw]
    exact hrw
  · exact h3 w hw (Ideal.mul_le_right hrw)

end WeilPairingND

theorem solution {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (μ : K →+* K) (N : IsDedekindDomain.HeightOneSpectrum R → Option (IsDedekindDomain.HeightOneSpectrum R)) (hN : ∀ w, ∃ v, N v = some w) (hμ : ∀ v w, N v = some w → ∀ (h : K) (k : ℕ), w.valuation K h ≤ WithZero.exp (-(k : ℤ)) → v.valuation K (μ h) ≤ WithZero.exp (-(k : ℤ))) (g : K) (t₀ : IsDedekindDomain.HeightOneSpectrum R) (hg₀ : ∀ v, N v = some t₀ → v.valuation K g = WithZero.exp (-1)) (hg₁ : ∀ v w, N v = some w → w ≠ t₀ → v.valuation K g = 1) (hgμ : ∃ h, μ h = g) : ∃ r : R, t₀.asIdeal = Ideal.span {r} :=
  WeilPairingND.exists_eq_span_of_eq_pullback μ N hN hμ g t₀ hg₀ hg₁ hgμ
end P2MW.S_IsDedekindDomain_HeightOneSpectrum_exists_eq_span_singleton_of_map_eq
end

-- Theorems/Thm_IsDedekindDomain_HeightOneSpectrum_exists_eq_span_singleton_of_map_eq.lean
section
theorem IsDedekindDomain.HeightOneSpectrum.exists_eq_span_singleton_of_map_eq {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (μ : K →+* K) (N : IsDedekindDomain.HeightOneSpectrum R → Option (IsDedekindDomain.HeightOneSpectrum R)) (hN : ∀ w, ∃ v, N v = some w) (hμ : ∀ v w, N v = some w → ∀ (h : K) (k : ℕ), w.valuation K h ≤ WithZero.exp (-(k : ℤ)) → v.valuation K (μ h) ≤ WithZero.exp (-(k : ℤ))) (g : K) (t₀ : IsDedekindDomain.HeightOneSpectrum R) (hg₀ : ∀ v, N v = some t₀ → v.valuation K g = WithZero.exp (-1)) (hg₁ : ∀ v w, N v = some w → w ≠ t₀ → v.valuation K g = 1) (hgμ : ∃ h, μ h = g) : ∃ r : R, t₀.asIdeal = Ideal.span {r} := by level50_revert_exact @_root_.P2MW.S_IsDedekindDomain_HeightOneSpectrum_exists_eq_span_singleton_of_map_eq.solution
end

#print axioms IsDedekindDomain.HeightOneSpectrum.exists_eq_span_singleton_of_map_eq

-- P2M/Sol/S_WeierstrassCurve_Affine_FunctionField_adjoin_X_Y_eq_top.lean
section
namespace P2MW.S_WeierstrassCurve_Affine_FunctionField_adjoin_X_Y_eq_top

open Polynomial
open scoped Polynomial.Bivariate

namespace WeierstrassCurve
p2m_export "WeierstrassCurve" "Affine map Affine.CoordinateRing mk toAffine Affine.Point Affine.CoordinateRing.mk"
namespace Affine
p2m_export "WeierstrassCurve.Affine" "CoordinateRing map FunctionField Point CoordinateRing.mk"
p2m_open "WeierstrassCurve.Affine WeierstrassCurve"

variable {K : Type*} [Field K] (W : WeierstrassCurve K)

namespace CoordinateRing p2m_export "WeierstrassCurve.Affine.CoordinateRing" "mk map" end CoordinateRing
p2m_open_scoped "WeierstrassCurve.Affine.CoordinateRing" in

theorem CoordinateRing.adjoin_mk_X_mk_Y :
    Algebra.adjoin K {CoordinateRing.mk W.toAffine (C X), CoordinateRing.mk W.toAffine Y} = ⊤ := by
  set x := CoordinateRing.mk W.toAffine (C X) with hx
  set y := CoordinateRing.mk W.toAffine Y with hy
  apply Algebra.eq_top_iff.mpr
  intro r
  induction r using AdjoinRoot.induction_on with
  | ih p =>

    have hC : ∀ c : K[X], CoordinateRing.mk W.toAffine (C c) ∈ Algebra.adjoin K {x, y} := by
      intro c
      have : CoordinateRing.mk W.toAffine (C c) = aeval x c := by
        have h1 : (CoordinateRing.mk W.toAffine).comp C = (aeval x : K[X] →ₐ[K] _).toRingHom := by
          apply Polynomial.ringHom_ext
          · intro k
            rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
            rfl
          · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X]
        exact congrArg (fun f : K[X] →+* _ => f c) h1
      rw [this]
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        (Polynomial.aeval_mem_adjoin_singleton K x)
    induction p using Polynomial.induction_on with
    | C c => exact hC c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c _ =>
      rw [map_mul, map_pow]
      exact mul_mem (hC c)
        (pow_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem x (Set.mem_singleton y))) _)

end WeierstrassCurve.Affine

open _root_.WeierstrassCurve _root_.P2MW.S_WeierstrassCurve_Affine_FunctionField_adjoin_X_Y_eq_top.WeierstrassCurve _root_.WeierstrassCurve.Affine _root_.P2MW.S_WeierstrassCurve_Affine_FunctionField_adjoin_X_Y_eq_top.WeierstrassCurve.Affine in
theorem solution {K : Type*} [Field K] (W : WeierstrassCurve K) : IntermediateField.adjoin K {algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (Polynomial.C Polynomial.X)), algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine Polynomial.X)} = ⊤ := by
  set x := CoordinateRing.mk W.toAffine (C X)
  set y := CoordinateRing.mk W.toAffine Y
  set S : IntermediateField K W.toAffine.FunctionField := IntermediateField.adjoin K
    {algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField x,
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField y} with hS

  have hR : ∀ r : W.toAffine.CoordinateRing,
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField r ∈ S := by
    intro r
    let φ : W.toAffine.CoordinateRing →ₐ[K] W.toAffine.FunctionField :=
      IsScalarTower.toAlgHom K W.toAffine.CoordinateRing W.toAffine.FunctionField
    have hr : r ∈ (⊤ : Subalgebra K W.toAffine.CoordinateRing) := Algebra.mem_top
    rw [← CoordinateRing.adjoin_mk_X_mk_Y W] at hr
    have himg : φ r ∈ (Algebra.adjoin K {x, y}).map φ := Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩
    rw [AlgHom.map_adjoin] at himg
    have hle : Algebra.adjoin K (φ '' {x, y}) ≤ S.toSubalgebra := by
      rw [Set.image_pair]
      exact IntermediateField.algebra_adjoin_le_adjoin K _
    exact hle himg
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) z
  exact div_mem (hR a) (hR b)
end P2MW.S_WeierstrassCurve_Affine_FunctionField_adjoin_X_Y_eq_top
end

-- Theorems/Thm_WeierstrassCurve_Affine_FunctionField_adjoin_X_Y_eq_top.lean
section
theorem WeierstrassCurve.Affine.FunctionField.adjoin_X_Y_eq_top {K : Type*} [Field K] (W : WeierstrassCurve K) : IntermediateField.adjoin K {algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (Polynomial.C Polynomial.X)), algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine Polynomial.X)} = ⊤ := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_Affine_FunctionField_adjoin_X_Y_eq_top.solution
end

#print axioms WeierstrassCurve.Affine.FunctionField.adjoin_X_Y_eq_top

-- P2M/Sol/S_IntermediateField_finrank_fieldRange_le_of_adjoin_pair_eq_top.lean
section
namespace P2MW.S_IntermediateField_finrank_fieldRange_le_of_adjoin_pair_eq_top

open Polynomial IntermediateField

namespace WeilPairingDEGN

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

lemma algHom_ext_of_adjoin_eq_top {L' : Type*} [Field L'] [Algebra K L'] {S : Set L}
    (hS : adjoin K S = ⊤) {f g : L →ₐ[K] L'} (h : ∀ s ∈ S, f s = g s) : f = g := by
  have hle : adjoin K S ≤ (⊤ : IntermediateField K L) := le_top
  have key : (adjoin K S).toSubfield ≤ (f : L →+* L').eqLocusField (g : L →+* L') := by
    change Subfield.closure (Set.range (algebraMap K L) ∪ S) ≤ _
    rw [Subfield.closure_le]
    rintro x (⟨k, rfl⟩ | hx)
    · simp
    · exact h x hx
  ext z
  have hz : z ∈ (adjoin K S).toSubfield := by rw [hS]; trivial
  exact key hz

lemma eq_top_of_forall_mem {B : Type*} [Field B] [Algebra K B] [Algebra B L] [IsScalarTower K B L]
    {S : Set L} (hS : adjoin K S = ⊤) (N : IntermediateField B L) (h : ∀ s ∈ S, s ∈ N) : N = ⊤ := by
  apply IntermediateField.restrictScalars_injective K
  rw [IntermediateField.restrictScalars_top, eq_top_iff, ← hS, adjoin_le_iff]
  exact h

theorem finrank_fieldRange_le (X Y : L) (hgen : adjoin K {X, Y} = ⊤) (A B : L)
    (hA : A ∈ K⟮X⟯) (hB : B ∈ K⟮X⟯) (hY : Y ^ 2 + A * Y + B = 0) (μ ι : L →ₐ[K] L)
    (hιX : ι X = X) (hιY : ι Y ^ 2 + A * ι Y + B = 0) (hιμ : ι (μ Y) ≠ μ Y) (Φ Ψ : K[X])
    {d : ℕ} (hd : 0 < d) (hroot : aeval X Φ = μ X * aeval X Ψ)
    (hdeg : ∀ (M : IntermediateField K L) (c : M),
      (Φ.map (algebraMap K M) - C c * Ψ.map (algebraMap K M)).natDegree = d) :
    FiniteDimensional μ.fieldRange L ∧ Module.finrank μ.fieldRange L ≤ d := by
  set M : IntermediateField K L := μ.fieldRange with hM
  have hxM : μ X ∈ M := ⟨X, rfl⟩
  have hyM : μ Y ∈ M := ⟨Y, rfl⟩

  set P : M[X] := Φ.map (algebraMap K M) - C (⟨μ X, hxM⟩ : M) * Ψ.map (algebraMap K M) with hP
  have hPdeg : P.natDegree = d := hdeg M _
  have hP0 : P ≠ 0 := fun h => by rw [h, natDegree_zero] at hPdeg; omega
  have hPX : aeval X P = 0 := by
    rw [hP, map_sub, map_mul, aeval_map_algebraMap, aeval_map_algebraMap, aeval_C, hroot]
    change μ X * aeval X Ψ - (algebraMap M L ⟨μ X, hxM⟩) * aeval X Ψ = 0
    rw [sub_eq_zero]; rfl
  have hXalg : IsAlgebraic M X := ⟨P, hP0, hPX⟩
  have hXint : IsIntegral M X := hXalg.isIntegral

  have hN'fd : FiniteDimensional M M⟮X⟯ := adjoin.finiteDimensional hXint
  have hN'deg : Module.finrank M M⟮X⟯ ≤ d := by
    rw [adjoin.finrank hXint, ← hPdeg]
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero M X hP0 hPX)

  have hKX : K⟮X⟯ ≤ (M⟮X⟯).restrictScalars K := by
    rw [adjoin_simple_le_iff]
    exact mem_adjoin_simple_self M X
  have hAN : A ∈ M⟮X⟯ := hKX hA
  have hBN : B ∈ M⟮X⟯ := hKX hB
  have hMN : ∀ z : L, z ∈ M → z ∈ M⟮X⟯ := fun z hz => (M⟮X⟯).algebraMap_mem ⟨z, hz⟩
  have hpair : ∀ {P : L → Prop}, P X → P Y → ∀ s ∈ ({X, Y} : Set L), P s := by
    intro P hX hY s hs
    rcases hs with h | h
    · rw [h]; exact hX
    · rw [Set.mem_singleton_iff] at h; rw [h]; exact hY
  have hXY : ∀ N : IntermediateField K L, X ∈ N → Y ∈ N → N = ⊤ := fun N hX hY =>
    eq_top_of_forall_mem hgen N (hpair hX hY)

  set N : IntermediateField K L := (M⟮X⟯).restrictScalars K with hN
  have hmemN : ∀ z, z ∈ N ↔ z ∈ M⟮X⟯ := fun z => IntermediateField.mem_restrictScalars K
  have hXN : X ∈ N := (hmemN X).mpr (mem_adjoin_simple_self M X)
  have hYN : Y ∈ N := by
    by_contra hYN

    set a : N := ⟨A, (hmemN A).mpr hAN⟩ with ha
    set b : N := ⟨B, (hmemN B).mpr hBN⟩ with hb
    set q : N[X] := Polynomial.X ^ 2 + (C a * Polynomial.X + C b) with hq
    have hlow : (C a * Polynomial.X + C b).degree < 2 := by
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (degree_C_mul_X_le a) (by exact_mod_cast Nat.lt_succ_self 1)
      · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.zero_lt_two)
    have hqm : q.Monic := monic_X_pow_add hlow
    have hqdeg : q.natDegree = 2 := by
      rw [hq, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
      rwa [degree_X_pow]
    have hq0 : q ≠ 0 := hqm.ne_zero
    have haeval : ∀ z : L, aeval z q = z ^ 2 + A * z + B := by
      intro z
      rw [hq]
      simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
      rw [add_assoc]
      rfl
    have hqY : aeval Y q = 0 := by rw [haeval, hY]
    have hYint : IsIntegral N Y := ⟨q, hqm, by rwa [← aeval_def]⟩

    have hmin2 : 2 ≤ (minpoly N Y).natDegree := by
      rw [minpoly.two_le_natDegree_iff hYint]
      rintro ⟨z, hz⟩
      exact hYN (hz ▸ z.2)
    have hmin : minpoly N Y = q := by
      symm
      apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hYint) hqm
        (minpoly.dvd N Y hqY)
      rw [hqdeg]; exact hmin2

    have hιroot : ι Y ∈ (minpoly N Y).aroots L := by
      rw [mem_aroots', hmin]
      exact ⟨Polynomial.map_ne_zero hq0, by rw [haeval, hιY]⟩

    have hXNY : X ∈ N⟮Y⟯ := (N⟮Y⟯).algebraMap_mem ⟨X, hXN⟩
    have hYNY : Y ∈ N⟮Y⟯ := mem_adjoin_simple_self N Y
    have htop : N⟮Y⟯ = ⊤ := eq_top_of_forall_mem hgen _ (hpair hXNY hYNY)
    let e : L ≃ₐ[N] N⟮Y⟯ :=
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).symm
    let θ₀ : N⟮Y⟯ →ₐ[N] L := (algHomAdjoinIntegralEquiv N hYint).symm ⟨ι Y, hιroot⟩
    let θ : L →ₐ[N] L := θ₀.comp e
    have heY : e Y = AdjoinSimple.gen N Y := by
      apply Subtype.ext; rfl
    have hθY : θ Y = ι Y := by
      show θ₀ (e Y) = ι Y
      rw [heY]
      exact algHomAdjoinIntegralEquiv_symm_apply_gen N hYint ⟨ι Y, hιroot⟩
    have hθfix : ∀ z : L, z ∈ N → θ z = z := fun z hz => θ.commutes ⟨z, hz⟩
    have hθX : θ.restrictScalars K X = ι X := by
      rw [AlgHom.restrictScalars_apply, hθfix _ hXN, hιX]
    have hθY' : θ.restrictScalars K Y = ι Y := by
      rw [AlgHom.restrictScalars_apply, hθY]
    have hθι : θ.restrictScalars K = ι :=
      algHom_ext_of_adjoin_eq_top hgen (hpair (P := fun s => θ.restrictScalars K s = ι s) hθX hθY')
    apply hιμ
    rw [← hθι, AlgHom.restrictScalars_apply]
    exact hθfix _ ((hmemN _).mpr (hMN _ hyM))

  have htop' : M⟮X⟯ = ⊤ :=
    eq_top_of_forall_mem hgen (M⟮X⟯) (hpair (mem_adjoin_simple_self M X) ((hmemN Y).mp hYN))
  let e' : M⟮X⟯ ≃ₐ[M] L := (IntermediateField.equivOfEq htop').trans IntermediateField.topEquiv
  refine ⟨LinearEquiv.finiteDimensional e'.toLinearEquiv, ?_⟩
  rw [← LinearEquiv.finrank_eq e'.toLinearEquiv]
  exact hN'deg

end WeilPairingDEGN

theorem solution {K L : Type*} [Field K] [Field L] [Algebra K L] (X Y : L) (hgen : IntermediateField.adjoin K {X, Y} = ⊤) (A B : L) (hA : A ∈ IntermediateField.adjoin K {X}) (hB : B ∈ IntermediateField.adjoin K {X}) (hY : Y ^ 2 + A * Y + B = 0) (μ ι : L →ₐ[K] L) (hιX : ι X = X) (hιY : ι Y ^ 2 + A * ι Y + B = 0) (hιμ : ι (μ Y) ≠ μ Y) (Φ Ψ : Polynomial K) {d : ℕ} (hd : 0 < d) (hroot : Polynomial.aeval X Φ = μ X * Polynomial.aeval X Ψ) (hdeg : ∀ (M : IntermediateField K L) (c : M), (Φ.map (algebraMap K M) - Polynomial.C c * Ψ.map (algebraMap K M)).natDegree = d) : FiniteDimensional μ.fieldRange L ∧ Module.finrank μ.fieldRange L ≤ d :=
  WeilPairingDEGN.finrank_fieldRange_le X Y hgen A B hA hB hY μ ι hιX hιY hιμ Φ Ψ hd hroot hdeg
end P2MW.S_IntermediateField_finrank_fieldRange_le_of_adjoin_pair_eq_top
end

-- Theorems/Thm_IntermediateField_finrank_fieldRange_le_of_adjoin_pair_eq_top.lean
section
theorem IntermediateField.finrank_fieldRange_le_of_adjoin_pair_eq_top {K L : Type*} [Field K] [Field L] [Algebra K L] (X Y : L) (hgen : IntermediateField.adjoin K {X, Y} = ⊤) (A B : L) (hA : A ∈ IntermediateField.adjoin K {X}) (hB : B ∈ IntermediateField.adjoin K {X}) (hY : Y ^ 2 + A * Y + B = 0) (μ ι : L →ₐ[K] L) (hιX : ι X = X) (hιY : ι Y ^ 2 + A * ι Y + B = 0) (hιμ : ι (μ Y) ≠ μ Y) (Φ Ψ : Polynomial K) {d : ℕ} (hd : 0 < d) (hroot : Polynomial.aeval X Φ = μ X * Polynomial.aeval X Ψ) (hdeg : ∀ (M : IntermediateField K L) (c : M), (Φ.map (algebraMap K M) - Polynomial.C c * Ψ.map (algebraMap K M)).natDegree = d) : FiniteDimensional μ.fieldRange L ∧ Module.finrank μ.fieldRange L ≤ d := by level50_revert_exact @_root_.P2MW.S_IntermediateField_finrank_fieldRange_le_of_adjoin_pair_eq_top.solution
end

#print axioms IntermediateField.finrank_fieldRange_le_of_adjoin_pair_eq_top

-- P2M/Sol/S_WeierstrassCurve_Affine_CoordinateRing_isPrincipal_prod_XYIdeal_zpow_iff.lean
section
namespace P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isPrincipal_prod_XYIdeal_zpow_iff

open WeierstrassCurve WeierstrassCurve.Affine
open scoped nonZeroDivisors

theorem solution {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F} {ι : Type*} (s : Finset ι) (x y : ι → F) (h : ∀ i, W.toAffine.Nonsingular (x i) (y i)) (m : ι → ℤ) : ((∏ i ∈ s, CoordinateRing.XYIdeal' (h i) ^ m i : (FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField)ˣ) : Submodule W.toAffine.CoordinateRing W.toAffine.FunctionField).IsPrincipal ↔ ∑ i ∈ s, m i • Point.some (x i) (y i) (h i) = 0 := by
  rw [← ClassGroup.mk_eq_one_iff, ← Point.toClass_eq_zero, map_sum]
  have key : Additive.toMul (∑ i ∈ s, Point.toClass (m i • Point.some (x i) (y i) (h i))) =
      ClassGroup.mk W.toAffine.FunctionField (∏ i ∈ s, CoordinateRing.XYIdeal' (h i) ^ m i) := by
    rw [map_prod, toMul_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zsmul, toMul_zsmul, map_zpow, Point.toClass_some]
    rfl
  rw [← key]
  exact Additive.toMul.eq_symm_apply.symm
end P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isPrincipal_prod_XYIdeal_zpow_iff
end

-- Theorems/Thm_WeierstrassCurve_Affine_CoordinateRing_isPrincipal_prod_XYIdeal_zpow_iff.lean
section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped nonZeroDivisors
theorem WeierstrassCurve.Affine.CoordinateRing.isPrincipal_prod_XYIdeal_zpow_iff {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F} {ι : Type*} (s : Finset ι) (x y : ι → F) (h : ∀ i, W.toAffine.Nonsingular (x i) (y i)) (m : ι → ℤ) : ((∏ i ∈ s, CoordinateRing.XYIdeal' (h i) ^ m i : (FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField)ˣ) : Submodule W.toAffine.CoordinateRing W.toAffine.FunctionField).IsPrincipal ↔ ∑ i ∈ s, m i • Point.some (x i) (y i) (h i) = 0 := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isPrincipal_prod_XYIdeal_zpow_iff.solution
end

#print axioms WeierstrassCurve.Affine.CoordinateRing.isPrincipal_prod_XYIdeal_zpow_iff

-- P2M/Sol/S_IsDedekindDomain_HeightOneSpectrum_valuation_eq_exp_neg_count.lean
section
namespace P2MW.S_IsDedekindDomain_HeightOneSpectrum_valuation_eq_exp_neg_count

open scoped nonZeroDivisors

theorem solution {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (v : IsDedekindDomain.HeightOneSpectrum R) {x : K} (hx : x ≠ 0) : v.valuation K x = WithZero.exp (-FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x)) := by
  classical
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq R⁰ x
  have hr : r ≠ 0 := by
    rintro rfl
    exact hx (by simp)
  have hs : (s : R) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_mk',
    IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg _ hr,
    IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg _ hs]
  have hx' : FractionalIdeal.spanSingleton R⁰ (IsLocalization.mk' K r s) =
      ((Ideal.span {r} : Ideal R) : FractionalIdeal R⁰ K) *
        ((Ideal.span {(s : R)} : Ideal R) : FractionalIdeal R⁰ K)⁻¹ := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.spanSingleton_mul_spanSingleton,
      IsFractionRing.mk'_eq_div, div_eq_mul_inv]
  have hr' : ((Ideal.span {r} : Ideal R) : FractionalIdeal R⁰ K) ≠ 0 := by
    rwa [Ne, FractionalIdeal.coeIdeal_eq_zero, Ideal.span_singleton_eq_bot]
  have hs' : ((Ideal.span {(s : R)} : Ideal R) : FractionalIdeal R⁰ K) ≠ 0 := by
    rwa [Ne, FractionalIdeal.coeIdeal_eq_zero, Ideal.span_singleton_eq_bot]
  rw [hx', FractionalIdeal.count_mul K v hr' (inv_ne_zero hs'), FractionalIdeal.count_inv,
    FractionalIdeal.count_coe K v (by rwa [Ne, Ideal.span_singleton_eq_bot] : Ideal.span {r} ≠ ⊥),
    FractionalIdeal.count_coe K v
      (by rwa [Ne, Ideal.span_singleton_eq_bot] : Ideal.span {(s : R)} ≠ ⊥),
    ← WithZero.exp_sub]
  congr 1
  ring
end P2MW.S_IsDedekindDomain_HeightOneSpectrum_valuation_eq_exp_neg_count
end

-- Theorems/Thm_IsDedekindDomain_HeightOneSpectrum_valuation_eq_exp_neg_count.lean
section
open scoped nonZeroDivisors
theorem IsDedekindDomain.HeightOneSpectrum.valuation_eq_exp_neg_count {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (v : IsDedekindDomain.HeightOneSpectrum R) {x : K} (hx : x ≠ 0) : v.valuation K x = WithZero.exp (-FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x)) := by level50_revert_exact @_root_.P2MW.S_IsDedekindDomain_HeightOneSpectrum_valuation_eq_exp_neg_count.solution
end

#print axioms IsDedekindDomain.HeightOneSpectrum.valuation_eq_exp_neg_count

-- P2M/Sol/S_WeierstrassCurve_Affine_CoordinateRing_natDegree_norm_eq_finsum_count.lean
section
namespace P2MW.S_WeierstrassCurve_Affine_CoordinateRing_natDegree_norm_eq_finsum_count

p2m_open "IsDedekindDomain P2MW.S_WeierstrassCurve_Affine_CoordinateRing_natDegree_norm_eq_finsum_count.IsDedekindDomain Module"

namespace IsDedekindDomain
p2m_export "IsDedekindDomain" "HeightOneSpectrum.quotientEquivPiOfProdEq quotientEquivPiOfProdEq mk HeightOneSpectrum"
p2m_open "IsDedekindDomain"

variable (K : Type*) {R : Type*} [Field K] [CommRing R] [IsDedekindDomain R] [Algebra K R]

section Filtration

variable {P : Ideal R} [P.IsPrime]

theorem finrank_quotient_pow_succ (hP : P ≠ ⊥) (c : ℕ) [Module.Finite K (R ⧸ P ^ (c + 1))] :
    finrank K (R ⧸ P ^ (c + 1)) = finrank K (R ⧸ P ^ c) + finrank K (R ⧸ P) := by
  obtain ⟨a, ha, ha'⟩ := SetLike.exists_of_lt (Ideal.pow_succ_lt_pow hP c)

  let π : (R ⧸ P ^ (c + 1)) →ₐ[K] R ⧸ P ^ c :=
    Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right c.le_succ)
  have hπ : Function.Surjective π := fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ y, rfl⟩

  let m : (R ⧸ P) →ₗ[R] R ⧸ P ^ (c + 1) :=
    Submodule.liftQ P ((Submodule.mkQ (P ^ (c + 1))) ∘ₗ LinearMap.mulLeft R a) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, pow_succ]
      exact Ideal.mul_mem_mul ha hx)
  have hm_mk : ∀ x : R, m (Ideal.Quotient.mk P x) = Ideal.Quotient.mk (P ^ (c + 1)) (a * x) :=
    fun _ => rfl
  have hm : Function.Injective (m.restrictScalars K) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, hm_mk,
      Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_prime_of_mul_mem_pow hP ha' hx)
  have hrange : LinearMap.range (m.restrictScalars K) = LinearMap.ker π.toLinearMap := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, Ideal.Quotient.factorₐ_apply_mk,
      Ideal.Quotient.eq_zero_iff_mem, LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [LinearMap.restrictScalars_apply, hm_mk, Ideal.Quotient.eq] at hy
      have := sub_mem (Ideal.mul_mem_right y _ ha) (Ideal.pow_le_pow_right c.le_succ hy)
      rwa [sub_sub_cancel] at this
    · intro hx
      obtain ⟨d, e, he, hde⟩ := Ideal.exists_mul_add_mem_pow_succ hP a x ha ha' hx
      refine ⟨Ideal.Quotient.mk P d, ?_⟩
      rw [LinearMap.restrictScalars_apply, hm_mk, Ideal.Quotient.eq, ← hde]
      simpa using he
  rw [← (LinearMap.finrank_range_add_finrank_ker π.toLinearMap), LinearMap.range_eq_top.mpr hπ,
    finrank_top, ← hrange, LinearMap.finrank_range_of_inj hm]

theorem finrank_quotient_pow (hP : P ≠ ⊥) :
    ∀ (c : ℕ) [Module.Finite K (R ⧸ P ^ c)], finrank K (R ⧸ P ^ c) = c * finrank K (R ⧸ P)
  | 0, _ => by
    have : Subsingleton (R ⧸ P ^ 0) :=
      Ideal.Quotient.subsingleton_iff.mpr ((pow_zero P).trans Ideal.one_eq_top)
    rw [zero_mul, finrank_zero_of_subsingleton]
  | c + 1, _ => by
    have : Module.Finite K (R ⧸ P ^ c) := Module.Finite.of_surjective
      (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right c.le_succ) :
        (R ⧸ P ^ (c + 1)) →ₐ[K] R ⧸ P ^ c).toLinearMap
      (fun x => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact ⟨Ideal.Quotient.mk _ y, rfl⟩)
    rw [finrank_quotient_pow_succ K hP c, finrank_quotient_pow hP c, add_mul, one_mul]

end Filtration

open scoped Classical in

theorem finrank_quotient_eq_finsum {I : Ideal R} (hI : I ≠ ⊥) [Module.Finite K (R ⧸ I)] :
    finrank K (R ⧸ I) = ∑ᶠ v : HeightOneSpectrum R,
      (Associates.mk v.asIdeal).count (Associates.mk I).factors * finrank K (R ⧸ v.asIdeal) := by
  set c : HeightOneSpectrum R → ℕ := fun v => (Associates.mk v.asIdeal).count (Associates.mk I).factors
    with hc
  set T := (Ideal.finite_factors hI).toFinset with hT
  have hcT : ∀ v, c v ≠ 0 → v ∈ T := fun v hv =>
    (Ideal.finite_factors hI).mem_toFinset.mpr ((Associates.count_ne_zero_iff_dvd hI v.irreducible).mp hv)

  have hprod : ∏ v : T, (v : HeightOneSpectrum R).asIdeal ^ c v = I := by
    rw [Finset.prod_coe_sort T fun v => v.asIdeal ^ c v, ← Ideal.finprod_heightOneSpectrum_factorization hI]
    refine (finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_).symm
    refine hcT v fun h0 => hv ?_
    simp only [h0, pow_zero]

  let e : (R ⧸ I) ≃ₐ[K] ∀ v : T, R ⧸ (v : HeightOneSpectrum R).asIdeal ^ c v :=
    AlgEquiv.ofRingEquiv (f := HeightOneSpectrum.quotientEquivPiOfProdEq I (fun v : T => v.1) (fun v => c v)
      (fun _ _ h => Subtype.coe_injective.ne h) hprod) (fun _ => rfl)
  have : Module.Finite K (∀ v : T, R ⧸ (v : HeightOneSpectrum R).asIdeal ^ c v) :=
    Module.Finite.equiv e.toLinearEquiv
  have hφ : ∀ v : T, Function.Surjective
      (LinearMap.proj (R := K) (φ := fun w : T => R ⧸ (w : HeightOneSpectrum R).asIdeal ^ c w) v) :=
    fun v => LinearMap.proj_surjective v
  have : ∀ v : T, Module.Finite K (R ⧸ (v : HeightOneSpectrum R).asIdeal ^ c v) := fun v =>
    Module.Finite.of_surjective _ (hφ v)
  rw [e.toLinearEquiv.finrank_eq,
    finsum_eq_sum_of_support_subset _ (s := T) fun v hv =>
      hcT v (left_ne_zero_of_mul (Function.mem_support.mp hv))]
  calc finrank K (∀ v : T, R ⧸ (v : HeightOneSpectrum R).asIdeal ^ c v)
      = ∑ v : T, finrank K (R ⧸ (v : HeightOneSpectrum R).asIdeal ^ c v) :=
        Module.finrank_pi_fintype K
    _ = ∑ v : T, c v * finrank K (R ⧸ (v : HeightOneSpectrum R).asIdeal) :=
        Finset.sum_congr rfl fun v _ => finrank_quotient_pow K v.1.ne_bot (c v)
    _ = ∑ v ∈ T, c v * finrank K (R ⧸ v.asIdeal) :=
        Finset.sum_coe_sort T fun v => c v * finrank K (R ⧸ v.asIdeal)

open scoped Classical in

theorem finrank_quotient_eq_finsum_of_isAlgClosed [IsAlgClosed K] {I : Ideal R} (hI : I ≠ ⊥)
    [Module.Finite K (R ⧸ I)] :
    finrank K (R ⧸ I) =
      ∑ᶠ v : HeightOneSpectrum R, (Associates.mk v.asIdeal).count (Associates.mk I).factors := by
  rw [finrank_quotient_eq_finsum K hI]
  refine finsum_congr fun v => ?_
  by_cases hv : (Associates.mk v.asIdeal).count (Associates.mk I).factors = 0
  · rw [hv, zero_mul]
  · have hle : I ≤ v.asIdeal :=
      Ideal.le_of_dvd ((Associates.count_ne_zero_iff_dvd hI v.irreducible).mp hv)
    have : Module.Finite K (R ⧸ v.asIdeal) := Module.Finite.of_surjective
      (Ideal.Quotient.factorₐ K hle : (R ⧸ I) →ₐ[K] R ⧸ v.asIdeal).toLinearMap
      (fun x => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact ⟨Ideal.Quotient.mk _ y, rfl⟩)
    have : Algebra.IsIntegral K (R ⧸ v.asIdeal) := Algebra.IsIntegral.of_finite K _
    rw [← (LinearEquiv.ofBijective (Algebra.linearMap K (R ⧸ v.asIdeal))
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K))).finrank_eq, Module.finrank_self,
      mul_one]

end IsDedekindDomain

namespace WeierstrassCurve
p2m_export "WeierstrassCurve" "Affine Affine.CoordinateRing mk IsIntegral toAffine Affine.Point"
namespace Affine
p2m_export "WeierstrassCurve.Affine" "CoordinateRing FunctionField Point CoordinateRing.basis"
namespace CoordinateRing
p2m_export "WeierstrassCurve.Affine.CoordinateRing" "mk"
p2m_open "WeierstrassCurve.Affine.CoordinateRing WeierstrassCurve.Affine WeierstrassCurve"

open scoped nonZeroDivisors Polynomial
p2m_open "IsDedekindDomain P2MW.S_WeierstrassCurve_Affine_CoordinateRing_natDegree_norm_eq_finsum_count.IsDedekindDomain"

variable {K : Type*} [Field K] [IsAlgClosed K] (W : Affine K) [IsDedekindDomain W.CoordinateRing]

open scoped Classical in

theorem natDegree_norm_eq_finsum_count_aux {a : W.CoordinateRing} (ha : a ≠ 0) :
    ((Algebra.norm K[X] a).natDegree : ℤ) =
      ∑ᶠ v : HeightOneSpectrum W.CoordinateRing, FractionalIdeal.count W.FunctionField v
        (FractionalIdeal.spanSingleton W.CoordinateRing⁰
          (algebraMap W.CoordinateRing W.FunctionField a)) := by
  have hI : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have : Module.Finite K (W.CoordinateRing ⧸ Ideal.span {a}) :=
    Module.Finite.equiv
      ((Ideal.quotientEquivPiSpan (Ideal.span {a}) (CoordinateRing.basis W) hI).restrictScalars K).symm
  have hfin : Function.HasFiniteSupport fun v : HeightOneSpectrum W.CoordinateRing =>
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors :=
    (Ideal.finite_factors hI).subset fun v hv =>
      (Associates.count_ne_zero_iff_dvd hI v.irreducible).mp (Function.mem_support.mp hv)
  have hcast := map_finsum (Nat.castAddMonoidHom ℤ) hfin
  rw [Nat.coe_castAddMonoidHom] at hcast
  rw [← finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) ha,
    finrank_quotient_eq_finsum_of_isAlgClosed K hI, hcast]
  refine finsum_congr fun v => ?_
  rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe _ _ hI]

end WeierstrassCurve.Affine.CoordinateRing

open scoped nonZeroDivisors

theorem solution {K : Type*} [Field K] [IsAlgClosed K] (W : WeierstrassCurve K) [IsDedekindDomain W.toAffine.CoordinateRing] {a : W.toAffine.CoordinateRing} (ha : a ≠ 0) : ((Algebra.norm (Polynomial K) a).natDegree : ℤ) = ∑ᶠ v : IsDedekindDomain.HeightOneSpectrum W.toAffine.CoordinateRing, FractionalIdeal.count W.toAffine.FunctionField v (FractionalIdeal.spanSingleton W.toAffine.CoordinateRing⁰ (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a)) :=
  WeierstrassCurve.Affine.CoordinateRing.natDegree_norm_eq_finsum_count_aux W.toAffine ha
end P2MW.S_WeierstrassCurve_Affine_CoordinateRing_natDegree_norm_eq_finsum_count
end

-- Theorems/Thm_WeierstrassCurve_Affine_CoordinateRing_natDegree_norm_eq_finsum_count.lean
section
open scoped nonZeroDivisors
theorem WeierstrassCurve.Affine.CoordinateRing.natDegree_norm_eq_finsum_count {K : Type*} [Field K] [IsAlgClosed K] (W : WeierstrassCurve K) [IsDedekindDomain W.toAffine.CoordinateRing] {a : W.toAffine.CoordinateRing} (ha : a ≠ 0) : ((Algebra.norm (Polynomial K) a).natDegree : ℤ) = ∑ᶠ v : IsDedekindDomain.HeightOneSpectrum W.toAffine.CoordinateRing, FractionalIdeal.count W.toAffine.FunctionField v (FractionalIdeal.spanSingleton W.toAffine.CoordinateRing⁰ (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a)) := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_Affine_CoordinateRing_natDegree_norm_eq_finsum_count.solution
end

#print axioms WeierstrassCurve.Affine.CoordinateRing.natDegree_norm_eq_finsum_count

-- P2M/Sol/S_Valuation_eq_comap_of_valuationSubring_le_comap.lean
section
namespace P2MW.S_Valuation_eq_comap_of_valuationSubring_le_comap

open scoped WithZero

namespace Valuation
p2m_export "Valuation" "valuationSubring ext mem_valuationSubring_iff comap_apply ne_zero_iff IsNontrivial comap IsEquiv isEquiv_iff_valuationSubring"
p2m_open "Valuation"

variable {L : Type*} [Field L]

theorem eq_of_valuationSubring_eq_aux (v w : Valuation L ℤᵐ⁰)
    (hv : Function.Surjective v) (hw : Function.Surjective w)
    (h : v.valuationSubring = w.valuationSubring) : v = w := by
  have heq : v.IsEquiv w := (Valuation.isEquiv_iff_valuationSubring _ _).mpr h

  obtain ⟨π, hπ⟩ := hv (WithZero.exp (-1))
  obtain ⟨ρ, hρ⟩ := hw (WithZero.exp (-1))
  have hπ0 : π ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hρ0 : ρ ≠ 0 := fun h0 => by rw [h0, map_zero] at hρ; exact WithZero.exp_ne_zero hρ.symm

  have hwπ : w π = WithZero.exp (-1) := by
    have hwπ1 : w π < 1 := heq.lt_one_iff_lt_one.mp (by rw [hπ]; decide)
    have hwπ0 : w π ≠ 0 := (w.ne_zero_iff).mpr hπ0

    have hle : w π ≤ w ρ := by
      rw [hρ, ← WithZero.exp_log hwπ0, WithZero.exp_le_exp]
      have : WithZero.log (w π) < 0 := by
        rw [← WithZero.exp_lt_exp, WithZero.exp_log hwπ0]; exact hwπ1
      omega

    have hvle : v π ≤ v ρ := heq.le_iff_le.mpr hle
    have hvρ1 : v ρ < 1 := heq.lt_one_iff_lt_one.mpr (by rw [hρ]; decide)
    have hvρ0 : v ρ ≠ 0 := (v.ne_zero_iff).mpr hρ0
    have hvρ : v ρ = v π := by
      rw [hπ] at hvle ⊢
      rw [← WithZero.exp_log hvρ0, WithZero.exp_le_exp] at hvle
      rw [← WithZero.exp_log hvρ0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hvρ1
      rw [← WithZero.exp_log hvρ0, WithZero.exp_inj]
      omega
    rw [← hρ]
    exact (heq.eq_iff.mp hvρ).symm

  ext x
  by_cases hx : x = 0
  · simp [hx]
  have hvx0 : v x ≠ 0 := (v.ne_zero_iff).mpr hx
  set k := WithZero.log (v x) with hk
  have hvx : v x = v (π ^ (-k)) := by
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one, neg_neg, hk,
      WithZero.exp_log hvx0]
  have hwx : w x = w (π ^ (-k)) := heq.eq_iff.mp hvx
  rw [hwx, map_zpow₀, hwπ, hvx, map_zpow₀, hπ]

lemma valuationSubring_comap {L' : Type*} [Field L'] (v : Valuation L' ℤᵐ⁰) (σ : L →+* L') :
    (v.comap σ).valuationSubring = v.valuationSubring.comap σ := by
  ext x
  rw [mem_valuationSubring_iff, ValuationSubring.mem_comap, mem_valuationSubring_iff, comap_apply]

theorem eq_comap_of_valuationSubring_le_comap_aux {L' : Type*} [Field L'] {v : Valuation L' ℤᵐ⁰}
    {w : Valuation L ℤᵐ⁰} (hv : Function.Surjective v) (hw : Function.Surjective w) (σ : L ≃+* L')
    (hle : w.valuationSubring ≤ v.valuationSubring.comap σ.toRingHom) : w = v.comap σ.toRingHom := by
  have hvσ : Function.Surjective (v.comap σ.toRingHom) := fun γ => by
    obtain ⟨y, hy⟩ := hv γ
    exact ⟨σ.symm y, by rw [comap_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply, hy]⟩
  have : w.IsNontrivial := by
    obtain ⟨π, hπ⟩ := hw (WithZero.exp (-1))
    exact ⟨π, by rw [hπ]; exact ⟨WithZero.exp_ne_zero, by decide⟩⟩
  have hne : (v.comap σ.toRingHom).valuationSubring ≠ ⊤ := by
    obtain ⟨x, hx⟩ := hvσ (WithZero.exp 1)
    intro h
    have hx' : x ∈ (v.comap σ.toRingHom).valuationSubring := h ▸ ValuationSubring.mem_top x
    rw [mem_valuationSubring_iff, hx] at hx'
    exact absurd hx' (by decide)
  rw [← valuationSubring_comap] at hle
  exact eq_of_valuationSubring_eq_aux w _ hw hvσ (ValuationSubring.eq_of_le_of_ne_top _ hle hne)

end Valuation

theorem solution {L L' : Type*} [Field L] [Field L'] {v : Valuation L' (WithZero (Multiplicative ℤ))} {w : Valuation L (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v) (hw : Function.Surjective w) (σ : L ≃+* L') (hle : w.valuationSubring ≤ v.valuationSubring.comap σ.toRingHom) : w = v.comap σ.toRingHom :=
  Valuation.eq_comap_of_valuationSubring_le_comap_aux hv hw σ hle
end P2MW.S_Valuation_eq_comap_of_valuationSubring_le_comap
end

-- Theorems/Thm_Valuation_eq_comap_of_valuationSubring_le_comap.lean
section
theorem Valuation.eq_comap_of_valuationSubring_le_comap {L L' : Type*} [Field L] [Field L'] {v : Valuation L' (WithZero (Multiplicative ℤ))} {w : Valuation L (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v) (hw : Function.Surjective w) (σ : L ≃+* L') (hle : w.valuationSubring ≤ v.valuationSubring.comap σ.toRingHom) : w = v.comap σ.toRingHom := by level50_revert_exact @_root_.P2MW.S_Valuation_eq_comap_of_valuationSubring_le_comap.solution
end

#print axioms Valuation.eq_comap_of_valuationSubring_le_comap

-- P2M/Sol/S_WeierstrassCurve_Affine_FunctionField_exists_valuation_eq_exp_natDegree_norm.lean
section
namespace P2MW.S_WeierstrassCurve_Affine_FunctionField_exists_valuation_eq_exp_natDegree_norm

open scoped Polynomial.Bivariate WithZero nonZeroDivisors
p2m_open "Polynomial Polynomial.Bivariate.Polynomial"

namespace WeierstrassCurve
p2m_export "WeierstrassCurve" "Affine mk Affine.FunctionField toAffine Affine.Point"
namespace Affine
p2m_export "WeierstrassCurve.Affine" "CoordinateRing FunctionField Point CoordinateRing.basis"
p2m_open "WeierstrassCurve.Affine WeierstrassCurve"

variable {K : Type*} [Field K] (W : Affine K)

namespace CoordinateRing
p2m_export "WeierstrassCurve.Affine.CoordinateRing" "mk degree_norm_smul_basis exists_smul_basis_eq"
p2m_open "WeierstrassCurve.Affine.CoordinateRing"

lemma norm_ne_zero {f : W.CoordinateRing} (hf : f ≠ 0) : Algebra.norm K[X] f ≠ 0 :=
  (Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis W)).mpr hf

open scoped Classical in

noncomputable def valuationInftyDef (f : W.CoordinateRing) : ℤᵐ⁰ :=
  if f = 0 then 0 else WithZero.exp ((Algebra.norm K[X] f).natDegree : ℤ)

lemma degree_norm_add_le (f g : W.CoordinateRing) :
    (Algebra.norm K[X] (f + g)).degree ≤
      max (Algebra.norm K[X] f).degree (Algebra.norm K[X] g).degree := by
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq f
  obtain ⟨p', q', rfl⟩ := exists_smul_basis_eq g
  have : p • (1 : W.CoordinateRing) + q • mk W Y + (p' • 1 + q' • mk W Y) =
      (p + p') • 1 + (q + q') • mk W Y := by
    rw [add_smul, add_smul]; abel
  rw [this, degree_norm_smul_basis, degree_norm_smul_basis, degree_norm_smul_basis]
  refine max_le ?_ ?_
  · rcases le_max_iff.mp (degree_add_le p p') with h | h
    · exact le_max_of_le_left (le_max_of_le_left (nsmul_le_nsmul_right h 2))
    · exact le_max_of_le_right (le_max_of_le_left (nsmul_le_nsmul_right h 2))
  · rcases le_max_iff.mp (degree_add_le q q') with h | h
    · exact le_max_of_le_left (le_max_of_le_right
        (add_le_add_left (nsmul_le_nsmul_right h 2) 3))
    · exact le_max_of_le_right (le_max_of_le_right
        (add_le_add_left (nsmul_le_nsmul_right h 2) 3))

noncomputable def valuationInftyInt : Valuation W.CoordinateRing ℤᵐ⁰ where
  toFun := valuationInftyDef W
  map_zero' := if_pos rfl
  map_one' := by
    simp [valuationInftyDef]
  map_mul' f g := by
    classical
    by_cases hf : f = 0
    · simp [valuationInftyDef, hf]
    by_cases hg : g = 0
    · simp [valuationInftyDef, hg]
    simp only [valuationInftyDef, if_neg hf, if_neg hg, if_neg (mul_ne_zero hf hg), map_mul,
      natDegree_mul (norm_ne_zero W hf) (norm_ne_zero W hg), Nat.cast_add, WithZero.exp_add]
  map_add_le_max' f g := by
    classical
    by_cases hfg : f + g = 0
    · simp [valuationInftyDef, hfg]
    by_cases hf : f = 0
    · simp [valuationInftyDef, hf]
    by_cases hg : g = 0
    · simp [valuationInftyDef, hg]
    simp only [valuationInftyDef, if_neg hf, if_neg hg, if_neg hfg, le_max_iff,
      WithZero.exp_le_exp, Nat.cast_le]
    have h := degree_norm_add_le W f g
    rw [degree_eq_natDegree (norm_ne_zero W hfg), degree_eq_natDegree (norm_ne_zero W hf),
      degree_eq_natDegree (norm_ne_zero W hg)] at h
    rcases le_max_iff.mp h with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)

lemma valuationInftyInt_apply (f : W.CoordinateRing) :
    valuationInftyInt W f = valuationInftyDef W f := rfl

lemma nonZeroDivisors_le_supp_primeCompl :
    W.CoordinateRing⁰ ≤ (valuationInftyInt W).supp.primeCompl := fun _ hs => by
  simp [valuationInftyInt_apply, valuationInftyDef, nonZeroDivisors.ne_zero hs]

end CoordinateRing

noncomputable def valuationInfty : Valuation W.FunctionField ℤᵐ⁰ :=
  (CoordinateRing.valuationInftyInt W).extendToLocalization
    (CoordinateRing.nonZeroDivisors_le_supp_primeCompl W) W.FunctionField

lemma valuationInfty_algebraMap (f : W.CoordinateRing) :
    valuationInfty W (algebraMap W.CoordinateRing W.FunctionField f) =
      CoordinateRing.valuationInftyDef W f :=
  Valuation.extendToLocalization_apply_map_apply ..

lemma valuationInfty_algebraMap_of_ne_zero {f : W.CoordinateRing} (hf : f ≠ 0) :
    valuationInfty W (algebraMap W.CoordinateRing W.FunctionField f) =
      WithZero.exp ((Algebra.norm K[X] f).natDegree : ℤ) := by
  rw [valuationInfty_algebraMap, CoordinateRing.valuationInftyDef, if_neg hf]

end WeierstrassCurve.Affine

theorem solution {K : Type*} [Field K] (W : WeierstrassCurve K) : ∃ v : Valuation W.toAffine.FunctionField (WithZero (Multiplicative ℤ)), ∀ f : W.toAffine.CoordinateRing, f ≠ 0 → v (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField f) = WithZero.exp ((Algebra.norm (Polynomial K) f).natDegree : ℤ) :=
  ⟨WeierstrassCurve.Affine.valuationInfty W.toAffine, fun _ hf =>
    WeierstrassCurve.Affine.valuationInfty_algebraMap_of_ne_zero W.toAffine hf⟩
end P2MW.S_WeierstrassCurve_Affine_FunctionField_exists_valuation_eq_exp_natDegree_norm
end

-- Theorems/Thm_WeierstrassCurve_Affine_FunctionField_exists_valuation_eq_exp_natDegree_norm.lean
section
theorem WeierstrassCurve.Affine.FunctionField.exists_valuation_eq_exp_natDegree_norm {K : Type*} [Field K] (W : WeierstrassCurve K) : ∃ v : Valuation W.toAffine.FunctionField (WithZero (Multiplicative ℤ)), ∀ f : W.toAffine.CoordinateRing, f ≠ 0 → v (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField f) = WithZero.exp ((Algebra.norm (Polynomial K) f).natDegree : ℤ) := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_Affine_FunctionField_exists_valuation_eq_exp_natDegree_norm.solution
end

#print axioms WeierstrassCurve.Affine.FunctionField.exists_valuation_eq_exp_natDegree_norm

-- P2M/Sol/S_WeierstrassCurve_Affine_FunctionField_eq_valuationSubring_of_X_not_mem.lean
section
namespace P2MW.S_WeierstrassCurve_Affine_FunctionField_eq_valuationSubring_of_X_not_mem

open scoped Polynomial.Bivariate WithZero nonZeroDivisors
p2m_open "Polynomial Polynomial.Bivariate.Polynomial"

namespace WeierstrassCurve
p2m_export "WeierstrassCurve" "Affine a₃ a₁ Affine.CoordinateRing mk a₄ a₂ a₆ Affine.FunctionField toAffine Affine.Point Affine.CoordinateRing.mk Affine.polynomial"
namespace Affine
p2m_export "WeierstrassCurve.Affine" "CoordinateRing CoordinateRing.smul FunctionField Point CoordinateRing.mk CoordinateRing.exists_smul_basis_eq CoordinateRing.basis polynomial"
p2m_open "WeierstrassCurve.Affine WeierstrassCurve"

variable {K : Type*} [Field K] (W : Affine K)

namespace CoordinateRing
p2m_export "WeierstrassCurve.Affine.CoordinateRing" "smul mk degree_norm_smul_basis exists_smul_basis_eq"
p2m_open "WeierstrassCurve.Affine.CoordinateRing"

lemma natDegree_norm_smul_basis_of_eq_zero (p : K[X]) :
    (Algebra.norm K[X] (p • (1 : W.CoordinateRing) + (0 : K[X]) • mk W Y)).natDegree =
      2 * p.natDegree := by
  by_cases hp : p = 0
  · subst hp
    have : (0 : K[X]) • (1 : W.CoordinateRing) + (0 : K[X]) • mk W Y = 0 := by simp
    rw [this, (Algebra.norm_eq_zero_iff_of_basis (CoordinateRing.basis W)).mpr rfl,
      natDegree_zero]
  · have h := degree_norm_smul_basis (W' := W) p 0
    rw [degree_zero, degree_eq_natDegree hp, two_nsmul, two_nsmul, WithBot.bot_add,
      WithBot.bot_add, max_bot_right] at h
    apply natDegree_eq_of_degree_eq_some
    rw [h, two_mul]
    rfl

lemma natDegree_norm_smul_basis_of_ne_zero (p q : K[X]) (hq : q ≠ 0) :
    (Algebra.norm K[X] (p • (1 : W.CoordinateRing) + q • mk W Y)).natDegree =
      max (2 * p.natDegree) (2 * q.natDegree + 3) := by
  have h := degree_norm_smul_basis (W' := W) p q
  apply natDegree_eq_of_degree_eq_some
  rw [h, degree_eq_natDegree hq]
  by_cases hp : p = 0
  · subst hp
    rw [degree_zero, two_nsmul, WithBot.bot_add, max_bot_left, natDegree_zero, mul_zero,
      Nat.zero_max, two_nsmul, two_mul]
    rfl
  · rw [degree_eq_natDegree hp, two_nsmul, two_nsmul, two_mul, two_mul]
    rfl

lemma mk_Y_mul_mk_Y_add :
    mk W Y * (mk W Y + mk W (C (C W.a₁ * X + C W.a₃))) =
      mk W (C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) := by
  have h : mk W (Y ^ 2 + C (C W.a₁ * X + C W.a₃) * Y) =
      mk W (C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) :=
    AdjoinRoot.mk_eq_mk.mpr ⟨1, by rw [WeierstrassCurve.Affine.polynomial]; ring1⟩
  rw [map_add, map_mul, map_pow] at h
  rw [← h]
  ring

end CoordinateRing

private lemma _root_.Valuation.map_aeval_eq_pow_of_one_lt {K L Γ : Type*} [Field K] [CommRing L]
    [Algebra K L] [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)
    (hK : ∀ c : K, c ≠ 0 → w (algebraMap K L c) = 1) {z : L} (hz : 1 < w z) {p : K[X]}
    (hp : p ≠ 0) : w (aeval z p) = w z ^ p.natDegree := by
  classical
  have hz0 : w z ≠ 0 := ne_of_gt (lt_trans zero_lt_one hz)
  have hterm : ∀ i, w (p.coeff i • z ^ i) = if p.coeff i = 0 then 0 else w z ^ i := by
    intro i
    split_ifs with hc
    · rw [hc, zero_smul, map_zero]
    · rw [Algebra.smul_def, map_mul, map_pow, hK _ hc, one_mul]
  rw [aeval_eq_sum_range]
  have hlc : p.coeff p.natDegree ≠ 0 := mt leadingCoeff_eq_zero.mp hp
  have hn : w (p.coeff p.natDegree • z ^ p.natDegree) = w z ^ p.natDegree := by
    rw [hterm, if_neg hlc]
  rw [← hn]
  apply w.map_sum_eq_of_lt (Finset.self_mem_range_succ _)
  intro i hi
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hi
  have hi' : i < p.natDegree := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi.1) hi.2
  rw [hn, hterm]
  split_ifs
  · exact pow_pos (lt_trans zero_lt_one hz) _
  · exact pow_lt_pow_right₀ hz hi'

namespace FunctionField

lemma algebraMap_mk_C_C (c : K) :
    algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C (C c))) =
      algebraMap K W.FunctionField c := by
  rw [IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField]
  rfl

lemma algebraMap_mk_C (p : K[X]) :
    algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C p)) =
      aeval (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X))) p := by
  have : (algebraMap W.CoordinateRing W.FunctionField).comp ((CoordinateRing.mk W).comp C) =
      (aeval (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X))) :
        K[X] →ₐ[K] W.FunctionField).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
      exact algebraMap_mk_C_C W c
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X]
  exact RingHom.congr_fun this p

section InftyPlace

variable {W}
variable {O : ValuationSubring W.FunctionField}
  (hK : ∀ c : K, algebraMap K W.FunctionField c ∈ O)
  (hx : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)) ∉ O)

include hK in
lemma valuation_algebraMap_K {c : K} (hc : c ≠ 0) :
    O.valuation (algebraMap K W.FunctionField c) = 1 := by
  have hc0 : algebraMap K W.FunctionField c ≠ 0 := by simpa using hc
  refine le_antisymm ((O.valuation_le_one_iff _).mpr (hK c)) ?_
  rw [Valuation.one_le_val_iff _ hc0, ← map_inv₀]
  exact (O.valuation_le_one_iff _).mpr (hK c⁻¹)

include hK hx in

lemma valuation_algebraMap_sq {f : W.CoordinateRing} (hf : f ≠ 0) :
    O.valuation (algebraMap W.CoordinateRing W.FunctionField f) ^ 2 =
      O.valuation (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X))) ^
        (Algebra.norm K[X] f).natDegree := by
  classical

  have hγ1 : 1 < O.valuation
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X))) := by
    rw [← not_le, O.valuation_le_one_iff]; exact hx
  set ι := algebraMap W.CoordinateRing W.FunctionField with hι
  set w := O.valuation with hw
  set γ := w (ι (CoordinateRing.mk W (C X))) with hγ
  set δ := w (ι (CoordinateRing.mk W Y)) with hδdef
  have hK' : ∀ c : K, c ≠ 0 → w (algebraMap K W.FunctionField c) = 1 :=
    fun c hc => valuation_algebraMap_K hK hc

  have hC : ∀ {p : K[X]}, p ≠ 0 → w (ι (CoordinateRing.mk W (C p))) = γ ^ p.natDegree := by
    intro p hp
    rw [hι, algebraMap_mk_C]
    exact w.map_aeval_eq_pow_of_one_lt hK' hγ1 hp
  have hC0 : ∀ p : K[X], w (ι (CoordinateRing.mk W (C p))) ≤ γ ^ p.natDegree := by
    intro p
    by_cases hp : p = 0
    · rw [hp, map_zero, map_zero, map_zero]; exact zero_le
    · exact (hC hp).le

  have hδ : δ ^ 2 = γ ^ 3 := by
    have hrel : w (ι (CoordinateRing.mk W Y)) *
        w (ι (CoordinateRing.mk W Y) + ι (CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃)))) =
        w (ι (CoordinateRing.mk W (C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)))) := by
      rw [← map_add ι, ← map_mul w, ← map_mul ι, CoordinateRing.mk_Y_mul_mk_Y_add]
    have h3 : (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ : K[X]).natDegree = 3 := by
      rw [← one_mul (X ^ 3 : K[X]), ← C_1]; exact natDegree_cubic one_ne_zero
    have hne : (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ : K[X]) ≠ 0 := by
      intro h; rw [h, natDegree_zero] at h3; exact absurd h3 (by norm_num)
    have hd : w (ι (CoordinateRing.mk W (C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)))) =
        γ ^ 3 := by rw [hC hne, h3]
    have hc : w (ι (CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃)))) ≤ γ := by
      refine (hC0 _).trans ?_
      calc γ ^ (C W.a₁ * X + C W.a₃).natDegree ≤ γ ^ 1 :=
            pow_le_pow_right₀ hγ1.le natDegree_linear_le
        _ = γ := pow_one γ
    rw [hd] at hrel
    have hγδ : γ < δ := by
      by_contra hle
      rw [not_lt] at hle
      have h1 : w (ι (CoordinateRing.mk W Y) + ι (CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃))))
          ≤ γ := (w.map_add _ _).trans (max_le hle hc)
      have h2 : γ ^ 3 ≤ γ * γ := hrel ▸ mul_le_mul' hle h1
      have h3 : γ * γ < γ ^ 3 := by rw [← pow_two]; exact pow_lt_pow_right₀ hγ1 (by norm_num)
      exact absurd h2 (not_le.mpr h3)
    have hadd : w (ι (CoordinateRing.mk W Y) + ι (CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃))))
        = δ := w.map_add_eq_of_lt_left (lt_of_le_of_lt hc hγδ)
    rw [hadd, ← pow_two] at hrel
    exact hrel

  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  have hsplit : ι (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) =
      ι (CoordinateRing.mk W (C p)) + ι (CoordinateRing.mk W (C q)) * ι (CoordinateRing.mk W Y) := by
    rw [CoordinateRing.smul, CoordinateRing.smul, mul_one, map_add, map_mul]
  rw [hsplit]
  by_cases hq : q = 0
  · subst hq
    have hp : p ≠ 0 := by rintro rfl; exact hf (by simp)
    rw [CoordinateRing.natDegree_norm_smul_basis_of_eq_zero]
    rw [map_zero, map_zero, map_zero, zero_mul, add_zero, hC hp, ← pow_mul, mul_comm]
  · rw [CoordinateRing.natDegree_norm_smul_basis_of_ne_zero _ _ _ hq]
    have hB : w (ι (CoordinateRing.mk W (C q)) * ι (CoordinateRing.mk W Y)) =
        γ ^ q.natDegree * δ := by rw [map_mul, hC hq]
    have hB2 : (γ ^ q.natDegree * δ) ^ 2 = γ ^ (2 * q.natDegree + 3) := by
      rw [mul_pow, hδ, ← pow_mul, ← pow_add]; ring_nf
    by_cases hp : p = 0
    · subst hp
      rw [map_zero, map_zero, map_zero, zero_add, natDegree_zero, mul_zero, Nat.zero_max, hB,
        hB2]
    · have hA : w (ι (CoordinateRing.mk W (C p))) = γ ^ p.natDegree := hC hp
      have hA2 : (γ ^ p.natDegree) ^ 2 = γ ^ (2 * p.natDegree) := by rw [← pow_mul, mul_comm]
      have hne : w (ι (CoordinateRing.mk W (C p))) ≠
          w (ι (CoordinateRing.mk W (C q)) * ι (CoordinateRing.mk W Y)) := by
        rw [hA, hB]
        intro h
        have h2 := congrArg (· ^ 2) h
        simp only [hA2, hB2] at h2
        have := (pow_right_strictMono₀ hγ1).injective h2
        omega
      rw [w.map_add_of_distinct_val hne, hA, hB]
      rcases le_total (γ ^ p.natDegree) (γ ^ q.natDegree * δ) with h | h
      · rw [max_eq_right h, hB2]
        have h2 : (γ ^ p.natDegree) ^ 2 ≤ (γ ^ q.natDegree * δ) ^ 2 :=
          pow_le_pow_left₀ zero_le h 2
        rw [hA2, hB2, pow_le_pow_iff_right₀ hγ1] at h2
        rw [max_eq_right h2]
      · rw [max_eq_left h, hA2]
        have h2 : (γ ^ q.natDegree * δ) ^ 2 ≤ (γ ^ p.natDegree) ^ 2 :=
          pow_le_pow_left₀ zero_le h 2
        rw [hA2, hB2, pow_le_pow_iff_right₀ hγ1] at h2
        rw [max_eq_left h2]

end InftyPlace

theorem eq_valuationSubring_of_X_not_mem_aux (O : ValuationSubring W.FunctionField)
    (hK : ∀ c : K, algebraMap K W.FunctionField c ∈ O)
    (hx : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)) ∉ O)
    (v : Valuation W.FunctionField ℤᵐ⁰)
    (hv : ∀ f : W.CoordinateRing, f ≠ 0 → v (algebraMap W.CoordinateRing W.FunctionField f) =
      WithZero.exp ((Algebra.norm K[X] f).natDegree : ℤ)) :
    O = v.valuationSubring := by
  classical
  have hγ1 : 1 < O.valuation
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X))) := by
    rw [← not_le, O.valuation_le_one_iff]; exact hx
  have hι : ∀ {f : W.CoordinateRing}, f ≠ 0 →
      algebraMap W.CoordinateRing W.FunctionField f ≠ 0 := fun hf h =>
    hf (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
  ext z
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := W.CoordinateRing) z
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  rw [Valuation.mem_valuationSubring_iff, ← O.valuation_le_one_iff]
  by_cases ha : a = 0
  · subst ha; simp
  rw [map_div₀, map_div₀, hv a ha, hv b hb0,
    div_le_one₀ ((Valuation.pos_iff _).mpr (hι hb0)), div_le_one₀ WithZero.exp_pos,
    WithZero.exp_le_exp, Nat.cast_le, ← pow_le_pow_iff_right₀ hγ1,
    ← valuation_algebraMap_sq hK hx ha, ← valuation_algebraMap_sq hK hx hb0]
  exact ⟨fun h => pow_le_pow_left₀ zero_le h 2,
    fun h => le_of_pow_le_pow_left₀ two_ne_zero zero_le h⟩

end FunctionField

end WeierstrassCurve.Affine

theorem solution {K : Type*} [Field K] (W : WeierstrassCurve K) (O : ValuationSubring W.toAffine.FunctionField) (hK : ∀ c : K, algebraMap K W.toAffine.FunctionField c ∈ O) (hX : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (Polynomial.C Polynomial.X)) ∉ O) (v : Valuation W.toAffine.FunctionField (WithZero (Multiplicative ℤ))) (hv : ∀ f : W.toAffine.CoordinateRing, f ≠ 0 → v (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField f) = WithZero.exp ((Algebra.norm (Polynomial K) f).natDegree : ℤ)) : O = v.valuationSubring :=
  WeierstrassCurve.Affine.FunctionField.eq_valuationSubring_of_X_not_mem_aux W.toAffine O hK hX v hv
end P2MW.S_WeierstrassCurve_Affine_FunctionField_eq_valuationSubring_of_X_not_mem
end

-- Theorems/Thm_WeierstrassCurve_Affine_FunctionField_eq_valuationSubring_of_X_not_mem.lean
section
theorem WeierstrassCurve.Affine.FunctionField.eq_valuationSubring_of_X_not_mem {K : Type*} [Field K] (W : WeierstrassCurve K) (O : ValuationSubring W.toAffine.FunctionField) (hK : ∀ c : K, algebraMap K W.toAffine.FunctionField c ∈ O) (hX : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (Polynomial.C Polynomial.X)) ∉ O) (v : Valuation W.toAffine.FunctionField (WithZero (Multiplicative ℤ))) (hv : ∀ f : W.toAffine.CoordinateRing, f ≠ 0 → v (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField f) = WithZero.exp ((Algebra.norm (Polynomial K) f).natDegree : ℤ)) : O = v.valuationSubring := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_Affine_FunctionField_eq_valuationSubring_of_X_not_mem.solution
end

#print axioms WeierstrassCurve.Affine.FunctionField.eq_valuationSubring_of_X_not_mem

-- P2M/Sol/S_WeierstrassCurve_Affine_FunctionField_exists_eq_algebraMap_of_valuation_eq_one.lean
section
namespace P2MW.S_WeierstrassCurve_Affine_FunctionField_exists_eq_algebraMap_of_valuation_eq_one

p2m_open "Polynomial WeierstrassCurve P2MW.S_WeierstrassCurve_Affine_FunctionField_exists_eq_algebraMap_of_valuation_eq_one.WeierstrassCurve WeierstrassCurve.Affine P2MW.S_WeierstrassCurve_Affine_FunctionField_exists_eq_algebraMap_of_valuation_eq_one.WeierstrassCurve.Affine"
open scoped Polynomial.Bivariate nonZeroDivisors

namespace WeierstrassCurve
p2m_export "WeierstrassCurve" "Affine map Affine.CoordinateRing mk toAffine Affine.Point"
namespace Affine
p2m_export "WeierstrassCurve.Affine" "CoordinateRing.smul_basis_eq_zero CoordinateRing.XClass_ne_zero CoordinateRing.norm_smul_basis CoordinateRing CoordinateRing.smul map FunctionField Point CoordinateRing.mk CoordinateRing.degree_norm_smul_basis CoordinateRing.exists_smul_basis_eq CoordinateRing.XClass"
namespace CoordinateRing
p2m_export "WeierstrassCurve.Affine.CoordinateRing" "smul_basis_eq_zero XClass_ne_zero norm_smul_basis smul mk map degree_norm_smul_basis exists_smul_basis_eq XClass"
namespace DetInfra
p2m_open "WeierstrassCurve.Affine.CoordinateRing WeierstrassCurve.Affine WeierstrassCurve"

theorem isUnit_iff_eq_algebraMap' {F : Type*} [Field F] {W : WeierstrassCurve F} (f : W.toAffine.CoordinateRing) :
    IsUnit f ↔ ∃ c : F, c ≠ 0 ∧ f = algebraMap F W.toAffine.CoordinateRing c := by
  constructor
  · intro hf
    obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
    have hnu : IsUnit (Algebra.norm F[X] (p • (1 : W.toAffine.CoordinateRing) +
        q • CoordinateRing.mk W.toAffine Y)) := hf.map _
    have hdeg := Polynomial.degree_eq_zero_of_isUnit hnu
    rw [CoordinateRing.degree_norm_smul_basis] at hdeg
    have hq : q = 0 := by
      by_contra hq
      have h3 : (2 • q.degree + 3 : WithBot ℕ) = ((2 * q.natDegree + 3 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hq]
        norm_cast
      have hle : ((2 * q.natDegree + 3 : ℕ) : WithBot ℕ) ≤ (0 : WithBot ℕ) := by
        rw [← h3, ← hdeg]
        exact le_max_right _ _
      have hle' : 2 * q.natDegree + 3 ≤ 0 := by exact_mod_cast hle
      omega
    subst hq
    rw [zero_smul, add_zero] at hnu ⊢
    have hnp : Algebra.norm F[X] (p • (1 : W.toAffine.CoordinateRing)) = p ^ 2 := by
      have := CoordinateRing.norm_smul_basis (W' := W.toAffine) p 0
      rw [zero_smul, add_zero] at this
      rw [this]
      ring
    rw [hnp, isUnit_pow_iff two_ne_zero, Polynomial.isUnit_iff] at hnu
    obtain ⟨c, hc, rfl⟩ := hnu
    refine ⟨c, hc.ne_zero, ?_⟩
    rw [CoordinateRing.smul, mul_one]
    rfl
  · rintro ⟨c, hc, rfl⟩
    exact (IsUnit.mk0 c hc).map _

theorem XClass_not_isUnit {F : Type*} [Field F] {W : WeierstrassCurve F} (x : F) :
    ¬IsUnit (CoordinateRing.XClass W.toAffine x) := by
  rw [isUnit_iff_eq_algebraMap']
  rintro ⟨c, -, hc⟩

  have h1 : (X - C x - C c) • (1 : W.toAffine.CoordinateRing) + (0 : F[X]) • CoordinateRing.mk W.toAffine Y = 0 := by
    rw [zero_smul, add_zero, sub_smul, CoordinateRing.smul, mul_one, CoordinateRing.smul, mul_one,
      sub_eq_zero]
    exact hc
  have := (CoordinateRing.smul_basis_eq_zero h1).1
  have h2 := congrArg Polynomial.natDegree this
  rw [sub_sub, ← C_add, natDegree_X_sub_C, natDegree_zero] at h2
  exact one_ne_zero h2

end WeierstrassCurve.Affine.CoordinateRing.DetInfra

open WeierstrassCurve.Affine.CoordinateRing.DetInfra

theorem solution {F : Type*} [Field F] {W : WeierstrassCurve F} [IsDedekindDomain W.toAffine.CoordinateRing] {f : W.toAffine.FunctionField} (hf : ∀ v : IsDedekindDomain.HeightOneSpectrum W.toAffine.CoordinateRing, v.valuation W.toAffine.FunctionField f = 1) : ∃ c : F, c ≠ 0 ∧ f = algebraMap F W.toAffine.FunctionField c := by

  obtain ⟨M, hMmax, hXM⟩ := exists_max_ideal_of_mem_nonunits (XClass_not_isUnit (W := W) 0)
  have hM0 : M ≠ ⊥ := fun h =>
    CoordinateRing.XClass_ne_zero (W' := W.toAffine) 0 (by rwa [h, Ideal.mem_bot] at hXM)
  let v₀ : IsDedekindDomain.HeightOneSpectrum W.toAffine.CoordinateRing := ⟨M, hMmax.isPrime, hM0⟩
  have hf0 : f ≠ 0 := fun h => by simpa [h] using hf v₀

  obtain ⟨g, hg⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    W.toAffine.FunctionField f (fun v => (hf v).le)
  obtain ⟨g', hg'⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    W.toAffine.FunctionField f⁻¹ (fun v => by rw [map_inv₀, hf v, inv_one])
  have hgg' : g * g' = 1 := by
    apply IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField
    rw [map_mul, hg, hg', map_one, mul_inv_cancel₀ hf0]
  obtain ⟨c, hc, hgc⟩ := (isUnit_iff_eq_algebraMap' g).mp (IsUnit.of_mul_eq_one g' hgg')
  refine ⟨c, hc, ?_⟩
  rw [← hg, hgc, ← IsScalarTower.algebraMap_apply]
end P2MW.S_WeierstrassCurve_Affine_FunctionField_exists_eq_algebraMap_of_valuation_eq_one
end

-- Theorems/Thm_WeierstrassCurve_Affine_FunctionField_exists_eq_algebraMap_of_valuation_eq_one.lean
section
theorem WeierstrassCurve.Affine.FunctionField.exists_eq_algebraMap_of_valuation_eq_one {F : Type*} [Field F] {W : WeierstrassCurve F} [IsDedekindDomain W.toAffine.CoordinateRing] {f : W.toAffine.FunctionField} (hf : ∀ v : IsDedekindDomain.HeightOneSpectrum W.toAffine.CoordinateRing, v.valuation W.toAffine.FunctionField f = 1) : ∃ c : F, c ≠ 0 ∧ f = algebraMap F W.toAffine.FunctionField c := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_Affine_FunctionField_exists_eq_algebraMap_of_valuation_eq_one.solution
end

#print axioms WeierstrassCurve.Affine.FunctionField.exists_eq_algebraMap_of_valuation_eq_one
