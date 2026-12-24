/- Adapted from Anthropic FLT (6e837e75355538c7f80bab5b956861e86c4eacc2).
   Apache-2.0. See Definitions/LICENSE, Definitions/NOTICE, Definitions/ATTRIBUTION.md.
   Source paths label each section. The local exact tactic reverts the binders
   before checking the solution against the original theorem statement. -/
import BCDTFrobReduction
import BCDTWeilDivision
import BCDTWeilTorsion
import Definitions.Def_EllipticCurve_FrobeniusTrace
import Definitions.Def_EllipticCurve_ZeroComponentAt
import Definitions.Def_FLTPrelim_GaloisRep
import Definitions.Def_FLTPrelim_ModularRep
import Definitions.Def_FLTPrelim_Modularity
import Definitions.Def_FLTPrelim_Ramification
import Level50Port
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

-- P2M/Sol/S_ValuationSubring_valuation_natCast_eq_one_of_not_dvd.lean
section
namespace P2MW.S_ValuationSubring_valuation_natCast_eq_one_of_not_dvd

set_option autoImplicit false

theorem solution {K : Type*} [Field K]
    (A : ValuationSubring K) {q : ℕ} (hq : q.Prime) (hA : A.valuation (q : K) < 1)
    {n : ℕ} (hqn : ¬ q ∣ n) : A.valuation (n : K) = 1 := by
  have hleZ : ∀ a : ℤ, A.valuation (a : K) ≤ 1 := fun a =>
    (A.valuation_le_one_iff _).mpr (intCast_mem A a)
  have hle : ∀ m : ℕ, A.valuation (m : K) ≤ 1 := fun m =>
    (A.valuation_le_one_iff _).mpr (natCast_mem A m)
  refine le_antisymm (hle n) ?_
  by_contra hlt
  have hnlt : A.valuation (n : K) < 1 := lt_of_le_of_ne (hle n) (fun h => hlt h.ge)
  have hcop : Nat.Coprime q n := (hq.coprime_iff_not_dvd).mpr hqn
  have hbez : ((Nat.gcd q n : ℤ) : K)
      = (q : K) * ((Nat.gcdA q n : ℤ) : K) + (n : K) * ((Nat.gcdB q n : ℤ) : K) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : K)) (Nat.gcd_eq_gcd_ab q n)
  rw [hcop.gcd_eq_one] at hbez
  push_cast at hbez
  have h1 : A.valuation 1
      ≤ max (A.valuation ((q : K) * ((Nat.gcdA q n : ℤ) : K)))
          (A.valuation ((n : K) * ((Nat.gcdB q n : ℤ) : K))) := by
    rw [show (1 : K) = (q : K) * ((Nat.gcdA q n : ℤ) : K)
        + (n : K) * ((Nat.gcdB q n : ℤ) : K) from hbez]
    exact A.valuation.map_add _ _
  have hterm1 : A.valuation ((q : K) * ((Nat.gcdA q n : ℤ) : K)) < 1 := by
    rw [map_mul]
    calc A.valuation (q : K) * A.valuation ((Nat.gcdA q n : ℤ) : K)
        ≤ A.valuation (q : K) * 1 := mul_le_mul' le_rfl (hleZ _)
      _ = A.valuation (q : K) := mul_one _
      _ < 1 := hA
  have hterm2 : A.valuation ((n : K) * ((Nat.gcdB q n : ℤ) : K)) < 1 := by
    rw [map_mul]
    calc A.valuation (n : K) * A.valuation ((Nat.gcdB q n : ℤ) : K)
        ≤ A.valuation (n : K) * 1 := mul_le_mul' le_rfl (hleZ _)
      _ = A.valuation (n : K) := mul_one _
      _ < 1 := hnlt
  rw [map_one] at h1
  exact absurd h1 (not_le.mpr (max_lt hterm1 hterm2))
end P2MW.S_ValuationSubring_valuation_natCast_eq_one_of_not_dvd
end

-- Theorems/Thm_ValuationSubring_valuation_natCast_eq_one_of_not_dvd.lean
section
theorem ValuationSubring.valuation_natCast_eq_one_of_not_dvd {K : Type*} [Field K]
    (A : ValuationSubring K) {q : ℕ} (hq : q.Prime) (hA : A.valuation (q : K) < 1)
    {n : ℕ} (hqn : ¬ q ∣ n) : A.valuation (n : K) = 1 := by level50_revert_exact @_root_.P2MW.S_ValuationSubring_valuation_natCast_eq_one_of_not_dvd.solution
end

#print axioms ValuationSubring.valuation_natCast_eq_one_of_not_dvd

-- P2M/Sol/S_Valuation_map_eval_eq_pow_of_one_lt.lean
section
namespace P2MW.S_Valuation_map_eval_eq_pow_of_one_lt

set_option autoImplicit false

theorem solution {R : Type*} [CommRing R]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀)
    {f : Polynomial R} {x : R} (hc : ∀ i, v (f.coeff i) ≤ 1) (hl : v f.leadingCoeff = 1)
    (hx : 1 < v x) : v (f.eval x) = v x ^ f.natDegree := by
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
end P2MW.S_Valuation_map_eval_eq_pow_of_one_lt
end

-- Theorems/Thm_Valuation_map_eval_eq_pow_of_one_lt.lean
section
theorem Valuation.map_eval_eq_pow_of_one_lt {R : Type*} [CommRing R]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀)
    {f : Polynomial R} {x : R} (hc : ∀ i, v (f.coeff i) ≤ 1) (hl : v f.leadingCoeff = 1)
    (hx : 1 < v x) : v (f.eval x) = v x ^ f.natDegree := by level50_revert_exact @_root_.P2MW.S_Valuation_map_eval_eq_pow_of_one_lt.solution
end

#print axioms Valuation.map_eval_eq_pow_of_one_lt

-- P2M/Sol/S_WeierstrassCurve_torsion_integral_of_not_dvd.lean
section
namespace P2MW.S_WeierstrassCurve_torsion_integral_of_not_dvd

set_option autoImplicit false

p2m_open "WeierstrassCurve~evalEval_ψ_sq WeierstrassCurve.Affine WeierstrassCurve.Affine.Point"
open Polynomial
open scoped Polynomial.Bivariate

namespace TorsionIntegralPort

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

theorem baseChange_eq_map (W : WeierstrassCurve ℤ) :
    ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ) : WeierstrassCurve (AlgebraicClosure ℚ))
      = W.map (Int.castRingHom (AlgebraicClosure ℚ)) := by
  show (W.map (Int.castRingHom ℚ)).map (algebraMap ℚ (AlgebraicClosure ℚ)) = _
  rw [WeierstrassCurve.map_map]
  congr 1

theorem a_mem (W : WeierstrassCurve ℤ) (A : ValuationSubring (AlgebraicClosure ℚ)) :
    ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).a₁ ∈ A ∧
    ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).a₂ ∈ A ∧
    ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).a₃ ∈ A ∧
    ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).a₄ ∈ A ∧
    ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).a₆ ∈ A := by
  have hE := baseChange_eq_map W
  simp only [Affine.baseChange] at hE ⊢
  rw [hE]
  simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast]
  exact ⟨intCast_mem A _, intCast_mem A _, intCast_mem A _, intCast_mem A _, intCast_mem A _⟩

theorem valuation_coeff_ΨSq_le_one (W : WeierstrassCurve ℤ)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (m : ℤ) (i : ℕ) :
    A.valuation ((((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ) :
      WeierstrassCurve (AlgebraicClosure ℚ)).ΨSq m).coeff i) ≤ 1 := by
  rw [baseChange_eq_map W, map_ΨSq, Polynomial.coeff_map, eq_intCast]
  exact (A.valuation_le_one_iff _).mpr (intCast_mem A _)

noncomputable abbrev Ecurve (W : WeierstrassCurve ℤ) : WeierstrassCurve (AlgebraicClosure ℚ) :=
  ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ) : WeierstrassCurve (AlgebraicClosure ℚ))

end TorsionIntegralPort

open TorsionIntegralPort in
theorem solution (W : WeierstrassCurve ℤ) {q : ℕ} (hq : q.Prime)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime q)
    {n : ℕ} (hqn : ¬ q ∣ n)
    (P : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point) (hP : n • P = 0) :
    P = 0 ∨ ∃ (x y : AlgebraicClosure ℚ)
        (h : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).toAffine.Nonsingular x y),
      P = .some x y h ∧ x ∈ A ∧ y ∈ A := by
  rcases P with _ | ⟨x, y, h⟩
  · exact Or.inl rfl
  right
  refine ⟨x, y, h, rfl, ?_⟩
  have hq1 : A.valuation (q : AlgebraicClosure ℚ) < 1 := (A.mem_nonunits_iff).mp hA
  have hn0 : n ≠ 0 := fun h => hqn (h ▸ dvd_zero q)
  have hnQ : ((n : ℤ) : AlgebraicClosure ℚ) ≠ 0 := by
    exact_mod_cast Nat.cast_ne_zero.mpr hn0
  have ha : (Ecurve W).a₁ ∈ A ∧ (Ecurve W).a₂ ∈ A ∧ (Ecurve W).a₃ ∈ A ∧
      (Ecurve W).a₄ ∈ A ∧ (Ecurve W).a₆ ∈ A := a_mem W A
  have hΨSqcoeff : ∀ i : ℕ, A.valuation (((Ecurve W).ΨSq (n : ℤ)).coeff i) ≤ 1 :=
    fun i => valuation_coeff_ΨSq_le_one W A (n : ℤ) i

  have hz : (n : ℤ) • (Affine.Point.some x y h) = 0 := by
    rw [natCast_zsmul]; exact hP
  have hψ : ((Ecurve W).ψ (n : ℤ)).evalEval x y = 0 :=
    (WeierstrassCurve.Affine.Point.smul_some_eq_zero_iff (Ecurve W) h (n : ℤ)).mp hz
  have hΨSq : ((Ecurve W).ΨSq (n : ℤ)).eval x = 0 := by
    have h2 := evalEval_ψ_sq (Ecurve W) h.1 (n : ℤ)
    rw [hψ, zero_pow two_ne_zero] at h2
    exact h2.symm
  have hvn : A.valuation (n : AlgebraicClosure ℚ) = 1 :=
    ValuationSubring.valuation_natCast_eq_one_of_not_dvd A hq hq1 hqn

  have hxA : x ∈ A := by
    by_contra hx
    have hx1 : 1 < A.valuation x :=
      not_le.mp (fun hle => hx (A.mem_of_valuation_le_one x hle))
    have hl : A.valuation ((Ecurve W).ΨSq (n : ℤ)).leadingCoeff = 1 := by
      rw [(Ecurve W).leadingCoeff_ΨSq hnQ]
      push_cast
      rw [map_pow, hvn, one_pow]
    have hval := Valuation.map_eval_eq_pow_of_one_lt A.valuation hΨSqcoeff hl hx1
    rw [hΨSq, _root_.map_zero] at hval
    exact pow_ne_zero _ ((zero_lt_one.trans hx1).ne') hval.symm
  refine ⟨hxA, ?_⟩

  by_contra hy
  obtain ⟨ha1, ha2, ha3, ha4, ha6⟩ := ha
  have hy1 : 1 < A.valuation y :=
    not_le.mp (fun hle => hy (A.mem_of_valuation_le_one y hle))
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy A.zero_mem
  have hyi : A.valuation y⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hy1
  have heqn := ((Ecurve W).toAffine.equation_iff x y).mp h.1
  set c : AlgebraicClosure ℚ := (Ecurve W).a₁ * x + (Ecurve W).a₃ with hc
  set d : AlgebraicClosure ℚ := x ^ 3 + (Ecurve W).a₂ * x ^ 2 + (Ecurve W).a₄ * x + (Ecurve W).a₆ with hd
  have hcA : c ∈ A := A.add_mem _ _ (A.mul_mem _ _ ha1 hxA) ha3
  have hdA : d ∈ A := by
    refine A.add_mem _ _ (A.add_mem _ _ (A.add_mem _ _ ?_ ?_) ?_) ha6
    · exact A.pow_mem hxA 3
    · exact A.mul_mem _ _ ha2 (A.pow_mem hxA 2)
    · exact A.mul_mem _ _ ha4 hxA
  have key : (1 : AlgebraicClosure ℚ) = d * y⁻¹ ^ 2 - c * y⁻¹ := by
    field_simp
    linear_combination heqn
  have hub : A.valuation (d * y⁻¹ ^ 2 - c * y⁻¹) < 1 := by
    refine lt_of_le_of_lt (A.valuation.map_sub _ _) (max_lt ?_ ?_)
    · rw [map_mul, map_pow]
      calc A.valuation d * A.valuation y⁻¹ ^ 2
          ≤ 1 * A.valuation y⁻¹ ^ 2 :=
            mul_le_mul' ((A.valuation_le_one_iff _).mpr hdA) le_rfl
        _ = A.valuation y⁻¹ * A.valuation y⁻¹ := by rw [one_mul, pow_two]
        _ ≤ 1 * A.valuation y⁻¹ := mul_le_mul' hyi.le le_rfl
        _ = A.valuation y⁻¹ := one_mul _
        _ < 1 := hyi
    · rw [map_mul]
      calc A.valuation c * A.valuation y⁻¹
          ≤ 1 * A.valuation y⁻¹ :=
            mul_le_mul' ((A.valuation_le_one_iff _).mpr hcA) le_rfl
        _ = A.valuation y⁻¹ := one_mul _
        _ < 1 := hyi
  rw [← key, _root_.map_one] at hub
  exact absurd hub (lt_irrefl 1)
end P2MW.S_WeierstrassCurve_torsion_integral_of_not_dvd
end

-- Theorems/Thm_WeierstrassCurve_torsion_integral_of_not_dvd.lean
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
theorem WeierstrassCurve.torsion_integral_of_not_dvd
    (W : WeierstrassCurve ℤ) {q : ℕ} (hq : q.Prime)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime q)
    {n : ℕ} (hqn : ¬ q ∣ n)
    (P : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point) (hP : n • P = 0) :
    P = 0 ∨ ∃ (x y : AlgebraicClosure ℚ)
        (h : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).toAffine.Nonsingular x y),
      P = .some x y h ∧ x ∈ A ∧ y ∈ A := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_torsion_integral_of_not_dvd.solution
end

#print axioms WeierstrassCurve.torsion_integral_of_not_dvd

-- P2M/Sol/S_ValuationSubring_exists_root_mem_of_monic.lean
section
namespace P2MW.S_ValuationSubring_exists_root_mem_of_monic

set_option autoImplicit false

theorem solution {K : Type*} [Field K] [IsAlgClosed K]
    (A : ValuationSubring K) (f : Polynomial A) (hf : f.Monic) (hd : f.natDegree ≠ 0) :
    ∃ x : A, Polynomial.aeval (x : K) f = 0 := by
  have hdeg : (f.map (algebraMap A K)).degree ≠ 0 := by
    rw [hf.degree_map]
    intro h
    exact hd (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h.le)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (f.map (algebraMap A K)) hdeg
  have hint : IsIntegral A x := by
    refine ⟨f, hf, ?_⟩
    rwa [Polynomial.IsRoot, Polynomial.eval_map] at hx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨y, ?_⟩
  have hyx : (y : K) = x := hy
  rw [Polynomial.aeval_def, hyx]
  rwa [Polynomial.IsRoot, Polynomial.eval_map] at hx
end P2MW.S_ValuationSubring_exists_root_mem_of_monic
end

-- Theorems/Thm_ValuationSubring_exists_root_mem_of_monic.lean
section
theorem ValuationSubring.exists_root_mem_of_monic {K : Type*} [Field K] [IsAlgClosed K]
    (A : ValuationSubring K) (f : Polynomial A) (hf : f.Monic) (hd : f.natDegree ≠ 0) :
    ∃ x : A, Polynomial.aeval (x : K) f = 0 := by level50_revert_exact @_root_.P2MW.S_ValuationSubring_exists_root_mem_of_monic.solution
end

#print axioms ValuationSubring.exists_root_mem_of_monic

-- P2M/Sol/S_ValuationSubring_isAlgClosed_residueField.lean
section
namespace P2MW.S_ValuationSubring_isAlgClosed_residueField

set_option autoImplicit false

open IsLocalRing

theorem solution {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K) :
    IsAlgClosed (IsLocalRing.ResidueField A) := by
  apply IsAlgClosed.of_exists_root
  intro p hmonic hirr
  have hlift : p ∈ Polynomial.lifts (residue A) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => residue_surjective _
  obtain ⟨f, hmap, hdeg, hf⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hmonic
  have hd : f.natDegree ≠ 0 := by
    rw [Polynomial.natDegree_eq_of_degree_eq hdeg]
    exact hirr.natDegree_pos.ne'
  obtain ⟨x, hx⟩ := ValuationSubring.exists_root_mem_of_monic A f hf hd
  refine ⟨residue A x, ?_⟩
  have hx0 : f.eval x = 0 := by
    have h1 : (algebraMap A K) (f.eval x) = 0 := by
      rw [← hx, Polynomial.aeval_def]
      exact (Polynomial.eval₂_at_apply (algebraMap A K) x).symm
    exact Subtype.coe_injective (by simpa using h1)
  rw [← hmap, Polynomial.eval_map, Polynomial.eval₂_at_apply, hx0, map_zero]
end P2MW.S_ValuationSubring_isAlgClosed_residueField
end

-- Theorems/Thm_ValuationSubring_isAlgClosed_residueField.lean
section
theorem ValuationSubring.isAlgClosed_residueField {K : Type*} [Field K] [IsAlgClosed K]
    (A : ValuationSubring K) : IsAlgClosed (IsLocalRing.ResidueField A) := by level50_revert_exact @_root_.P2MW.S_ValuationSubring_isAlgClosed_residueField.solution
end

#print axioms ValuationSubring.isAlgClosed_residueField

-- P2M/Sol/S_ValuationSubring_valuation_intCast_eq_one_of_not_dvd.lean
section
namespace P2MW.S_ValuationSubring_valuation_intCast_eq_one_of_not_dvd

set_option autoImplicit false

theorem solution {K : Type*} [Field K]
    (A : ValuationSubring K) {q : ℕ} (hq : q.Prime) (hA : A.valuation (q : K) < 1)
    {a : ℤ} (hqa : ¬ (q : ℤ) ∣ a) : A.valuation (a : K) = 1 := by
  have hn : ¬ q ∣ a.natAbs := fun h => hqa (Int.natCast_dvd.mpr h)
  have h1 := ValuationSubring.valuation_natCast_eq_one_of_not_dvd A hq hA hn
  rcases Int.natAbs_eq a with h | h
  · rw [h, Int.cast_natCast]; exact h1
  · rw [h, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact h1
end P2MW.S_ValuationSubring_valuation_intCast_eq_one_of_not_dvd
end

-- Theorems/Thm_ValuationSubring_valuation_intCast_eq_one_of_not_dvd.lean
section
theorem ValuationSubring.valuation_intCast_eq_one_of_not_dvd {K : Type*} [Field K]
    (A : ValuationSubring K) {q : ℕ} (hq : q.Prime) (hA : A.valuation (q : K) < 1)
    {a : ℤ} (hqa : ¬ (q : ℤ) ∣ a) : A.valuation (a : K) = 1 := by level50_revert_exact @_root_.P2MW.S_ValuationSubring_valuation_intCast_eq_one_of_not_dvd.solution
end

#print axioms ValuationSubring.valuation_intCast_eq_one_of_not_dvd

-- P2M/Sol/S_WeierstrassCurve_map_residueField_discr_ne_zero_of_isGoodPrimeFor.lean
section
namespace P2MW.S_WeierstrassCurve_map_residueField_discr_ne_zero_of_isGoodPrimeFor

set_option autoImplicit false

open WeierstrassCurve

theorem solution (W : WeierstrassCurve ℤ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hgood : W.IsGoodPrimeFor ℓ) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ) : (W.map (Int.castRingHom (IsLocalRing.ResidueField A))).Δ ≠ 0 := by
  have hℓ1 : A.valuation ((ℓ : ℕ) : AlgebraicClosure ℚ) < 1 := A.mem_nonunits_iff.mp hA
  have hv : A.valuation ((W.Δ : ℤ) : AlgebraicClosure ℚ) = 1 :=
    ValuationSubring.valuation_intCast_eq_one_of_not_dvd A hℓ hℓ1 hgood
  have hmem : ((W.Δ : ℤ) : AlgebraicClosure ℚ) ∈ A := intCast_mem A _
  have hunit : IsUnit (⟨_, hmem⟩ : A) := (A.valuation_eq_one_iff _).mpr hv
  have hcast : ((W.Δ : ℤ) : IsLocalRing.ResidueField A) = IsLocalRing.residue A ⟨_, hmem⟩ := by
    rw [show (⟨((W.Δ : ℤ) : AlgebraicClosure ℚ), hmem⟩ : A) = ((W.Δ : ℤ) : A) from
      Subtype.ext (by push_cast; rfl), map_intCast]
  rw [WeierstrassCurve.map_Δ, eq_intCast, hcast]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hunit
end P2MW.S_WeierstrassCurve_map_residueField_discr_ne_zero_of_isGoodPrimeFor
end

-- Theorems/Thm_WeierstrassCurve_map_residueField_discr_ne_zero_of_isGoodPrimeFor.lean
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
theorem WeierstrassCurve.map_residueField_discr_ne_zero_of_isGoodPrimeFor (W : WeierstrassCurve ℤ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hgood : W.IsGoodPrimeFor ℓ) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ) : (W.map (Int.castRingHom (IsLocalRing.ResidueField A))).Δ ≠ 0 := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_map_residueField_discr_ne_zero_of_isGoodPrimeFor.solution
end

#print axioms WeierstrassCurve.map_residueField_discr_ne_zero_of_isGoodPrimeFor

-- P2M/Sol/S_WeierstrassCurve_nonsingular_residue_of_isGoodPrimeFor.lean
section
namespace P2MW.S_WeierstrassCurve_nonsingular_residue_of_isGoodPrimeFor

set_option autoImplicit false

open WeierstrassCurve WeierstrassCurve.Affine

namespace M4cP2
namespace G2

theorem baseChange_map_intCast_eq_map {K : Type*} [CommRing K] [Algebra ℚ K]
    (W : WeierstrassCurve ℤ) : (W.map (Int.castRingHom ℚ))⁄K = W.map (Int.castRingHom K) := by
  show (W.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) = _
  rw [WeierstrassCurve.map_map]
  congr 1
  exact RingHom.ext_int _ _

theorem equation_map_intCast_iff {K : Type*} [CommRing K] (W : WeierstrassCurve ℤ) (x y : K) :
    (W.map (Int.castRingHom K)).toAffine.Equation x y ↔
      y ^ 2 + (W.a₁ : K) * x * y + (W.a₃ : K) * y
        = x ^ 3 + (W.a₂ : K) * x ^ 2 + (W.a₄ : K) * x + (W.a₆ : K) := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast]

theorem nonsingular_residue_of_isGoodPrimeFor (W : WeierstrassCurve ℤ) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hgood : W.IsGoodPrimeFor ℓ) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    {x y : AlgebraicClosure ℚ} (h : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).toAffine.Equation x y)
    (hx : x ∈ A) (hy : y ∈ A) :
    (W.map (Int.castRingHom (IsLocalRing.ResidueField A))).toAffine.Nonsingular
      (IsLocalRing.residue A ⟨x, hx⟩) (IsLocalRing.residue A ⟨y, hy⟩) := by
  have hΔ : (W.map (Int.castRingHom (IsLocalRing.ResidueField A))).Δ ≠ 0 :=
    WeierstrassCurve.map_residueField_discr_ne_zero_of_isGoodPrimeFor W hℓ hgood A hA
  refine (equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ?_

  have hK : y ^ 2 + (W.a₁ : AlgebraicClosure ℚ) * x * y + (W.a₃ : AlgebraicClosure ℚ) * y
      = x ^ 3 + (W.a₂ : AlgebraicClosure ℚ) * x ^ 2 + (W.a₄ : AlgebraicClosure ℚ) * x
        + (W.a₆ : AlgebraicClosure ℚ) := by
    rw [baseChange_map_intCast_eq_map W] at h
    exact (equation_map_intCast_iff W x y).mp h

  have hA' : (⟨y, hy⟩ : A) ^ 2 + (W.a₁ : A) * ⟨x, hx⟩ * ⟨y, hy⟩ + (W.a₃ : A) * ⟨y, hy⟩
      = (⟨x, hx⟩ : A) ^ 3 + (W.a₂ : A) * ⟨x, hx⟩ ^ 2 + (W.a₄ : A) * ⟨x, hx⟩ + (W.a₆ : A) := by
    apply Subtype.ext
    push_cast
    exact hK

  have hk := congrArg (IsLocalRing.residue A) hA'
  simp only [map_add, map_mul, map_pow, map_intCast] at hk
  exact (equation_map_intCast_iff W _ _).mpr hk

end M4cP2.G2

theorem solution (W : WeierstrassCurve ℤ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hgood : W.IsGoodPrimeFor ℓ) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ) {x y : AlgebraicClosure ℚ} (h : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).toAffine.Equation x y) (hx : x ∈ A) (hy : y ∈ A) : (W.map (Int.castRingHom (IsLocalRing.ResidueField A))).toAffine.Nonsingular (IsLocalRing.residue A ⟨x, hx⟩) (IsLocalRing.residue A ⟨y, hy⟩) :=
  M4cP2.G2.nonsingular_residue_of_isGoodPrimeFor W hℓ hgood A hA h hx hy
end P2MW.S_WeierstrassCurve_nonsingular_residue_of_isGoodPrimeFor
end

-- Theorems/Thm_WeierstrassCurve_nonsingular_residue_of_isGoodPrimeFor.lean
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
theorem WeierstrassCurve.nonsingular_residue_of_isGoodPrimeFor (W : WeierstrassCurve ℤ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hgood : W.IsGoodPrimeFor ℓ) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ) {x y : AlgebraicClosure ℚ} (h : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).toAffine.Equation x y) (hx : x ∈ A) (hy : y ∈ A) : (W.map (Int.castRingHom (IsLocalRing.ResidueField A))).toAffine.Nonsingular (IsLocalRing.residue A ⟨x, hx⟩) (IsLocalRing.residue A ⟨y, hy⟩) := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_nonsingular_residue_of_isGoodPrimeFor.solution
end

#print axioms WeierstrassCurve.nonsingular_residue_of_isGoodPrimeFor

-- P2M/Sol/S_WeierstrassCurve_mem_valuationSubring_of_equation.lean
section
namespace P2MW.S_WeierstrassCurve_mem_valuationSubring_of_equation

set_option autoImplicit false

open WeierstrassCurve WeierstrassCurve.Affine

namespace M4cP2
namespace G4

theorem baseChange_map_intCast_eq_map {K : Type*} [CommRing K] [Algebra ℚ K]
    (W : WeierstrassCurve ℤ) : (W.map (Int.castRingHom ℚ))⁄K = W.map (Int.castRingHom K) := by
  show (W.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) = _
  rw [WeierstrassCurve.map_map]
  congr 1
  exact RingHom.ext_int _ _

theorem equation_baseChange_map_intCast_iff {K : Type*} [CommRing K] [Algebra ℚ K]
    (W : WeierstrassCurve ℤ) (x y : K) :
    ((W.map (Int.castRingHom ℚ))⁄K).toAffine.Equation x y ↔
      y ^ 2 + (W.a₁ : K) * x * y + (W.a₃ : K) * y
        = x ^ 3 + (W.a₂ : K) * x ^ 2 + (W.a₄ : K) * x + (W.a₆ : K) := by
  rw [baseChange_map_intCast_eq_map W, Affine.equation_iff]
  simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast]

theorem mem_valuationSubring_of_equation {K : Type*} [Field K] [Algebra ℚ K]
    (W : WeierstrassCurve ℤ) (A : ValuationSubring K) {x y : K}
    (h : ((W.map (Int.castRingHom ℚ))⁄K).toAffine.Equation x y) (hx : x ∈ A) : y ∈ A := by
  have heqn := (equation_baseChange_map_intCast_iff W x y).mp h
  by_contra hy
  have hy1 : 1 < A.valuation y :=
    not_le.mp (fun hle => hy (A.mem_of_valuation_le_one y hle))
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy A.zero_mem
  have hyi : A.valuation y⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hy1
  set c : K := (W.a₁ : K) * x + (W.a₃ : K) with hc
  set d : K := x ^ 3 + (W.a₂ : K) * x ^ 2 + (W.a₄ : K) * x + (W.a₆ : K) with hd
  have hcA : c ∈ A := A.add_mem _ _ (A.mul_mem _ _ (intCast_mem A _) hx) (intCast_mem A _)
  have hdA : d ∈ A := by
    refine A.add_mem _ _ (A.add_mem _ _ (A.add_mem _ _ ?_ ?_) ?_) (intCast_mem A _)
    · exact A.pow_mem hx 3
    · exact A.mul_mem _ _ (intCast_mem A _) (A.pow_mem hx 2)
    · exact A.mul_mem _ _ (intCast_mem A _) hx
  have key : (1 : K) = d * y⁻¹ ^ 2 - c * y⁻¹ := by
    field_simp
    linear_combination heqn
  have hub : A.valuation (d * y⁻¹ ^ 2 - c * y⁻¹) < 1 := by
    refine lt_of_le_of_lt (A.valuation.map_sub _ _) (max_lt ?_ ?_)
    · rw [map_mul, map_pow]
      calc A.valuation d * A.valuation y⁻¹ ^ 2
          ≤ 1 * A.valuation y⁻¹ ^ 2 :=
            mul_le_mul' ((A.valuation_le_one_iff _).mpr hdA) le_rfl
        _ = A.valuation y⁻¹ * A.valuation y⁻¹ := by rw [one_mul, pow_two]
        _ ≤ 1 * A.valuation y⁻¹ := mul_le_mul' hyi.le le_rfl
        _ = A.valuation y⁻¹ := one_mul _
        _ < 1 := hyi
    · rw [map_mul]
      calc A.valuation c * A.valuation y⁻¹
          ≤ 1 * A.valuation y⁻¹ :=
            mul_le_mul' ((A.valuation_le_one_iff _).mpr hcA) le_rfl
        _ = A.valuation y⁻¹ := one_mul _
        _ < 1 := hyi
  rw [← key, _root_.map_one] at hub
  exact absurd hub (lt_irrefl 1)

end M4cP2.G4

theorem solution {K : Type*} [Field K] [Algebra ℚ K] (W : WeierstrassCurve ℤ) (A : ValuationSubring K) {x y : K} (h : ((W.map (Int.castRingHom ℚ))⁄K).toAffine.Equation x y) (hx : x ∈ A) : y ∈ A :=
  M4cP2.G4.mem_valuationSubring_of_equation W A h hx
end P2MW.S_WeierstrassCurve_mem_valuationSubring_of_equation
end

-- Theorems/Thm_WeierstrassCurve_mem_valuationSubring_of_equation.lean
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
theorem WeierstrassCurve.mem_valuationSubring_of_equation {K : Type*} [Field K] [Algebra ℚ K] (W : WeierstrassCurve ℤ) (A : ValuationSubring K) {x y : K} (h : ((W.map (Int.castRingHom ℚ))⁄K).toAffine.Equation x y) (hx : x ∈ A) : y ∈ A := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_mem_valuationSubring_of_equation.solution
end

#print axioms WeierstrassCurve.mem_valuationSubring_of_equation

-- P2M/Sol/S_WeierstrassCurve_inZeroComponentAt_of_isGoodPrimeFor.lean
section
namespace P2MW.S_WeierstrassCurve_inZeroComponentAt_of_isGoodPrimeFor

set_option autoImplicit false

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

theorem solution (W : WeierstrassCurve ℤ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hgood : W.IsGoodPrimeFor ℓ) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ) (P : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point) : W.InZeroComponentAt A P := by
  rcases P with _ | ⟨x, y, h⟩
  · exact Or.inl rfl
  · by_cases hx : x ∈ A
    · have hy : y ∈ A := WeierstrassCurve.mem_valuationSubring_of_equation W A h.left hx
      exact Or.inr ⟨x, y, h, rfl, Or.inr ⟨hx, hy,
        WeierstrassCurve.nonsingular_residue_of_isGoodPrimeFor W hℓ hgood A hA h.left hx hy⟩⟩
    · exact Or.inr ⟨x, y, h, rfl, Or.inl hx⟩
end P2MW.S_WeierstrassCurve_inZeroComponentAt_of_isGoodPrimeFor
end

-- Theorems/Thm_WeierstrassCurve_inZeroComponentAt_of_isGoodPrimeFor.lean
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
theorem WeierstrassCurve.inZeroComponentAt_of_isGoodPrimeFor (W : WeierstrassCurve ℤ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hgood : W.IsGoodPrimeFor ℓ) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ) (P : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point) : W.InZeroComponentAt A P := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_inZeroComponentAt_of_isGoodPrimeFor.solution
end

#print axioms WeierstrassCurve.inZeroComponentAt_of_isGoodPrimeFor

-- P2M/Sol/S_WeierstrassCurve_exists_torsionBy_linearEquiv_residueField_of_isFrobeniusAt.lean
section
namespace P2MW.S_WeierstrassCurve_exists_torsionBy_linearEquiv_residueField_of_isFrobeniusAt

set_option autoImplicit false

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped Classical

namespace M4cP1S2

theorem natCast_residueField_eq_zero (A : ValuationSubring (AlgebraicClosure ℚ)) {ℓ : ℕ}
    (hA : A.LiesOverPrime ℓ) : (ℓ : IsLocalRing.ResidueField A) = 0 := by
  obtain ⟨hmem, hmax⟩ := (ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal (A := A)).mp hA
  have h1 : ((ℓ : A) : AlgebraicClosure ℚ) = (ℓ : AlgebraicClosure ℚ) := by simp
  have h2 : (ℓ : A) = ⟨(ℓ : AlgebraicClosure ℚ), hmem⟩ := Subtype.ext h1
  have h3 : IsLocalRing.residue A (ℓ : A) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, h2]
    exact hmax
  rwa [map_natCast] at h3

theorem natCast_residueField_ne_zero (A : ValuationSubring (AlgebraicClosure ℚ)) {ℓ p : ℕ}
    (hℓ : ℓ.Prime) (hp : p.Prime) (hℓp : ℓ ≠ p) (hA : A.LiesOverPrime ℓ) :
    (p : IsLocalRing.ResidueField A) ≠ 0 := by
  intro hp0
  have hℓ0 := natCast_residueField_eq_zero A hA
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hℓ hp).mpr hℓp)
  have h := congrArg (fun z : ℤ => (z : IsLocalRing.ResidueField A)) hab
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, hℓ0, hp0,
    mul_zero, add_zero] at h
  exact zero_ne_one h

theorem not_dvd_of_prime_ne {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime) (hℓp : ℓ ≠ p) : ¬ ℓ ∣ p :=
  fun h => hℓp ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp h)

theorem some_congr {F : Type*} [Field F] {V : WeierstrassCurve.Affine F} {x₁ y₁ x₂ y₂ : F}
    (h₁ : V.Nonsingular x₁ y₁) (h₂ : V.Nonsingular x₂ y₂) (hx : x₁ = x₂) (hy : y₁ = y₂) :
    Point.some x₁ y₁ h₁ = Point.some x₂ y₂ h₂ := by
  subst hx; subst hy; rfl

section Main

theorem card_torsion_generic (W : WeierstrassCurve ℤ) {ℓ p : ℕ} (hp : p.Prime)
    (hgood : W.IsGoodPrimeFor ℓ) :
    Nat.card (Submodule.torsionBy ℤ ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point p)
      = p ^ 2 := by
  have hΔ : W.Δ ≠ 0 := fun h => hgood (h ▸ dvd_zero _)
  have : (W.map (Int.castRingHom ℚ)).IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr (by rw [map_Δ, eq_intCast]; exact_mod_cast hΔ)⟩
  exact card_torsion_of_isAlgClosed (W.map (Int.castRingHom ℚ))
    (Nat.cast_ne_zero.mpr hp.ne_zero)

theorem card_torsion_special (W : WeierstrassCurve ℤ) {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime)
    (hℓp : ℓ ≠ p) (hgood : W.IsGoodPrimeFor ℓ) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime ℓ) :
    Nat.card (Submodule.torsionBy ℤ (W⁄(IsLocalRing.ResidueField A)).Point p) = p ^ 2 := by
  have : IsAlgClosed (IsLocalRing.ResidueField A) := ValuationSubring.isAlgClosed_residueField A
  have : (W.map (Int.castRingHom (IsLocalRing.ResidueField A))).IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr (W.map_residueField_discr_ne_zero_of_isGoodPrimeFor hℓ hgood A hA)⟩
  exact card_torsion_of_isAlgClosed (K := IsLocalRing.ResidueField A)
    (W.map (Int.castRingHom (IsLocalRing.ResidueField A)))
    (natCast_residueField_ne_zero A hℓ hp hℓp hA)

theorem main (W : WeierstrassCurve ℤ) {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime) (hℓp : ℓ ≠ p)
    (hgood : W.IsGoodPrimeFor ℓ) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime ℓ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ)
    (φ : IsLocalRing.ResidueField A ≃ₐ[ℤ] IsLocalRing.ResidueField A)
    (hφ : ∀ x : IsLocalRing.ResidueField A, φ x = x ^ ℓ) :
    ∃ e : Submodule.torsionBy ℤ ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point p
        ≃ₗ[ZMod p] Submodule.torsionBy ℤ (W⁄(IsLocalRing.ResidueField A)).Point p,
      ∀ x : Submodule.torsionBy ℤ ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point p,
        e (σ • x) = φ • e x := by

  obtain ⟨red, h0, hadd, hval, -, hker, -⟩ := W.exists_reduction_inZeroComponentAt A

  have hZ : ∀ P, W.InZeroComponentAt A P := fun P =>
    W.inZeroComponentAt_of_isGoodPrimeFor hℓ hgood A hA P
  have hℓp' : ¬ ℓ ∣ p := not_dvd_of_prime_ne hℓ hp hℓp

  let ρ : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point →+
      (W⁄(IsLocalRing.ResidueField A)).Point :=
    { toFun := red
      map_zero' := h0
      map_add' := fun P Q => hadd P Q (hZ P) (hZ Q) }
  have hρ : ∀ P, ρ P = red P := fun _ => rfl

  have hmem : ∀ x : Submodule.torsionBy ℤ ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point p,
      ρ x ∈ Submodule.torsionBy ℤ (W⁄(IsLocalRing.ResidueField A)).Point p := by
    intro x
    rw [Submodule.mem_torsionBy_iff, ← map_zsmul ρ, (Submodule.mem_torsionBy_iff _ _).mp x.2,
      _root_.map_zero]
  let f : Submodule.torsionBy ℤ ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point p →+
      Submodule.torsionBy ℤ (W⁄(IsLocalRing.ResidueField A)).Point p :=
    { toFun := fun x => ⟨ρ x, hmem x⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have hf : ∀ x, (f x : (W⁄(IsLocalRing.ResidueField A)).Point) = red x := fun _ => rfl

  have hint : ∀ x : Submodule.torsionBy ℤ ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point p,
      (x : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point) = 0 ∨
        ∃ (a b : AlgebraicClosure ℚ)
          (h : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).toAffine.Nonsingular a b),
          (x : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point) = .some a b h ∧
            a ∈ A ∧ b ∈ A := by
    intro x
    have hx : p • (x : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point) = 0 := by
      rw [← natCast_zsmul]
      exact (Submodule.mem_torsionBy_iff _ _).mp x.2
    exact W.torsion_integral_of_not_dvd hℓ A hA hℓp' _ hx

  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx0
    have hred : red x = 0 := by
      rw [← hf]
      exact congrArg Subtype.val hx0
    apply Subtype.ext
    rcases hker _ (hZ _) hred with h | ⟨a, b, h, hxe, ha⟩
    · exact h
    · exfalso
      rcases hint x with h0' | ⟨a', b', h', hxe', ha', -⟩
      · rw [h0'] at hxe
        exact (Point.some_ne_zero h) hxe.symm
      · rw [hxe'] at hxe
        obtain ⟨haa, -⟩ := Point.some.inj hxe
        exact ha (haa ▸ ha')

  have hcardE := card_torsion_generic W (p := p) hp hgood
  have hcardk := card_torsion_special W (p := p) hℓ hp hℓp hgood A hA
  have : Finite (Submodule.torsionBy ℤ (W⁄(IsLocalRing.ResidueField A)).Point p) :=
    Nat.finite_of_card_ne_zero (by rw [hcardk]; exact pow_ne_zero 2 hp.ne_zero)
  have hbij : Function.Bijective (f.toZModLinearMap p) := by
    rw [AddMonoidHom.coe_toZModLinearMap]
    exact hinj.bijective_of_nat_card_le (by rw [hcardE, hcardk])
  refine ⟨LinearEquiv.ofBijective (f.toZModLinearMap p) hbij, fun x => ?_⟩
  rw [LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply,
    AddMonoidHom.coe_toZModLinearMap]
  apply Subtype.ext
  show ρ (σ • (x : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point)) = φ • ρ x
  rcases hint x with hx0 | ⟨a, b, h, hxe, ha, hb⟩
  ·
    have hσ0 : σ • (0 : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point) = 0 := rfl
    have hφ0 : φ • (0 : (W⁄(IsLocalRing.ResidueField A)).Point) = 0 := rfl
    rw [hx0, hσ0, _root_.map_zero, hφ0]
  ·
    let g : A.decompositionSubgroup ℚ := ⟨σ, hσ.mem_decompositionSubgroup⟩
    have hσa : σ a ∈ A := (g • (⟨a, ha⟩ : A)).2
    have hσb : σ b ∈ A := (g • (⟨b, hb⟩ : A)).2
    have hga : (⟨σ a, hσa⟩ : A) = g • ⟨a, ha⟩ := rfl
    have hgb : (⟨σ b, hσb⟩ : A) = g • ⟨b, hb⟩ := rfl

    obtain ⟨hσns, hσP⟩ :
        ∃ hσns : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).toAffine.Nonsingular (σ a) (σ b),
          σ • (Point.some a b h : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point)
            = Point.some (σ a) (σ b) hσns :=
      ⟨_, rfl⟩

    have hns := W.nonsingular_residue_of_isGoodPrimeFor hℓ hgood A hA h.left ha hb
    have hnsσ := W.nonsingular_residue_of_isGoodPrimeFor hℓ hgood A hA hσns.left hσa hσb
    rw [hxe, hσP, hρ, hρ, hval _ _ _ hσa hσb hnsσ, hval _ _ _ ha hb hns]

    have hφa : φ (IsLocalRing.residue A ⟨a, ha⟩) = IsLocalRing.residue A ⟨σ a, hσa⟩ := by
      rw [hφ, hga, IsLocalRing.ResidueField.residue_smul, hσ.smul_residue_eq]
    have hφb : φ (IsLocalRing.residue A ⟨b, hb⟩) = IsLocalRing.residue A ⟨σ b, hσb⟩ := by
      rw [hφ, hgb, IsLocalRing.ResidueField.residue_smul, hσ.smul_residue_eq]

    have hφns : (W.map (Int.castRingHom (IsLocalRing.ResidueField A))).toAffine.Nonsingular
        (φ (IsLocalRing.residue A ⟨a, ha⟩)) (φ (IsLocalRing.residue A ⟨b, hb⟩)) := by
      rw [hφa, hφb]
      exact hnsσ
    have hφP : φ • (Point.some (IsLocalRing.residue A ⟨a, ha⟩) (IsLocalRing.residue A ⟨b, hb⟩) hns :
        (W⁄(IsLocalRing.ResidueField A)).Point) = Point.some _ _ hφns := rfl
    exact (some_congr _ _ hφa.symm hφb.symm).trans hφP.symm

end Main

end M4cP1S2

theorem solution (W : WeierstrassCurve ℤ) (ℓ p : ℕ) (hℓ : ℓ.Prime) (hp : p.Prime) (hℓp : ℓ ≠ p) (hgood : W.IsGoodPrimeFor ℓ) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ) (φ : IsLocalRing.ResidueField A ≃ₐ[ℤ] IsLocalRing.ResidueField A) (hφ : ∀ x : IsLocalRing.ResidueField A, φ x = x ^ ℓ) : ∃ e : Submodule.torsionBy ℤ ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point p ≃ₗ[ZMod p] Submodule.torsionBy ℤ (W⁄(IsLocalRing.ResidueField A)).Point p, ∀ x : Submodule.torsionBy ℤ ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point p, e (σ • x) = φ • e x :=
  M4cP1S2.main W hℓ hp hℓp hgood A hA σ hσ φ hφ
end P2MW.S_WeierstrassCurve_exists_torsionBy_linearEquiv_residueField_of_isFrobeniusAt
end

-- Theorems/Thm_WeierstrassCurve_exists_torsionBy_linearEquiv_residueField_of_isFrobeniusAt.lean
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped Classical
theorem WeierstrassCurve.exists_torsionBy_linearEquiv_residueField_of_isFrobeniusAt (W : WeierstrassCurve ℤ) (ℓ p : ℕ) (hℓ : ℓ.Prime) (hp : p.Prime) (hℓp : ℓ ≠ p) (hgood : W.IsGoodPrimeFor ℓ) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ) (φ : IsLocalRing.ResidueField A ≃ₐ[ℤ] IsLocalRing.ResidueField A) (hφ : ∀ x : IsLocalRing.ResidueField A, φ x = x ^ ℓ) : ∃ e : Submodule.torsionBy ℤ ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point p ≃ₗ[ZMod p] Submodule.torsionBy ℤ (W⁄(IsLocalRing.ResidueField A)).Point p, ∀ x : Submodule.torsionBy ℤ ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point p, e (σ • x) = φ • e x := by level50_revert_exact @_root_.P2MW.S_WeierstrassCurve_exists_torsionBy_linearEquiv_residueField_of_isFrobeniusAt.solution
end

#print axioms WeierstrassCurve.exists_torsionBy_linearEquiv_residueField_of_isFrobeniusAt
