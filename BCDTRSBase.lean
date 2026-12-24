/- Adapted from Anthropic FLT, 6e837e75355538c7f80bab5b956861e86c4eacc2.
   Apache-2.0, see Definitions/LICENSE and NOTICE.
   Each adapted solution and statement is identified below. -/
import Level50Port
import Definitions.Def_EllipticCurve_RubinSilverbergFamily
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pigeonhole

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

-- P2M/Sol/S_RubinSilverberg_IsKleinDatum_kleinH_ne_zero.lean
section
namespace P2MW.S_RubinSilverberg_IsKleinDatum_kleinH_ne_zero

namespace RubinSilverberg
p2m_export "RubinSilverberg" "kleinV kleinH kleinT IsKleinDatum"
p2m_open "RubinSilverberg"

open Polynomial

section Bezout

variable {R : Type*} [CommRing R]

theorem map_kleinH {S : Type*} [CommRing S] (f : R →+* S) (u : R) : f (kleinH u) = kleinH (f u) := by
  simp [kleinH, map_ofNat]

theorem map_kleinV {S : Type*} [CommRing S] (f : R →+* S) (u : R) : f (kleinV u) = kleinV (f u) := by
  simp [kleinV, map_ofNat]

theorem map_kleinT {S : Type*} [CommRing S] (f : R →+* S) (u : R) : f (kleinT u) = kleinT (f u) := by
  simp [kleinT, map_ofNat]

theorem bezout_kleinH_kleinV_s10 (u : R) :
    (3125 - 33022 * u ^ 5 - 3003 * u ^ 10) * kleinH u +
      (679478 * u ^ 4 + 1485989 * u ^ 9 - 684695 * u ^ 14 + 3003 * u ^ 19) * kleinV u = 3125 := by
  unfold kleinH kleinV
  ring

theorem bezout_kleinH_kleinT_s10 (u : R) :
    (950431323 + 20237705983 * u ^ 5 - 103588896 * u ^ 10 + 20237108822 * u ^ 15
        - 1055557719 * u ^ 20 - 2022161 * u ^ 25) * kleinH u +
      (455818677 + 1001301767 * u ^ 5 - 461063031 * u ^ 10 + 2022161 * u ^ 15) * kleinT u =
      1406250000 := by
  unfold kleinH kleinT
  ring

theorem kleinT_sq_sub_kleinH_cube' (u : R) : kleinT u ^ 2 - kleinH u ^ 3 = 1728 * kleinV u ^ 5 := by
  unfold kleinT kleinH kleinV
  ring

theorem natDegree_kleinH_X_le [Nontrivial R] : (kleinH (X : R[X])).natDegree ≤ 20 := by
  unfold kleinH
  compute_degree

theorem coeff_kleinH_X [Nontrivial R] : (kleinH (X : R[X])).coeff 20 = 1 := by
  unfold kleinH
  simp [coeff_X_pow, coeff_one, ← C_ofNat, coeff_C_mul]

theorem natDegree_kleinV_X_le [Nontrivial R] : (kleinV (X : R[X])).natDegree ≤ 11 := by
  unfold kleinV
  compute_degree

end Bezout

section Datum

variable {K : Type*} [Field K]

namespace IsKleinDatum

private theorem _root_.RubinSilverberg.IsKleinDatum.kleinH_ne_zero_s10 [CharZero K] {a b u₀ : K} (h : IsKleinDatum a b u₀) (ha : a ≠ 0) :
    kleinH u₀ ≠ 0 := by
  intro hH
  obtain ⟨heq, hV⟩ := h
  rw [hH, zero_pow three_ne_zero, zero_mul, zero_add] at heq
  have : (6912 : K) ≠ 0 := by norm_num
  exact hV (eq_zero_of_pow_eq_zero (eq_zero_of_ne_zero_of_mul_left_eq_zero (mul_ne_zero this (pow_ne_zero 3 ha)) heq))

end IsKleinDatum
p2m_export "RubinSilverberg" "IsKleinDatum.kleinH_ne_zero_s10"

theorem IsKleinDatum.disc_ne_zero_s10 [CharZero K] {a b u₀ : K} (h : IsKleinDatum a b u₀) (ha : a ≠ 0) :
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  intro hD
  obtain ⟨heq, hV⟩ := h
  rw [hD, mul_zero, zero_add] at heq
  have : (6912 : K) ≠ 0 := by norm_num
  exact hV (eq_zero_of_pow_eq_zero (eq_zero_of_ne_zero_of_mul_left_eq_zero (mul_ne_zero this (pow_ne_zero 3 ha)) heq))

namespace IsKleinDatum

private theorem _root_.RubinSilverberg.IsKleinDatum.kleinT_sq_mul {a b u₀ : K} (h : IsKleinDatum a b u₀) :
    kleinT u₀ ^ 2 * (4 * a ^ 3 + 27 * b ^ 2) = 46656 * b ^ 2 * kleinV u₀ ^ 5 := by
  have hs := kleinT_sq_sub_kleinH_cube' u₀
  linear_combination (4 * a ^ 3 + 27 * b ^ 2) * hs + h.1

end IsKleinDatum
p2m_export "RubinSilverberg" "IsKleinDatum.kleinT_sq_mul"

theorem IsKleinDatum.kleinT_ne_zero_s10 [CharZero K] {a b u₀ : K} (h : IsKleinDatum a b u₀) (hb : b ≠ 0) :
    kleinT u₀ ≠ 0 := by
  intro hT
  have heq := h.kleinT_sq_mul
  rw [hT, zero_pow two_ne_zero, zero_mul] at heq
  have : (46656 : K) ≠ 0 := by norm_num
  exact h.2 (eq_zero_of_pow_eq_zero
    (eq_zero_of_ne_zero_of_mul_left_eq_zero (mul_ne_zero this (pow_ne_zero 2 hb)) heq.symm))

theorem exists_isKleinDatum_s10 [IsAlgClosed K] [CharZero K] (a b : K)
    (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : ∃ u₀ : K, IsKleinDatum a b u₀ := by

  set P : K[X] := C (4 * a ^ 3 + 27 * b ^ 2) * kleinH X ^ 3 + C (6912 * a ^ 3) * kleinV X ^ 5 with hP
  have hcoeff : P.coeff 60 = 4 * a ^ 3 + 27 * b ^ 2 := by
    have h1 : (kleinH (X : K[X]) ^ 3).coeff 60 = 1 := by
      have := coeff_pow_of_natDegree_le (natDegree_kleinH_X_le (R := K)) (m := 3)
      rw [show 3 * 20 = 60 from rfl, coeff_kleinH_X, one_pow] at this
      exact this
    have h2 : (kleinV (X : K[X]) ^ 5).coeff 60 = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      calc (kleinV (X : K[X]) ^ 5).natDegree ≤ 5 * (kleinV (X : K[X])).natDegree := natDegree_pow_le
        _ ≤ 5 * 11 := Nat.mul_le_mul_left 5 natDegree_kleinV_X_le
        _ < 60 := by norm_num
    rw [hP, coeff_add, coeff_C_mul, coeff_C_mul, h1, h2, mul_one, mul_zero, add_zero]
  have hdeg : P.degree ≠ 0 := by
    intro h0
    have h60 : 60 ≤ P.natDegree := le_natDegree_of_ne_zero (by rw [hcoeff]; exact hD)
    have := natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_root P hdeg
  have heval : kleinH u₀ ^ 3 * (4 * a ^ 3 + 27 * b ^ 2) + 6912 * a ^ 3 * kleinV u₀ ^ 5 = 0 := by
    have h := hu₀
    rw [IsRoot.def, hP, eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_pow,
      ← coe_evalRingHom, map_kleinH, map_kleinV, coe_evalRingHom, eval_X] at h
    linear_combination h
  refine ⟨u₀, heval, fun hV ↦ ?_⟩

  have hH : kleinH u₀ = 0 := by
    rw [hV, zero_pow (by norm_num), mul_zero, add_zero] at heval
    exact eq_zero_of_pow_eq_zero (eq_zero_of_ne_zero_of_mul_right_eq_zero hD heval)
  have hbez := bezout_kleinH_kleinV_s10 u₀
  rw [hH, hV, mul_zero, mul_zero, add_zero] at hbez
  norm_num at hbez

end Datum

end RubinSilverberg

p2m_open "RubinSilverberg P2MW.S_RubinSilverberg_IsKleinDatum_kleinH_ne_zero.RubinSilverberg"

theorem solution {K : Type*} [Field K] [CharZero K] {a b u₀ : K} (h : RubinSilverberg.IsKleinDatum a b u₀) (ha : a ≠ 0) : RubinSilverberg.kleinH u₀ ≠ 0 :=
  h.kleinH_ne_zero_s10 ha
end P2MW.S_RubinSilverberg_IsKleinDatum_kleinH_ne_zero
end

-- Theorems/Thm_RubinSilverberg_IsKleinDatum_kleinH_ne_zero.lean
section
open RubinSilverberg
theorem RubinSilverberg.IsKleinDatum.kleinH_ne_zero {K : Type*} [Field K] [CharZero K] {a b u₀ : K} (h : RubinSilverberg.IsKleinDatum a b u₀) (ha : a ≠ 0) : RubinSilverberg.kleinH u₀ ≠ 0 := by level50_revert_exact @_root_.P2MW.S_RubinSilverberg_IsKleinDatum_kleinH_ne_zero.solution
#print axioms RubinSilverberg.IsKleinDatum.kleinH_ne_zero
end

-- P2M/Sol/S_RubinSilverberg_IsKleinDatum_kleinT_ne_zero.lean
section
namespace P2MW.S_RubinSilverberg_IsKleinDatum_kleinT_ne_zero

namespace RubinSilverberg
p2m_export "RubinSilverberg" "kleinV kleinH kleinT IsKleinDatum"
p2m_open "RubinSilverberg"

open Polynomial

section Bezout

variable {R : Type*} [CommRing R]

theorem map_kleinH {S : Type*} [CommRing S] (f : R →+* S) (u : R) : f (kleinH u) = kleinH (f u) := by
  simp [kleinH, map_ofNat]

theorem map_kleinV {S : Type*} [CommRing S] (f : R →+* S) (u : R) : f (kleinV u) = kleinV (f u) := by
  simp [kleinV, map_ofNat]

theorem map_kleinT {S : Type*} [CommRing S] (f : R →+* S) (u : R) : f (kleinT u) = kleinT (f u) := by
  simp [kleinT, map_ofNat]

theorem bezout_kleinH_kleinV_s10 (u : R) :
    (3125 - 33022 * u ^ 5 - 3003 * u ^ 10) * kleinH u +
      (679478 * u ^ 4 + 1485989 * u ^ 9 - 684695 * u ^ 14 + 3003 * u ^ 19) * kleinV u = 3125 := by
  unfold kleinH kleinV
  ring

theorem bezout_kleinH_kleinT_s10 (u : R) :
    (950431323 + 20237705983 * u ^ 5 - 103588896 * u ^ 10 + 20237108822 * u ^ 15
        - 1055557719 * u ^ 20 - 2022161 * u ^ 25) * kleinH u +
      (455818677 + 1001301767 * u ^ 5 - 461063031 * u ^ 10 + 2022161 * u ^ 15) * kleinT u =
      1406250000 := by
  unfold kleinH kleinT
  ring

theorem kleinT_sq_sub_kleinH_cube' (u : R) : kleinT u ^ 2 - kleinH u ^ 3 = 1728 * kleinV u ^ 5 := by
  unfold kleinT kleinH kleinV
  ring

theorem natDegree_kleinH_X_le [Nontrivial R] : (kleinH (X : R[X])).natDegree ≤ 20 := by
  unfold kleinH
  compute_degree

theorem coeff_kleinH_X [Nontrivial R] : (kleinH (X : R[X])).coeff 20 = 1 := by
  unfold kleinH
  simp [coeff_X_pow, coeff_one, ← C_ofNat, coeff_C_mul]

theorem natDegree_kleinV_X_le [Nontrivial R] : (kleinV (X : R[X])).natDegree ≤ 11 := by
  unfold kleinV
  compute_degree

end Bezout

section Datum

variable {K : Type*} [Field K]

theorem IsKleinDatum.kleinH_ne_zero_s10 [CharZero K] {a b u₀ : K} (h : IsKleinDatum a b u₀) (ha : a ≠ 0) :
    kleinH u₀ ≠ 0 := by
  intro hH
  obtain ⟨heq, hV⟩ := h
  rw [hH, zero_pow three_ne_zero, zero_mul, zero_add] at heq
  have : (6912 : K) ≠ 0 := by norm_num
  exact hV (eq_zero_of_pow_eq_zero (eq_zero_of_ne_zero_of_mul_left_eq_zero (mul_ne_zero this (pow_ne_zero 3 ha)) heq))

theorem IsKleinDatum.disc_ne_zero_s10 [CharZero K] {a b u₀ : K} (h : IsKleinDatum a b u₀) (ha : a ≠ 0) :
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  intro hD
  obtain ⟨heq, hV⟩ := h
  rw [hD, mul_zero, zero_add] at heq
  have : (6912 : K) ≠ 0 := by norm_num
  exact hV (eq_zero_of_pow_eq_zero (eq_zero_of_ne_zero_of_mul_left_eq_zero (mul_ne_zero this (pow_ne_zero 3 ha)) heq))

namespace IsKleinDatum

private theorem _root_.RubinSilverberg.IsKleinDatum.kleinT_sq_mul_t {a b u₀ : K} (h : IsKleinDatum a b u₀) :
    kleinT u₀ ^ 2 * (4 * a ^ 3 + 27 * b ^ 2) = 46656 * b ^ 2 * kleinV u₀ ^ 5 := by
  have hs := kleinT_sq_sub_kleinH_cube' u₀
  linear_combination (4 * a ^ 3 + 27 * b ^ 2) * hs + h.1

end IsKleinDatum
p2m_export "RubinSilverberg" "IsKleinDatum.kleinT_sq_mul_t"
namespace IsKleinDatum

private theorem _root_.RubinSilverberg.IsKleinDatum.kleinT_ne_zero_s10 [CharZero K] {a b u₀ : K} (h : IsKleinDatum a b u₀) (hb : b ≠ 0) :
    kleinT u₀ ≠ 0 := by
  intro hT
  have heq := h.kleinT_sq_mul_t
  rw [hT, zero_pow two_ne_zero, zero_mul] at heq
  have : (46656 : K) ≠ 0 := by norm_num
  exact h.2 (eq_zero_of_pow_eq_zero
    (eq_zero_of_ne_zero_of_mul_left_eq_zero (mul_ne_zero this (pow_ne_zero 2 hb)) heq.symm))

end IsKleinDatum
p2m_export "RubinSilverberg" "IsKleinDatum.kleinT_ne_zero_s10"

theorem exists_isKleinDatum_s10 [IsAlgClosed K] [CharZero K] (a b : K)
    (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : ∃ u₀ : K, IsKleinDatum a b u₀ := by

  set P : K[X] := C (4 * a ^ 3 + 27 * b ^ 2) * kleinH X ^ 3 + C (6912 * a ^ 3) * kleinV X ^ 5 with hP
  have hcoeff : P.coeff 60 = 4 * a ^ 3 + 27 * b ^ 2 := by
    have h1 : (kleinH (X : K[X]) ^ 3).coeff 60 = 1 := by
      have := coeff_pow_of_natDegree_le (natDegree_kleinH_X_le (R := K)) (m := 3)
      rw [show 3 * 20 = 60 from rfl, coeff_kleinH_X, one_pow] at this
      exact this
    have h2 : (kleinV (X : K[X]) ^ 5).coeff 60 = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      calc (kleinV (X : K[X]) ^ 5).natDegree ≤ 5 * (kleinV (X : K[X])).natDegree := natDegree_pow_le
        _ ≤ 5 * 11 := Nat.mul_le_mul_left 5 natDegree_kleinV_X_le
        _ < 60 := by norm_num
    rw [hP, coeff_add, coeff_C_mul, coeff_C_mul, h1, h2, mul_one, mul_zero, add_zero]
  have hdeg : P.degree ≠ 0 := by
    intro h0
    have h60 : 60 ≤ P.natDegree := le_natDegree_of_ne_zero (by rw [hcoeff]; exact hD)
    have := natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_root P hdeg
  have heval : kleinH u₀ ^ 3 * (4 * a ^ 3 + 27 * b ^ 2) + 6912 * a ^ 3 * kleinV u₀ ^ 5 = 0 := by
    have h := hu₀
    rw [IsRoot.def, hP, eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_pow,
      ← coe_evalRingHom, map_kleinH, map_kleinV, coe_evalRingHom, eval_X] at h
    linear_combination h
  refine ⟨u₀, heval, fun hV ↦ ?_⟩

  have hH : kleinH u₀ = 0 := by
    rw [hV, zero_pow (by norm_num), mul_zero, add_zero] at heval
    exact eq_zero_of_pow_eq_zero (eq_zero_of_ne_zero_of_mul_right_eq_zero hD heval)
  have hbez := bezout_kleinH_kleinV_s10 u₀
  rw [hH, hV, mul_zero, mul_zero, add_zero] at hbez
  norm_num at hbez

end Datum

end RubinSilverberg

p2m_open "RubinSilverberg P2MW.S_RubinSilverberg_IsKleinDatum_kleinT_ne_zero.RubinSilverberg"

theorem solution {K : Type*} [Field K] [CharZero K] {a b u₀ : K} (h : RubinSilverberg.IsKleinDatum a b u₀) (hb : b ≠ 0) : RubinSilverberg.kleinT u₀ ≠ 0 :=
  h.kleinT_ne_zero_s10 hb
end P2MW.S_RubinSilverberg_IsKleinDatum_kleinT_ne_zero
end

-- Theorems/Thm_RubinSilverberg_IsKleinDatum_kleinT_ne_zero.lean
section
open RubinSilverberg
theorem RubinSilverberg.IsKleinDatum.kleinT_ne_zero {K : Type*} [Field K] [CharZero K] {a b u₀ : K} (h : RubinSilverberg.IsKleinDatum a b u₀) (hb : b ≠ 0) : RubinSilverberg.kleinT u₀ ≠ 0 := by level50_revert_exact @_root_.P2MW.S_RubinSilverberg_IsKleinDatum_kleinT_ne_zero.solution
#print axioms RubinSilverberg.IsKleinDatum.kleinT_ne_zero
end

-- P2M/Sol/S_RubinSilverberg_kleinCurve_Delta.lean
section
namespace P2MW.S_RubinSilverberg_kleinCurve_Delta

open RubinSilverberg

theorem solution {K : Type*} [Field K] [CharZero K] (u : K) : (kleinCurve u).Δ = -kleinV u ^ 5 := by
  simp only [kleinCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, kleinH, kleinT, kleinV]
  field_simp
  ring
end P2MW.S_RubinSilverberg_kleinCurve_Delta
end

-- Theorems/Thm_RubinSilverberg_kleinCurve_Delta.lean
section
open RubinSilverberg
theorem RubinSilverberg.kleinCurve_Delta {K : Type*} [Field K] [CharZero K] (u : K) : (kleinCurve u).Δ = -kleinV u ^ 5 := by level50_revert_exact @_root_.P2MW.S_RubinSilverberg_kleinCurve_Delta.solution
#print axioms RubinSilverberg.kleinCurve_Delta
end

-- P2M/Sol/S_RubinSilverberg_rsMember_zero.lean
section
namespace P2MW.S_RubinSilverberg_rsMember_zero

open RubinSilverberg

theorem solution {K : Type*} [Field K] (a b u₀ l : K) (hH : kleinH u₀ ≠ 0) (hT : kleinT u₀ ≠ 0) : rsMember a b u₀ l 0 = ⟨0, 0, 0, a, b⟩ := by
  have hA : kleinHHom u₀ 1 = kleinH u₀ := by unfold kleinHHom kleinH; ring
  have hB : kleinTHom u₀ 1 = kleinT u₀ := by unfold kleinTHom kleinT; ring
  simp only [rsMember, rsFamilyA, rsFamilyB, rsNum, rsDen, mul_zero, zero_add, hA, hB,
    mul_div_assoc, div_self hH, div_self hT, mul_one]
end P2MW.S_RubinSilverberg_rsMember_zero
end

-- Theorems/Thm_RubinSilverberg_rsMember_zero.lean
section
open RubinSilverberg
theorem RubinSilverberg.rsMember_zero {K : Type*} [Field K] (a b u₀ l : K) (hH : kleinH u₀ ≠ 0) (hT : kleinT u₀ ≠ 0) : rsMember a b u₀ l 0 = ⟨0, 0, 0, a, b⟩ := by level50_revert_exact @_root_.P2MW.S_RubinSilverberg_rsMember_zero.solution
#print axioms RubinSilverberg.rsMember_zero
end

-- P2M/Sol/S_RubinSilverberg_rsFamilyA_eq_aeval.lean
section
namespace P2MW.S_RubinSilverberg_rsFamilyA_eq_aeval

open Polynomial RubinSilverberg

namespace Glue

section maps
variable {R S : Type*} [CommRing R] [CommRing S] {Φ : Type*} [FunLike Φ R S] [RingHomClass Φ R S]
theorem map_kleinH (f : Φ) (u : R) : f (kleinH u) = kleinH (f u) := by
  simp [kleinH, map_sub, map_add, map_mul, map_pow, map_ofNat]
theorem map_kleinT (f : Φ) (u : R) : f (kleinT u) = kleinT (f u) := by
  simp [kleinT, map_sub, map_add, map_mul, map_pow, map_ofNat]
theorem map_kleinHHom (f : Φ) (n d : R) : f (kleinHHom n d) = kleinHHom (f n) (f d) := by
  simp [kleinHHom, map_sub, map_add, map_mul, map_pow, map_ofNat]
theorem map_kleinTHom (f : Φ) (n d : R) : f (kleinTHom n d) = kleinTHom (f n) (f d) := by
  simp [kleinTHom, map_sub, map_add, map_mul, map_pow, map_ofNat]
end maps

section fieldmaps
variable {K L : Type*} [Field K] [Field L] {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L]
theorem map_rsBeta (f : Φ) (u : K) : f (rsBeta u) = rsBeta (f u) := by
  simp [rsBeta, map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat, map_kleinT]
theorem map_rsGamma (f : Φ) (u : K) : f (rsGamma u) = rsGamma (f u) := by
  simp [rsGamma, map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat, map_kleinT]
end fieldmaps

section aeval
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem rsFamilyA_eq_aeval (a u₀ l : K) (x : F) :
    rsFamilyA (algebraMap K F a) (algebraMap K F u₀) (algebraMap K F l) x =
      aeval x (C (a / kleinH u₀) *
        kleinHHom (C (rsBeta u₀ + l * u₀) * X + C u₀) (C (rsGamma u₀ + l) * X + 1)) := by
  rw [map_mul, map_kleinHHom, aeval_C]
  simp only [map_add, map_mul, aeval_C, aeval_X, map_one, rsFamilyA, rsNum, rsDen, ← map_rsBeta,
    ← map_rsGamma, ← map_kleinH, map_div₀]
  ring

theorem rsFamilyB_eq_aeval (b u₀ l : K) (x : F) :
    rsFamilyB (algebraMap K F b) (algebraMap K F u₀) (algebraMap K F l) x =
      aeval x (C (b / kleinT u₀) *
        kleinTHom (C (rsBeta u₀ + l * u₀) * X + C u₀) (C (rsGamma u₀ + l) * X + 1)) := by
  rw [map_mul, map_kleinTHom, aeval_C]
  simp only [map_add, map_mul, aeval_C, aeval_X, map_one, rsFamilyB, rsNum, rsDen, ← map_rsBeta,
    ← map_rsGamma, ← map_kleinT, map_div₀]
  ring

end aeval

section eta
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [Infinite F]

theorem map_eq_rsFamilyA_poly {a l : K} {u₀ : F} {pa : K[X]}
    (h : ∀ t : F, rsFamilyA (algebraMap K F a) u₀ (algebraMap K F l) t = (pa.map (algebraMap K F)).eval t) :
    pa.map (algebraMap K F) = C (algebraMap K F a / kleinH u₀) *
      kleinHHom (C (rsBeta u₀ + algebraMap K F l * u₀) * X + C u₀) (C (rsGamma u₀ + algebraMap K F l) * X + 1) := by
  apply Polynomial.funext
  intro t
  rw [← h t, ← coe_aeval_eq_eval, ← rsFamilyA_eq_aeval (K := F) (F := F)]
  simp

theorem map_eq_rsFamilyB_poly {b l : K} {u₀ : F} {pb : K[X]}
    (h : ∀ t : F, rsFamilyB (algebraMap K F b) u₀ (algebraMap K F l) t = (pb.map (algebraMap K F)).eval t) :
    pb.map (algebraMap K F) = C (algebraMap K F b / kleinT u₀) *
      kleinTHom (C (rsBeta u₀ + algebraMap K F l * u₀) * X + C u₀) (C (rsGamma u₀ + algebraMap K F l) * X + 1) := by
  apply Polynomial.funext
  intro t
  rw [← h t, ← coe_aeval_eq_eval, ← rsFamilyB_eq_aeval (K := F) (F := F)]
  simp

end eta

end Glue

open RubinSilverberg in

theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F] (a u₀ l : K) (x : F) : rsFamilyA (algebraMap K F a) (algebraMap K F u₀) (algebraMap K F l) x = Polynomial.aeval x (Polynomial.C (a / kleinH u₀) * kleinHHom (Polynomial.C (rsBeta u₀ + l * u₀) * Polynomial.X + Polynomial.C u₀) (Polynomial.C (rsGamma u₀ + l) * Polynomial.X + 1)) :=
  Glue.rsFamilyA_eq_aeval a u₀ l x
end P2MW.S_RubinSilverberg_rsFamilyA_eq_aeval
end

-- Theorems/Thm_RubinSilverberg_rsFamilyA_eq_aeval.lean
section
open RubinSilverberg
theorem RubinSilverberg.rsFamilyA_eq_aeval {K F : Type*} [Field K] [Field F] [Algebra K F] (a u₀ l : K) (x : F) : rsFamilyA (algebraMap K F a) (algebraMap K F u₀) (algebraMap K F l) x = Polynomial.aeval x (Polynomial.C (a / kleinH u₀) * kleinHHom (Polynomial.C (rsBeta u₀ + l * u₀) * Polynomial.X + Polynomial.C u₀) (Polynomial.C (rsGamma u₀ + l) * Polynomial.X + 1)) := by level50_revert_exact @_root_.P2MW.S_RubinSilverberg_rsFamilyA_eq_aeval.solution
#print axioms RubinSilverberg.rsFamilyA_eq_aeval
end

-- P2M/Sol/S_RubinSilverberg_rsFamilyB_eq_aeval.lean
section
namespace P2MW.S_RubinSilverberg_rsFamilyB_eq_aeval

open Polynomial RubinSilverberg

namespace Glue

section maps
variable {R S : Type*} [CommRing R] [CommRing S] {Φ : Type*} [FunLike Φ R S] [RingHomClass Φ R S]
theorem map_kleinH (f : Φ) (u : R) : f (kleinH u) = kleinH (f u) := by
  simp [kleinH, map_sub, map_add, map_mul, map_pow, map_ofNat]
theorem map_kleinT (f : Φ) (u : R) : f (kleinT u) = kleinT (f u) := by
  simp [kleinT, map_sub, map_add, map_mul, map_pow, map_ofNat]
theorem map_kleinHHom (f : Φ) (n d : R) : f (kleinHHom n d) = kleinHHom (f n) (f d) := by
  simp [kleinHHom, map_sub, map_add, map_mul, map_pow, map_ofNat]
theorem map_kleinTHom (f : Φ) (n d : R) : f (kleinTHom n d) = kleinTHom (f n) (f d) := by
  simp [kleinTHom, map_sub, map_add, map_mul, map_pow, map_ofNat]
end maps

section fieldmaps
variable {K L : Type*} [Field K] [Field L] {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L]
theorem map_rsBeta (f : Φ) (u : K) : f (rsBeta u) = rsBeta (f u) := by
  simp [rsBeta, map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat, map_kleinT]
theorem map_rsGamma (f : Φ) (u : K) : f (rsGamma u) = rsGamma (f u) := by
  simp [rsGamma, map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat, map_kleinT]
end fieldmaps

section aeval
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem rsFamilyA_eq_aeval (a u₀ l : K) (x : F) :
    rsFamilyA (algebraMap K F a) (algebraMap K F u₀) (algebraMap K F l) x =
      aeval x (C (a / kleinH u₀) *
        kleinHHom (C (rsBeta u₀ + l * u₀) * X + C u₀) (C (rsGamma u₀ + l) * X + 1)) := by
  rw [map_mul, map_kleinHHom, aeval_C]
  simp only [map_add, map_mul, aeval_C, aeval_X, map_one, rsFamilyA, rsNum, rsDen, ← map_rsBeta,
    ← map_rsGamma, ← map_kleinH, map_div₀]
  ring

theorem rsFamilyB_eq_aeval (b u₀ l : K) (x : F) :
    rsFamilyB (algebraMap K F b) (algebraMap K F u₀) (algebraMap K F l) x =
      aeval x (C (b / kleinT u₀) *
        kleinTHom (C (rsBeta u₀ + l * u₀) * X + C u₀) (C (rsGamma u₀ + l) * X + 1)) := by
  rw [map_mul, map_kleinTHom, aeval_C]
  simp only [map_add, map_mul, aeval_C, aeval_X, map_one, rsFamilyB, rsNum, rsDen, ← map_rsBeta,
    ← map_rsGamma, ← map_kleinT, map_div₀]
  ring

end aeval

section eta
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [Infinite F]

theorem map_eq_rsFamilyA_poly {a l : K} {u₀ : F} {pa : K[X]}
    (h : ∀ t : F, rsFamilyA (algebraMap K F a) u₀ (algebraMap K F l) t = (pa.map (algebraMap K F)).eval t) :
    pa.map (algebraMap K F) = C (algebraMap K F a / kleinH u₀) *
      kleinHHom (C (rsBeta u₀ + algebraMap K F l * u₀) * X + C u₀) (C (rsGamma u₀ + algebraMap K F l) * X + 1) := by
  apply Polynomial.funext
  intro t
  rw [← h t, ← coe_aeval_eq_eval, ← rsFamilyA_eq_aeval (K := F) (F := F)]
  simp

theorem map_eq_rsFamilyB_poly {b l : K} {u₀ : F} {pb : K[X]}
    (h : ∀ t : F, rsFamilyB (algebraMap K F b) u₀ (algebraMap K F l) t = (pb.map (algebraMap K F)).eval t) :
    pb.map (algebraMap K F) = C (algebraMap K F b / kleinT u₀) *
      kleinTHom (C (rsBeta u₀ + algebraMap K F l * u₀) * X + C u₀) (C (rsGamma u₀ + algebraMap K F l) * X + 1) := by
  apply Polynomial.funext
  intro t
  rw [← h t, ← coe_aeval_eq_eval, ← rsFamilyB_eq_aeval (K := F) (F := F)]
  simp

end eta

end Glue

open RubinSilverberg in

theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F] (b u₀ l : K) (x : F) : rsFamilyB (algebraMap K F b) (algebraMap K F u₀) (algebraMap K F l) x = Polynomial.aeval x (Polynomial.C (b / kleinT u₀) * kleinTHom (Polynomial.C (rsBeta u₀ + l * u₀) * Polynomial.X + Polynomial.C u₀) (Polynomial.C (rsGamma u₀ + l) * Polynomial.X + 1)) :=
  Glue.rsFamilyB_eq_aeval b u₀ l x
end P2MW.S_RubinSilverberg_rsFamilyB_eq_aeval
end

-- Theorems/Thm_RubinSilverberg_rsFamilyB_eq_aeval.lean
section
open RubinSilverberg
theorem RubinSilverberg.rsFamilyB_eq_aeval {K F : Type*} [Field K] [Field F] [Algebra K F] (b u₀ l : K) (x : F) : rsFamilyB (algebraMap K F b) (algebraMap K F u₀) (algebraMap K F l) x = Polynomial.aeval x (Polynomial.C (b / kleinT u₀) * kleinTHom (Polynomial.C (rsBeta u₀ + l * u₀) * Polynomial.X + Polynomial.C u₀) (Polynomial.C (rsGamma u₀ + l) * Polynomial.X + 1)) := by level50_revert_exact @_root_.P2MW.S_RubinSilverberg_rsFamilyB_eq_aeval.solution
#print axioms RubinSilverberg.rsFamilyB_eq_aeval
end

-- P2M/Sol/S_RubinSilverberg_exists_isKleinDatum.lean
section
namespace P2MW.S_RubinSilverberg_exists_isKleinDatum

namespace RubinSilverberg
p2m_export "RubinSilverberg" "kleinV kleinH kleinT IsKleinDatum"
p2m_open "RubinSilverberg"

open Polynomial

section Bezout

variable {R : Type*} [CommRing R]

theorem map_kleinH {S : Type*} [CommRing S] (f : R →+* S) (u : R) : f (kleinH u) = kleinH (f u) := by
  simp [kleinH, map_ofNat]

theorem map_kleinV {S : Type*} [CommRing S] (f : R →+* S) (u : R) : f (kleinV u) = kleinV (f u) := by
  simp [kleinV, map_ofNat]

theorem map_kleinT {S : Type*} [CommRing S] (f : R →+* S) (u : R) : f (kleinT u) = kleinT (f u) := by
  simp [kleinT, map_ofNat]

theorem bezout_kleinH_kleinV_s10 (u : R) :
    (3125 - 33022 * u ^ 5 - 3003 * u ^ 10) * kleinH u +
      (679478 * u ^ 4 + 1485989 * u ^ 9 - 684695 * u ^ 14 + 3003 * u ^ 19) * kleinV u = 3125 := by
  unfold kleinH kleinV
  ring

theorem bezout_kleinH_kleinT_s10 (u : R) :
    (950431323 + 20237705983 * u ^ 5 - 103588896 * u ^ 10 + 20237108822 * u ^ 15
        - 1055557719 * u ^ 20 - 2022161 * u ^ 25) * kleinH u +
      (455818677 + 1001301767 * u ^ 5 - 461063031 * u ^ 10 + 2022161 * u ^ 15) * kleinT u =
      1406250000 := by
  unfold kleinH kleinT
  ring

theorem kleinT_sq_sub_kleinH_cube' (u : R) : kleinT u ^ 2 - kleinH u ^ 3 = 1728 * kleinV u ^ 5 := by
  unfold kleinT kleinH kleinV
  ring

theorem natDegree_kleinH_X_le [Nontrivial R] : (kleinH (X : R[X])).natDegree ≤ 20 := by
  unfold kleinH
  compute_degree

theorem coeff_kleinH_X [Nontrivial R] : (kleinH (X : R[X])).coeff 20 = 1 := by
  unfold kleinH
  simp [coeff_X_pow, coeff_one, ← C_ofNat, coeff_C_mul]

theorem natDegree_kleinV_X_le [Nontrivial R] : (kleinV (X : R[X])).natDegree ≤ 11 := by
  unfold kleinV
  compute_degree

end Bezout

section Datum

variable {K : Type*} [Field K]

theorem IsKleinDatum.kleinH_ne_zero_s10 [CharZero K] {a b u₀ : K} (h : IsKleinDatum a b u₀) (ha : a ≠ 0) :
    kleinH u₀ ≠ 0 := by
  intro hH
  obtain ⟨heq, hV⟩ := h
  rw [hH, zero_pow three_ne_zero, zero_mul, zero_add] at heq
  have : (6912 : K) ≠ 0 := by norm_num
  exact hV (eq_zero_of_pow_eq_zero (eq_zero_of_ne_zero_of_mul_left_eq_zero (mul_ne_zero this (pow_ne_zero 3 ha)) heq))

theorem IsKleinDatum.disc_ne_zero_s10 [CharZero K] {a b u₀ : K} (h : IsKleinDatum a b u₀) (ha : a ≠ 0) :
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  intro hD
  obtain ⟨heq, hV⟩ := h
  rw [hD, mul_zero, zero_add] at heq
  have : (6912 : K) ≠ 0 := by norm_num
  exact hV (eq_zero_of_pow_eq_zero (eq_zero_of_ne_zero_of_mul_left_eq_zero (mul_ne_zero this (pow_ne_zero 3 ha)) heq))

namespace IsKleinDatum

private theorem _root_.RubinSilverberg.IsKleinDatum.kleinT_sq_mul_datum {a b u₀ : K} (h : IsKleinDatum a b u₀) :
    kleinT u₀ ^ 2 * (4 * a ^ 3 + 27 * b ^ 2) = 46656 * b ^ 2 * kleinV u₀ ^ 5 := by
  have hs := kleinT_sq_sub_kleinH_cube' u₀
  linear_combination (4 * a ^ 3 + 27 * b ^ 2) * hs + h.1

end IsKleinDatum
p2m_export "RubinSilverberg" "IsKleinDatum.kleinT_sq_mul_datum"

theorem IsKleinDatum.kleinT_ne_zero_s10 [CharZero K] {a b u₀ : K} (h : IsKleinDatum a b u₀) (hb : b ≠ 0) :
    kleinT u₀ ≠ 0 := by
  intro hT
  have heq := h.kleinT_sq_mul_datum
  rw [hT, zero_pow two_ne_zero, zero_mul] at heq
  have : (46656 : K) ≠ 0 := by norm_num
  exact h.2 (eq_zero_of_pow_eq_zero
    (eq_zero_of_ne_zero_of_mul_left_eq_zero (mul_ne_zero this (pow_ne_zero 2 hb)) heq.symm))

theorem exists_isKleinDatum_s10 [IsAlgClosed K] [CharZero K] (a b : K)
    (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : ∃ u₀ : K, IsKleinDatum a b u₀ := by

  set P : K[X] := C (4 * a ^ 3 + 27 * b ^ 2) * kleinH X ^ 3 + C (6912 * a ^ 3) * kleinV X ^ 5 with hP
  have hcoeff : P.coeff 60 = 4 * a ^ 3 + 27 * b ^ 2 := by
    have h1 : (kleinH (X : K[X]) ^ 3).coeff 60 = 1 := by
      have := coeff_pow_of_natDegree_le (natDegree_kleinH_X_le (R := K)) (m := 3)
      rw [show 3 * 20 = 60 from rfl, coeff_kleinH_X, one_pow] at this
      exact this
    have h2 : (kleinV (X : K[X]) ^ 5).coeff 60 = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      calc (kleinV (X : K[X]) ^ 5).natDegree ≤ 5 * (kleinV (X : K[X])).natDegree := natDegree_pow_le
        _ ≤ 5 * 11 := Nat.mul_le_mul_left 5 natDegree_kleinV_X_le
        _ < 60 := by norm_num
    rw [hP, coeff_add, coeff_C_mul, coeff_C_mul, h1, h2, mul_one, mul_zero, add_zero]
  have hdeg : P.degree ≠ 0 := by
    intro h0
    have h60 : 60 ≤ P.natDegree := le_natDegree_of_ne_zero (by rw [hcoeff]; exact hD)
    have := natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_root P hdeg
  have heval : kleinH u₀ ^ 3 * (4 * a ^ 3 + 27 * b ^ 2) + 6912 * a ^ 3 * kleinV u₀ ^ 5 = 0 := by
    have h := hu₀
    rw [IsRoot.def, hP, eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_pow,
      ← coe_evalRingHom, map_kleinH, map_kleinV, coe_evalRingHom, eval_X] at h
    linear_combination h
  refine ⟨u₀, heval, fun hV ↦ ?_⟩

  have hH : kleinH u₀ = 0 := by
    rw [hV, zero_pow (by norm_num), mul_zero, add_zero] at heval
    exact eq_zero_of_pow_eq_zero (eq_zero_of_ne_zero_of_mul_right_eq_zero hD heval)
  have hbez := bezout_kleinH_kleinV_s10 u₀
  rw [hH, hV, mul_zero, mul_zero, add_zero] at hbez
  norm_num at hbez

end Datum

end RubinSilverberg

p2m_open "RubinSilverberg P2MW.S_RubinSilverberg_exists_isKleinDatum.RubinSilverberg"

theorem solution {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] (a b : K) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : ∃ u₀ : K, RubinSilverberg.IsKleinDatum a b u₀ :=
  RubinSilverberg.exists_isKleinDatum_s10 a b hD
end P2MW.S_RubinSilverberg_exists_isKleinDatum
end

-- Theorems/Thm_RubinSilverberg_exists_isKleinDatum.lean
section
open RubinSilverberg
theorem RubinSilverberg.exists_isKleinDatum {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] (a b : K) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : ∃ u₀ : K, RubinSilverberg.IsKleinDatum a b u₀ := by level50_revert_exact @_root_.P2MW.S_RubinSilverberg_exists_isKleinDatum.solution
#print axioms RubinSilverberg.exists_isKleinDatum
end

-- P2M/Sol/S_RubinSilverberg_rsBeta_sub_mul_rsGamma.lean
section
namespace P2MW.S_RubinSilverberg_rsBeta_sub_mul_rsGamma

open RubinSilverberg

theorem solution {K : Type*} [Field K] (u : K) (hu : u ≠ 0) (hf : u ^ 10 + 11 * u ^ 5 - 1 ≠ 0) : rsBeta u - u * rsGamma u = -(kleinT u * kleinH u) / (144 * u ^ 4 * (u ^ 10 + 11 * u ^ 5 - 1) ^ 4) := by
  have _h := hf
  unfold rsBeta rsGamma kleinH
  field_simp
  ring
end P2MW.S_RubinSilverberg_rsBeta_sub_mul_rsGamma
end

-- Theorems/Thm_RubinSilverberg_rsBeta_sub_mul_rsGamma.lean
section
open RubinSilverberg
theorem RubinSilverberg.rsBeta_sub_mul_rsGamma {K : Type*} [Field K] (u : K) (hu : u ≠ 0) (hf : u ^ 10 + 11 * u ^ 5 - 1 ≠ 0) : rsBeta u - u * rsGamma u = -(kleinT u * kleinH u) / (144 * u ^ 4 * (u ^ 10 + 11 * u ^ 5 - 1) ^ 4) := by level50_revert_exact @_root_.P2MW.S_RubinSilverberg_rsBeta_sub_mul_rsGamma.solution
#print axioms RubinSilverberg.rsBeta_sub_mul_rsGamma
end

-- P2M/Sol/S_RubinSilverberg_exists_int_kleinVHom_ne_zero.lean
section
namespace P2MW.S_RubinSilverberg_exists_int_kleinVHom_ne_zero

open Polynomial RubinSilverberg

namespace Slope

variable {K : Type*} [Field K] [CharZero K]

theorem map_kleinVHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n d : R) :
    f (kleinVHom n d) = kleinVHom (f n) (f d) := by
  simp [kleinVHom, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem kleinVHom_smul_row {R : Type*} [CommRing R] (c n d : R) : kleinVHom (c * n) (c * d) = c ^ 12 * kleinVHom n d := by
  unfold kleinVHom; ring

theorem exists_int_kleinVHom_ne_zero (β γ u₀ : K) (hV : kleinV u₀ ≠ 0) :
    ∃ l : ℤ, kleinVHom (β + l * u₀) (γ + l) ≠ 0 := by
  classical

  set r : K[X] := kleinVHom (C u₀ + C β * X) (1 + C γ * X) with hr
  have hr0 : r.eval 0 = kleinV u₀ := by
    rw [hr, ← coe_evalRingHom, map_kleinVHom]
    simp [kleinVHom, kleinV]
  have hrne : r ≠ 0 := fun h ↦ hV (by rw [← hr0, h, eval_zero])

  have hinj : Function.Injective (fun n : ℕ ↦ ((n + 1 : ℕ) : K)⁻¹) := by
    intro m n hmn
    have := inv_injective hmn
    exact_mod_cast (Nat.succ_injective (Nat.cast_injective this) : m = n)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ((n + 1 : ℕ) : K)⁻¹ ∉ r.roots.toFinset := by
    by_contra h
    push Not at h
    exact not_injective_infinite_finite (fun n : ℕ ↦ (⟨_, h n⟩ : r.roots.toFinset))
      (fun m n hmn ↦ hinj (congrArg Subtype.val hmn))
  rw [Multiset.mem_toFinset, mem_roots hrne, IsRoot.def] at hn
  refine ⟨(n + 1 : ℕ), ?_⟩
  set L : K := ((n + 1 : ℕ) : K) with hL
  have hL0 : L ≠ 0 := by rw [hL]; exact_mod_cast Nat.succ_ne_zero n
  have e : kleinVHom (β + ((n + 1 : ℕ) : ℤ) * u₀) (γ + ((n + 1 : ℕ) : ℤ)) = L ^ 12 * r.eval L⁻¹ := by
    rw [hr, ← coe_evalRingHom, map_kleinVHom, coe_evalRingHom]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_one]
    rw [← kleinVHom_smul_row]
    have hc : (((n + 1 : ℕ) : ℤ) : K) = L := by rw [hL]; push_cast; ring
    rw [hc]
    congr 1 <;> field_simp <;> ring
  rw [e]
  exact mul_ne_zero (pow_ne_zero 12 hL0) hn

end Slope

open RubinSilverberg in

theorem solution {K : Type*} [Field K] [CharZero K] (β γ u₀ : K) (hV : kleinV u₀ ≠ 0) : ∃ l : ℤ, kleinVHom (β + l * u₀) (γ + l) ≠ 0 :=
  Slope.exists_int_kleinVHom_ne_zero β γ u₀ hV
end P2MW.S_RubinSilverberg_exists_int_kleinVHom_ne_zero
end

-- Theorems/Thm_RubinSilverberg_exists_int_kleinVHom_ne_zero.lean
section
open RubinSilverberg
theorem RubinSilverberg.exists_int_kleinVHom_ne_zero {K : Type*} [Field K] [CharZero K] (β γ u₀ : K) (hV : kleinV u₀ ≠ 0) : ∃ l : ℤ, kleinVHom (β + l * u₀) (γ + l) ≠ 0 := by level50_revert_exact @_root_.P2MW.S_RubinSilverberg_exists_int_kleinVHom_ne_zero.solution
#print axioms RubinSilverberg.exists_int_kleinVHom_ne_zero
end

-- P2M/Sol/S_RubinSilverberg_disc_coeff_ne_zero.lean
section
namespace P2MW.S_RubinSilverberg_disc_coeff_ne_zero

open Polynomial RubinSilverberg

namespace Glue

theorem syzHom_row {R : Type*} [CommRing R] (n d : R) :
    kleinTHom n d ^ 2 - kleinHHom n d ^ 3 = 1728 * kleinVHom n d ^ 5 := by
  unfold kleinTHom kleinHHom kleinVHom; ring
theorem syz_row {R : Type*} [CommRing R] (u : R) : kleinT u ^ 2 - kleinH u ^ 3 = 1728 * kleinV u ^ 5 := by
  unfold kleinT kleinH kleinV; ring
theorem kleinH_ne_row {K : Type*} [Field K] [CharZero K] {a b u₀ : K} (h : IsKleinDatum a b u₀) (ha : a ≠ 0) :
    kleinH u₀ ≠ 0 := h.kleinH_ne_zero ha
theorem kleinT_ne_row {K : Type*} [Field K] [CharZero K] {a b u₀ : K} (h : IsKleinDatum a b u₀) (hb : b ≠ 0) :
    kleinT u₀ ≠ 0 := h.kleinT_ne_zero hb

section maps
variable {R S : Type*} [CommRing R] [CommRing S] {Φ : Type*} [FunLike Φ R S] [RingHomClass Φ R S]
theorem map_kleinH (f : Φ) (u : R) : f (kleinH u) = kleinH (f u) := by
  simp [kleinH, map_sub, map_add, map_mul, map_pow, map_ofNat]
theorem map_kleinT (f : Φ) (u : R) : f (kleinT u) = kleinT (f u) := by
  simp [kleinT, map_sub, map_add, map_mul, map_pow, map_ofNat]
theorem map_kleinHHom (f : Φ) (n d : R) : f (kleinHHom n d) = kleinHHom (f n) (f d) := by
  simp [kleinHHom, map_sub, map_add, map_mul, map_pow, map_ofNat]
theorem map_kleinTHom (f : Φ) (n d : R) : f (kleinTHom n d) = kleinTHom (f n) (f d) := by
  simp [kleinTHom, map_sub, map_add, map_mul, map_pow, map_ofNat]
end maps

section fieldmaps
variable {K L : Type*} [Field K] [Field L] {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L]
theorem map_rsBeta (f : Φ) (u : K) : f (rsBeta u) = rsBeta (f u) := by
  simp [rsBeta, map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat, map_kleinT]
theorem map_rsGamma (f : Φ) (u : K) : f (rsGamma u) = rsGamma (f u) := by
  simp [rsGamma, map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat, map_kleinT]
end fieldmaps

section aeval
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem rsFamilyA_eq_aeval (a u₀ l : K) (x : F) :
    rsFamilyA (algebraMap K F a) (algebraMap K F u₀) (algebraMap K F l) x =
      aeval x (C (a / kleinH u₀) *
        kleinHHom (C (rsBeta u₀ + l * u₀) * X + C u₀) (C (rsGamma u₀ + l) * X + 1)) := by
  rw [map_mul, map_kleinHHom, aeval_C]
  simp only [map_add, map_mul, aeval_C, aeval_X, map_one, rsFamilyA, rsNum, rsDen, ← map_rsBeta,
    ← map_rsGamma, ← map_kleinH, map_div₀]
  ring

theorem rsFamilyB_eq_aeval (b u₀ l : K) (x : F) :
    rsFamilyB (algebraMap K F b) (algebraMap K F u₀) (algebraMap K F l) x =
      aeval x (C (b / kleinT u₀) *
        kleinTHom (C (rsBeta u₀ + l * u₀) * X + C u₀) (C (rsGamma u₀ + l) * X + 1)) := by
  rw [map_mul, map_kleinTHom, aeval_C]
  simp only [map_add, map_mul, aeval_C, aeval_X, map_one, rsFamilyB, rsNum, rsDen, ← map_rsBeta,
    ← map_rsGamma, ← map_kleinT, map_div₀]
  ring

end aeval

section eta
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [Infinite F]

theorem map_eq_rsFamilyA_poly {a l : K} {u₀ : F} {pa : K[X]}
    (h : ∀ t : F, rsFamilyA (algebraMap K F a) u₀ (algebraMap K F l) t = (pa.map (algebraMap K F)).eval t) :
    pa.map (algebraMap K F) = C (algebraMap K F a / kleinH u₀) *
      kleinHHom (C (rsBeta u₀ + algebraMap K F l * u₀) * X + C u₀) (C (rsGamma u₀ + algebraMap K F l) * X + 1) := by
  apply Polynomial.funext
  intro t
  rw [← h t, ← coe_aeval_eq_eval, ← rsFamilyA_eq_aeval (K := F) (F := F)]
  simp

theorem map_eq_rsFamilyB_poly {b l : K} {u₀ : F} {pb : K[X]}
    (h : ∀ t : F, rsFamilyB (algebraMap K F b) u₀ (algebraMap K F l) t = (pb.map (algebraMap K F)).eval t) :
    pb.map (algebraMap K F) = C (algebraMap K F b / kleinT u₀) *
      kleinTHom (C (rsBeta u₀ + algebraMap K F l * u₀) * X + C u₀) (C (rsGamma u₀ + algebraMap K F l) * X + 1) := by
  apply Polynomial.funext
  intro t
  rw [← h t, ← coe_aeval_eq_eval, ← rsFamilyB_eq_aeval (K := F) (F := F)]
  simp

end eta

section coeff
variable {F : Type*} [Field F]

theorem coeff_linpow (p u q : F) (i j : ℕ) :
    ((C p * X + C u) ^ i * (C q * X + 1) ^ j).coeff (i + j) = p ^ i * q ^ j := by
  have h1 : (C p * X + C u).natDegree ≤ 1 := by compute_degree
  have h2 : (C q * X + (1 : F[X])).natDegree ≤ 1 := by compute_degree
  rw [coeff_mul_add_eq_of_natDegree_le (df := i) (dg := j)]
  · have e1 := coeff_pow_of_natDegree_le (m := i) h1
    have e2 := coeff_pow_of_natDegree_le (m := j) h2
    rw [mul_one] at e1 e2
    rw [e1, e2]
    simp [coeff_one]
  · exact natDegree_pow_le_of_le i h1 |>.trans (by omega)
  · exact natDegree_pow_le_of_le j h2 |>.trans (by omega)

theorem coeff_kleinHHom_lin (p u q : F) :
    (kleinHHom (C p * X + C u) (C q * X + 1)).coeff 20 = kleinHHom p q := by
  have e : ∀ i j : ℕ, i + j = 20 → ((C p * X + C u) ^ i * (C q * X + 1) ^ j).coeff 20 = p ^ i * q ^ j := by
    intro i j hij; rw [← hij]; exact coeff_linpow p u q i j
  have e20 : ((C p * X + C u) ^ 20).coeff 20 = p ^ 20 := by simpa using e 20 0 rfl
  have e0 : ((C q * X + (1 : F[X])) ^ 20).coeff 20 = q ^ 20 := by simpa using e 0 20 rfl
  simp only [kleinHHom, coeff_add, coeff_sub]
  rw [show (228 : F[X]) = C 228 from (map_ofNat C 228).symm, show (494 : F[X]) = C 494 from (map_ofNat C 494).symm]
  simp only [mul_assoc, coeff_C_mul]
  rw [e20, e0, e 15 5 rfl, e 10 10 rfl, e 5 15 rfl]

theorem coeff_kleinTHom_lin (p u q : F) :
    (kleinTHom (C p * X + C u) (C q * X + 1)).coeff 30 = kleinTHom p q := by
  have e : ∀ i j : ℕ, i + j = 30 → ((C p * X + C u) ^ i * (C q * X + 1) ^ j).coeff 30 = p ^ i * q ^ j := by
    intro i j hij; rw [← hij]; exact coeff_linpow p u q i j
  have e30 : ((C p * X + C u) ^ 30).coeff 30 = p ^ 30 := by simpa using e 30 0 rfl
  have e0 : ((C q * X + (1 : F[X])) ^ 30).coeff 30 = q ^ 30 := by simpa using e 0 30 rfl
  simp only [kleinTHom, coeff_add, coeff_sub]
  rw [show (522 : F[X]) = C 522 from (map_ofNat C 522).symm, show (10005 : F[X]) = C 10005 from (map_ofNat C 10005).symm]
  simp only [mul_assoc, coeff_C_mul]
  rw [e30, e0, e 25 5 rfl, e 20 10 rfl, e 10 20 rfl, e 5 25 rfl]

end coeff

section disc
variable {K F : Type*} [Field K] [Field F] [CharZero F] [Algebra K F]

omit [CharZero F] in
private theorem infinite_F [CharZero F] : Infinite F := Infinite.of_injective _ Nat.cast_injective

theorem disc_coeff_ne_zero {a b l : K} {u₀ : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hu₀ : IsKleinDatum (algebraMap K F a) (algebraMap K F b) u₀)
    (hV : kleinVHom (rsBeta u₀ + algebraMap K F l * u₀) (rsGamma u₀ + algebraMap K F l) ≠ 0)
    {pa pb : K[X]}
    (hpa : ∀ t : F, rsFamilyA (algebraMap K F a) u₀ (algebraMap K F l) t = (pa.map (algebraMap K F)).eval t)
    (hpb : ∀ t : F, rsFamilyB (algebraMap K F b) u₀ (algebraMap K F l) t = (pb.map (algebraMap K F)).eval t) :
    4 * pa.coeff 20 ^ 3 + 27 * pb.coeff 30 ^ 2 ≠ 0 := by
  have := infinite_F (F := F)
  set A := algebraMap K F a
  set B := algebraMap K F b
  set L := algebraMap K F l
  have hA : A ≠ 0 := (_root_.map_ne_zero _).mpr ha
  have hB : B ≠ 0 := (_root_.map_ne_zero _).mpr hb
  have hH0 := kleinH_ne_row hu₀ hA
  have hT0 := kleinT_ne_row hu₀ hB
  have hrel : 27 * B ^ 2 * kleinH u₀ ^ 3 + 4 * A ^ 3 * kleinT u₀ ^ 2 = 0 := by
    linear_combination hu₀.1 + 4 * A ^ 3 * syz_row u₀
  set p := rsBeta u₀ + L * u₀
  set q := rsGamma u₀ + L
  have h20 : algebraMap K F (pa.coeff 20) = A / kleinH u₀ * kleinHHom p q := by
    rw [← coeff_map, map_eq_rsFamilyA_poly hpa, coeff_C_mul, coeff_kleinHHom_lin]
  have h30 : algebraMap K F (pb.coeff 30) = B / kleinT u₀ * kleinTHom p q := by
    rw [← coeff_map, map_eq_rsFamilyB_poly hpb, coeff_C_mul, coeff_kleinTHom_lin]
  intro h0
  have h1 := congrArg (algebraMap K F) h0
  rw [map_add, map_mul, map_mul, map_pow, map_pow, h20, h30, map_ofNat, map_ofNat, map_zero] at h1
  have hsyz := syzHom_row p q

  have h2 : 4 * A ^ 3 * kleinT u₀ ^ 2 * (kleinHHom p q ^ 3 - kleinTHom p q ^ 2) = 0 := by
    field_simp at h1
    linear_combination h1 - kleinTHom p q ^ 2 * hrel
  rw [show kleinHHom p q ^ 3 - kleinTHom p q ^ 2 = -(1728 * kleinVHom p q ^ 5) by linear_combination -hsyz] at h2
  have : kleinVHom p q ^ 5 = 0 := by
    have h3 : (4 * A ^ 3 * kleinT u₀ ^ 2 * 1728) * kleinVHom p q ^ 5 = 0 := by linear_combination -h2
    exact (mul_eq_zero.mp h3).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hA)) (pow_ne_zero 2 hT0)) (by norm_num))
  exact hV (pow_eq_zero_iff (by norm_num) |>.mp this)

end disc

end Glue

open RubinSilverberg in

theorem solution {K F : Type*} [Field K] [Field F] [CharZero F] [Algebra K F] {a b l : K} {u₀ : F} (ha : a ≠ 0) (hb : b ≠ 0) (hu₀ : IsKleinDatum (algebraMap K F a) (algebraMap K F b) u₀) (hV : kleinVHom (rsBeta u₀ + algebraMap K F l * u₀) (rsGamma u₀ + algebraMap K F l) ≠ 0) {pa pb : Polynomial K} (hpa : ∀ t : F, rsFamilyA (algebraMap K F a) u₀ (algebraMap K F l) t = (pa.map (algebraMap K F)).eval t) (hpb : ∀ t : F, rsFamilyB (algebraMap K F b) u₀ (algebraMap K F l) t = (pb.map (algebraMap K F)).eval t) : 4 * pa.coeff 20 ^ 3 + 27 * pb.coeff 30 ^ 2 ≠ 0 :=
  Glue.disc_coeff_ne_zero ha hb hu₀ hV hpa hpb
end P2MW.S_RubinSilverberg_disc_coeff_ne_zero
end

-- Theorems/Thm_RubinSilverberg_disc_coeff_ne_zero.lean
section
open RubinSilverberg
theorem RubinSilverberg.disc_coeff_ne_zero {K F : Type*} [Field K] [Field F] [CharZero F] [Algebra K F] {a b l : K} {u₀ : F} (ha : a ≠ 0) (hb : b ≠ 0) (hu₀ : IsKleinDatum (algebraMap K F a) (algebraMap K F b) u₀) (hV : kleinVHom (rsBeta u₀ + algebraMap K F l * u₀) (rsGamma u₀ + algebraMap K F l) ≠ 0) {pa pb : Polynomial K} (hpa : ∀ t : F, rsFamilyA (algebraMap K F a) u₀ (algebraMap K F l) t = (pa.map (algebraMap K F)).eval t) (hpb : ∀ t : F, rsFamilyB (algebraMap K F b) u₀ (algebraMap K F l) t = (pb.map (algebraMap K F)).eval t) : 4 * pa.coeff 20 ^ 3 + 27 * pb.coeff 30 ^ 2 ≠ 0 := by level50_revert_exact @_root_.P2MW.S_RubinSilverberg_disc_coeff_ne_zero.solution
#print axioms RubinSilverberg.disc_coeff_ne_zero
end
