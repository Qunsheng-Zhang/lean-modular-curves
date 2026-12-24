/- Adapted from Anthropic FLT, 6e837e75355538c7f80bab5b956861e86c4eacc2.
   Apache-2.0, see Definitions/LICENSE and NOTICE. The source paths are marked
   below. Each original file has its own section. -/
import Level50Port
import Level50IndexDefs
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.PrimePow


-- P2M/Sol/S_ModularCurve_dedekindPsi_prime_pow.lean
section
namespace P2MW.S_ModularCurve_dedekindPsi_prime_pow

p2m_open "ModularCurve Finset Nat Finset.Nat"

theorem solution (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) :
    dedekindPsi (p ^ k) = p ^ k + p ^ (k - 1) := by
  have hsqfree : ∀ j, Squarefree (p ^ j) ↔ j ≤ 1 := fun j => by
    constructor
    · intro hsq
      by_contra hj
      exact hp.one_lt.ne'
        (Nat.isUnit_iff.mp (hsq p (by rw [← pow_two]; exact pow_dvd_pow p (by omega))))
    · intro hj
      interval_cases j
      · simp
      · simpa using hp.prime.squarefree
  have hfilter : {d ∈ (p ^ k).divisors | Squarefree d} = {1, p} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, -⟩, hsq⟩
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have : j ≤ 1 := (hsqfree j).mp hsq
      interval_cases j
      · exact Or.inl (pow_zero p)
      · exact Or.inr (pow_one p)
    · rintro (rfl | rfl)
      · exact ⟨⟨one_dvd _, pow_ne_zero _ hp.pos.ne'⟩, squarefree_one⟩
      · exact ⟨⟨dvd_pow_self _ hk, pow_ne_zero _ hp.pos.ne'⟩, hp.prime.squarefree⟩
  have hdiv : p ^ k / p = p ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    exact Nat.mul_div_cancel _ hp.pos
  rw [dedekindPsi, hfilter, Finset.sum_pair hp.one_lt.ne, Nat.div_one, hdiv]
end P2MW.S_ModularCurve_dedekindPsi_prime_pow
end

-- Theorems/Thm_ModularCurve_dedekindPsi_prime_pow.lean
section
open ModularCurve
theorem ModularCurve.dedekindPsi_prime_pow (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) : dedekindPsi (p ^ k) = p ^ k + p ^ (k - 1) := by level50_revert_exact @_root_.P2MW.S_ModularCurve_dedekindPsi_prime_pow.solution
end

-- P2M/Sol/S_ModularCurve_dedekindPsi_mul_of_coprime.lean
section
namespace P2MW.S_ModularCurve_dedekindPsi_mul_of_coprime

set_option autoImplicit false

noncomputable section

open Polynomial

namespace ModularCurve
p2m_export "ModularCurve" "qExpand qExpand_qExpand jq jqN dedekindPsi evalAtJ evalAtJ_X ModularPolynomialData"
p2m_open "ModularCurve"

section DedekindPsi

p2m_open "Finset Nat Finset.Nat ArithmeticFunction"

private def squarefreeIndicator : ArithmeticFunction ℕ :=
  ⟨fun n => if Squarefree n then 1 else 0, by simp [not_squarefree_zero]⟩

@[scoped simp]
private theorem squarefreeIndicator_apply {n : ℕ} :
    squarefreeIndicator n = if Squarefree n then 1 else 0 :=
  rfl

private theorem isMultiplicative_squarefreeIndicator :
    squarefreeIndicator.IsMultiplicative := by
  refine ⟨by simp, fun {m n} h => ?_⟩
  simp only [squarefreeIndicator_apply, Nat.squarefree_mul h]
  by_cases hm : Squarefree m <;> by_cases hn : Squarefree n <;> simp [hm, hn]

private theorem dedekindPsi_eq_mul_apply (N : ℕ) :
    dedekindPsi N = (squarefreeIndicator * ArithmeticFunction.id) N :=
  calc dedekindPsi N
      = ∑ d ∈ N.divisors, squarefreeIndicator d * ArithmeticFunction.id (N / d) := by
        rw [dedekindPsi, sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : Squarefree d <;> simp [hd]
    _ = ∑ x ∈ N.divisorsAntidiagonal, squarefreeIndicator x.1 * ArithmeticFunction.id x.2 :=
        (Nat.sum_divisorsAntidiagonal fun d e =>
          squarefreeIndicator d * ArithmeticFunction.id e).symm
    _ = (squarefreeIndicator * ArithmeticFunction.id) N := ArithmeticFunction.mul_apply.symm

private theorem isMultiplicative_squarefreeIndicator_mul_id :
    (squarefreeIndicator * ArithmeticFunction.id).IsMultiplicative :=
  isMultiplicative_squarefreeIndicator.mul isMultiplicative_id

private theorem dedekindPsi_mul_of_coprime (M N : ℕ) (h : Nat.Coprime M N) :
    dedekindPsi (M * N) = dedekindPsi M * dedekindPsi N := by
  simp only [dedekindPsi_eq_mul_apply]
  exact isMultiplicative_squarefreeIndicator_mul_id.map_mul_of_coprime h

private theorem le_dedekindPsi (N : ℕ) (hN : N ≠ 0) : N ≤ dedekindPsi N := by
  rw [dedekindPsi]
  have h1 : (1 : ℕ) ∈ {d ∈ N.divisors | Squarefree d} :=
    Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hN, squarefree_one⟩
  simpa using Finset.single_le_sum (f := fun d => N / d) (fun d _ => Nat.zero_le _) h1

private theorem dedekindPsi_pos (N : ℕ) (hN : N ≠ 0) : 0 < dedekindPsi N :=
  lt_of_lt_of_le (Nat.pos_of_ne_zero hN) (le_dedekindPsi N hN)

end DedekindPsi

section FibrePoly

variable {K : Type*} [Field K]

private def fibrePoly (Φ : Polynomial (Polynomial ℤ)) (a : K) : Polynomial K :=
  Φ.map (Polynomial.eval₂RingHom (Int.castRingHom K) a)

private theorem monic_fibrePoly {Φ : Polynomial (Polynomial ℤ)} (hΦ : Φ.Monic) (a : K) :
    (fibrePoly Φ a).Monic :=
  hΦ.map _

private theorem natDegree_fibrePoly {Φ : Polynomial (Polynomial ℤ)} (hΦ : Φ.Monic) (a : K) :
    (fibrePoly Φ a).natDegree = Φ.natDegree :=
  hΦ.natDegree_map _

private theorem card_roots_fibrePoly_of_monic [IsAlgClosed K]
    {Φ : Polynomial (Polynomial ℤ)} (hΦ : Φ.Monic) (a : K) :
    Multiset.card (fibrePoly Φ a).roots = Φ.natDegree := by
  rw [← (IsAlgClosed.splits (fibrePoly Φ a)).natDegree_eq_card_roots]
  exact natDegree_fibrePoly hΦ a

private def compositeFibrePoly (Φ Φ' : Polynomial (Polynomial ℤ)) (a : K) : Polynomial K :=
  ((fibrePoly Φ a).roots.map fun b => fibrePoly Φ' b).prod

private theorem compositeFibrePoly_def (Φ Φ' : Polynomial (Polynomial ℤ)) (a : K) :
    compositeFibrePoly Φ Φ' a
      = ((fibrePoly Φ a).roots.map fun b => fibrePoly Φ' b).prod :=
  rfl

private theorem monic_compositeFibrePoly {Φ Φ' : Polynomial (Polynomial ℤ)} (hΦ' : Φ'.Monic)
    (a : K) : (compositeFibrePoly Φ Φ' a).Monic :=
  monic_multiset_prod_of_monic _ _ fun _ _ => monic_fibrePoly hΦ' _

end FibrePoly

section Lifts

private def resLiftInner (Φ : Polynomial (Polynomial ℤ)) :
    Polynomial (Polynomial (Polynomial ℤ)) :=
  Φ.map (Polynomial.C : Polynomial ℤ →+* Polynomial (Polynomial ℤ))

private def resLiftOuter (Φ' : Polynomial (Polynomial ℤ)) :
    Polynomial (Polynomial (Polynomial ℤ)) :=
  Φ'.eval₂ (Polynomial.mapRingHom (Int.castRingHom (Polynomial (Polynomial ℤ))))
    (Polynomial.C (Polynomial.X : Polynomial (Polynomial ℤ)))

private def resLiftOuterK (K : Type*) [Field K] (Φ' : Polynomial (Polynomial ℤ)) :
    Polynomial (Polynomial K) :=
  Φ'.eval₂ (Polynomial.mapRingHom (Int.castRingHom (Polynomial K)))
    (Polynomial.C (Polynomial.X : Polynomial K))

end Lifts

section Specialize

variable {K : Type*} [Field K]

private def specializeAt (a : K) :
    Polynomial (Polynomial ℤ) →+* Polynomial K :=
  Polynomial.mapRingHom (Polynomial.eval₂RingHom (Int.castRingHom K) a)

private theorem specializeAt_eq_fibrePoly (a : K) (Ψ : Polynomial (Polynomial ℤ)) :
    specializeAt a Ψ = fibrePoly Ψ a :=
  rfl

private theorem map_resLiftInner (Φ : Polynomial (Polynomial ℤ)) (a : K) :
    (resLiftInner Φ).map (specializeAt a)
      = (fibrePoly Φ a).map (Polynomial.C : K →+* Polynomial K) := by
  have h : (specializeAt (K := K) a).comp
        (Polynomial.C : Polynomial ℤ →+* Polynomial (Polynomial ℤ))
      = (Polynomial.C : K →+* Polynomial K).comp
          (Polynomial.eval₂RingHom (Int.castRingHom K) a) := by
    refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    simp [specializeAt]
  rw [resLiftInner, Polynomial.map_map, h, ← Polynomial.map_map]
  rfl

private theorem map_resLiftOuter (Φ' : Polynomial (Polynomial ℤ)) (a : K) :
    (resLiftOuter Φ').map (specializeAt a) = resLiftOuterK K Φ' := by
  have hF : (Polynomial.mapRingHom (specializeAt (K := K) a)).comp
        (Polynomial.mapRingHom (Int.castRingHom (Polynomial (Polynomial ℤ))))
      = Polynomial.mapRingHom (Int.castRingHom (Polynomial K)) := by
    refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    simp [specializeAt]
  have hX : (Polynomial.mapRingHom (specializeAt (K := K) a))
        (Polynomial.C (Polynomial.X : Polynomial (Polynomial ℤ)))
      = Polynomial.C (Polynomial.X : Polynomial K) := by
    simp [specializeAt]
  calc (resLiftOuter Φ').map (specializeAt a)
      = (Polynomial.mapRingHom (specializeAt a))
          (Φ'.eval₂ (Polynomial.mapRingHom
            (Int.castRingHom (Polynomial (Polynomial ℤ))))
            (Polynomial.C (Polynomial.X : Polynomial (Polynomial ℤ)))) := rfl
    _ = Φ'.eval₂ ((Polynomial.mapRingHom (specializeAt a)).comp
          (Polynomial.mapRingHom (Int.castRingHom (Polynomial (Polynomial ℤ)))))
          ((Polynomial.mapRingHom (specializeAt a))
            (Polynomial.C (Polynomial.X : Polynomial (Polynomial ℤ)))) :=
        Polynomial.hom_eval₂ ..
    _ = resLiftOuterK K Φ' := by rw [hF, hX]; rfl

private theorem eval_C_resLiftOuterK (Φ' : Polynomial (Polynomial ℤ)) (b : K) :
    (resLiftOuterK K Φ').eval (Polynomial.C b) = fibrePoly Φ' b := by
  have hF : (Polynomial.evalRingHom (Polynomial.C b : Polynomial K)).comp
        (Polynomial.mapRingHom (Int.castRingHom (Polynomial K)))
      = (Polynomial.C : K →+* Polynomial K).comp
          (Polynomial.eval₂RingHom (Int.castRingHom K) b) := by
    refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    simp
  have hX : (Polynomial.evalRingHom (Polynomial.C b : Polynomial K))
        (Polynomial.C (Polynomial.X : Polynomial K)) = Polynomial.X := by
    simp
  calc (resLiftOuterK K Φ').eval (Polynomial.C b)
      = (Polynomial.evalRingHom (Polynomial.C b))
          (Φ'.eval₂ (Polynomial.mapRingHom (Int.castRingHom (Polynomial K)))
            (Polynomial.C (Polynomial.X : Polynomial K))) := rfl
    _ = Φ'.eval₂ ((Polynomial.evalRingHom (Polynomial.C b)).comp
          (Polynomial.mapRingHom (Int.castRingHom (Polynomial K))))
          ((Polynomial.evalRingHom (Polynomial.C b))
            (Polynomial.C (Polynomial.X : Polynomial K))) := Polynomial.hom_eval₂ ..
    _ = fibrePoly Φ' b := by rw [hF, hX]; rfl

private theorem natDegree_resLiftOuterK_le (Φ' : Polynomial (Polynomial ℤ)) (a : K) :
    (resLiftOuterK K Φ').natDegree ≤ (resLiftOuter Φ').natDegree := by
  rw [← map_resLiftOuter Φ' a]
  exact Polynomial.natDegree_map_le

end Specialize

section BiResultant

private def biResultant (Φ Φ' : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  Polynomial.resultant (resLiftInner Φ) (resLiftOuter Φ')
    Φ.natDegree (resLiftOuter Φ').natDegree

variable {K : Type*} [Field K] [IsAlgClosed K]

private theorem fibrePoly_biResultant {Φ : Polynomial (Polynomial ℤ)}
    (Φ' : Polynomial (Polynomial ℤ)) (hΦ : Φ.Monic) (a : K) :
    fibrePoly (biResultant Φ Φ') a = compositeFibrePoly Φ Φ' a := by

  rw [← specializeAt_eq_fibrePoly, biResultant, ← Polynomial.resultant_map_map,
    map_resLiftInner, map_resLiftOuter]

  have hmono : ((fibrePoly Φ a).map (Polynomial.C : K →+* Polynomial K)).Monic :=
    (monic_fibrePoly hΦ a).map _
  have hdeg : ((fibrePoly Φ a).map (Polynomial.C : K →+* Polynomial K)).natDegree
      = Φ.natDegree :=
    ((monic_fibrePoly hΦ a).natDegree_map _).trans (hΦ.natDegree_map _)
  have hsplit : ((fibrePoly Φ a).map (Polynomial.C : K →+* Polynomial K)).Splits :=
    (IsAlgClosed.splits (fibrePoly Φ a)).map _

  rw [← hdeg, Polynomial.resultant_eq_prod_eval _ _ _
      (natDegree_resLiftOuterK_le Φ' a) hsplit, hmono.leadingCoeff, one_pow, one_mul]

  rw [(IsAlgClosed.splits (fibrePoly Φ a)).roots_map_of_injective Polynomial.C_injective,
    Multiset.map_map, compositeFibrePoly_def]

  congr 1
  exact Multiset.map_congr rfl fun b _ => eval_C_resLiftOuterK Φ' b

end BiResultant

section MonicDegree

private theorem natDegree_compositeFibrePoly {K : Type*} [Field K] [IsAlgClosed K]
    {Φ Φ' : Polynomial (Polynomial ℤ)} (hΦ : Φ.Monic) (hΦ' : Φ'.Monic) (a : K) :
    (compositeFibrePoly Φ Φ' a).natDegree = Φ.natDegree * Φ'.natDegree := by
  rw [compositeFibrePoly_def, natDegree_multiset_prod_of_monic _
    (fun _ hb => by
      obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp hb
      exact monic_fibrePoly hΦ' b)]
  rw [Multiset.map_map]
  have hsame : ((fibrePoly Φ a).roots.map fun b => (fibrePoly Φ' b).natDegree)
      = (fibrePoly Φ a).roots.map fun _ => Φ'.natDegree :=
    Multiset.map_congr rfl fun b _ => natDegree_fibrePoly hΦ' b
  rw [Function.comp_def, hsame, Multiset.map_const', Multiset.sum_replicate,
    card_roots_fibrePoly_of_monic hΦ a, smul_eq_mul]

local notation "ℚ̄" => AlgebraicClosure ℚ

private theorem intPoly_eq_C_of_forall_algebraicClosure_eval (p : Polynomial ℤ) (c : ℤ)
    (h : ∀ a : ℚ̄, p.eval₂ (Int.castRingHom ℚ̄) a = (c : ℚ̄)) :
    p = Polynomial.C c := by
  have hinj : Function.Injective (Int.castRingHom ℚ̄) := fun x y hxy =>
    Int.cast_injective (α := ℚ̄) hxy
  refine Polynomial.map_injective _ hinj ?_
  rw [Polynomial.map_C]
  refine Polynomial.funext fun a => ?_
  rw [Polynomial.eval_map, Polynomial.eval_C]
  exact h a

private theorem coeff_fibrePoly {K : Type*} [Field K] (Ψ : Polynomial (Polynomial ℤ))
    (a : K) (j : ℕ) :
    (fibrePoly Ψ a).coeff j = (Ψ.coeff j).eval₂ (Int.castRingHom K) a := by
  rw [fibrePoly, Polynomial.coeff_map, Polynomial.coe_eval₂RingHom]

private theorem eval₂_coeff_biResultant_eq_coeff_compositeFibrePoly {K : Type*} [Field K]
    [IsAlgClosed K] {Φ Φ' : Polynomial (Polynomial ℤ)} (hΦ : Φ.Monic) (a : K) (j : ℕ) :
    ((biResultant Φ Φ').coeff j).eval₂ (Int.castRingHom K) a
      = (compositeFibrePoly Φ Φ' a).coeff j := by
  rw [← fibrePoly_biResultant Φ' hΦ a, coeff_fibrePoly]

private theorem coeff_biResultant_natDegree_mul_natDegree
    {Φ Φ' : Polynomial (Polynomial ℤ)} (hΦ : Φ.Monic) (hΦ' : Φ'.Monic) :
    (biResultant Φ Φ').coeff (Φ.natDegree * Φ'.natDegree) = 1 := by
  have h := intPoly_eq_C_of_forall_algebraicClosure_eval
    ((biResultant Φ Φ').coeff (Φ.natDegree * Φ'.natDegree)) 1 ?_
  · simpa using h
  intro a
  rw [eval₂_coeff_biResultant_eq_coeff_compositeFibrePoly hΦ a, Int.cast_one,
    ← natDegree_compositeFibrePoly hΦ hΦ' a]
  exact (monic_compositeFibrePoly hΦ' a).coeff_natDegree

private theorem coeff_biResultant_eq_zero_of_natDegree_mul_lt
    {Φ Φ' : Polynomial (Polynomial ℤ)} (hΦ : Φ.Monic) (hΦ' : Φ'.Monic) {j : ℕ}
    (hj : Φ.natDegree * Φ'.natDegree < j) : (biResultant Φ Φ').coeff j = 0 := by
  have h := intPoly_eq_C_of_forall_algebraicClosure_eval ((biResultant Φ Φ').coeff j) 0 ?_
  · simpa using h
  intro a
  rw [eval₂_coeff_biResultant_eq_coeff_compositeFibrePoly hΦ a, Int.cast_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    ((natDegree_compositeFibrePoly hΦ hΦ' a).symm ▸ hj)

private theorem monic_biResultant {Φ Φ' : Polynomial (Polynomial ℤ)}
    (hΦ : Φ.Monic) (hΦ' : Φ'.Monic) : (biResultant Φ Φ').Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one (Φ.natDegree * Φ'.natDegree)
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hj =>
      coeff_biResultant_eq_zero_of_natDegree_mul_lt hΦ hΦ' hj)
    (coeff_biResultant_natDegree_mul_natDegree hΦ hΦ')

private theorem natDegree_biResultant {Φ Φ' : Polynomial (Polynomial ℤ)}
    (hΦ : Φ.Monic) (hΦ' : Φ'.Monic) :
    (biResultant Φ Φ').natDegree = Φ.natDegree * Φ'.natDegree :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hj =>
      coeff_biResultant_eq_zero_of_natDegree_mul_lt hΦ hΦ' hj)
    (by rw [coeff_biResultant_natDegree_mul_natDegree hΦ hΦ']; exact one_ne_zero)

end MonicDegree

section Engine

private def evalModularPair {R : Type*} [CommRing R] (x y : R)
    (Φ : Polynomial (Polynomial ℤ)) : R :=
  Φ.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom R) x) y

private theorem evalModularPair_eq_eval_fibrePoly {K : Type*} [Field K] (a b : K)
    (Φ : Polynomial (Polynomial ℤ)) :
    evalModularPair a b Φ = (fibrePoly Φ a).eval b := by
  rw [evalModularPair, fibrePoly, Polynomial.eval_map]

private theorem Polynomial.resultant_eq_zero_of_isRoot_isRoot {R : Type*} [CommRing R]
    {f g : R[X]} {b : R} (hf : f.IsRoot b) (hg : g.IsRoot b)
    {m n : ℕ} (hfm : f.natDegree ≤ m) (hgn : g.natDegree ≤ n) (hmn : m ≠ 0 ∨ n ≠ 0) :
    Polynomial.resultant f g m n = 0 := by
  obtain ⟨p, q, _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g hfm hgn hmn
  have heval := congrArg (Polynomial.eval b) hbez
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hf.eq_zero,
    hg.eq_zero, zero_mul, add_zero] at heval
  exact heval.symm

variable {K : Type*} [Field K]

private theorem eval_map_evalRingHom_resLiftOuterK (Φ' : Polynomial (Polynomial ℤ))
    (b c : K) :
    ((resLiftOuterK K Φ').map (Polynomial.evalRingHom c)).eval b
      = evalModularPair b c Φ' :=
  calc ((resLiftOuterK K Φ').map (Polynomial.evalRingHom c)).eval b
      = (resLiftOuterK K Φ').eval₂ (Polynomial.evalRingHom c)
          ((Polynomial.evalRingHom c) (Polynomial.C b)) := by
        rw [Polynomial.eval_map, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    _ = (Polynomial.evalRingHom c) ((resLiftOuterK K Φ').eval (Polynomial.C b)) :=
        Polynomial.eval₂_hom _ _
    _ = evalModularPair b c Φ' := by
        rw [eval_C_resLiftOuterK, Polynomial.coe_evalRingHom,
          evalModularPair_eq_eval_fibrePoly]

private theorem evalModularPair_biResultant_eq_zero_of_common
    {Φ Φ' : Polynomial (Polynomial ℤ)} (hΦ : Φ.Monic) (hΦpos : Φ.natDegree ≠ 0)
    {a b c : K} (hab : evalModularPair a b Φ = 0) (hbc : evalModularPair b c Φ' = 0) :
    evalModularPair a c (biResultant Φ Φ') = 0 := by

  rw [evalModularPair_eq_eval_fibrePoly, ← specializeAt_eq_fibrePoly, biResultant,
    ← Polynomial.resultant_map_map, map_resLiftInner, map_resLiftOuter,
    show Polynomial.eval c
        = ⇑(Polynomial.evalRingHom c : Polynomial K →+* K) from rfl,
    ← Polynomial.resultant_map_map, Polynomial.map_map]

  rw [show (Polynomial.evalRingHom c).comp (Polynomial.C : K →+* Polynomial K)
        = RingHom.id K from
      RingHom.ext fun _ => Polynomial.eval_C,
    Polynomial.map_id]

  refine Polynomial.resultant_eq_zero_of_isRoot_isRoot
    (b := b)
    ?_ ?_ (natDegree_fibrePoly hΦ a).le ?_ (Or.inl hΦpos)
  · rw [Polynomial.IsRoot, ← evalModularPair_eq_eval_fibrePoly]
    exact hab
  · rw [Polynomial.IsRoot, eval_map_evalRingHom_resLiftOuterK]
    exact hbc
  · exact Polynomial.natDegree_map_le.trans (natDegree_resLiftOuterK_le Φ' a)

end Engine

section QExpansion

namespace ModularPolynomialData p2m_export "ModularCurve.ModularPolynomialData" "monic eval_eq_zero natDegree_eq Φ" end ModularPolynomialData
namespace ModularPolynomialData
p2m_open_scoped "ModularCurve.ModularPolynomialData" in

private theorem _root_.ModularCurve.ModularPolynomialData.eval₂_qExpand_eq_zero {N : ℕ} [NeZero N]
    (data : ModularPolynomialData N) (ℓ : ℕ) [NeZero ℓ] :
    data.Φ.eval₂ ((qExpand ℚ ℓ).comp evalAtJ) (jqN (ℓ * N)) = 0 := by
  have h := congrArg (qExpand ℚ ℓ) data.eval_eq_zero
  rw [map_zero, Polynomial.hom_eval₂] at h
  rwa [show qExpand ℚ ℓ (jqN N) = jqN (ℓ * N) from qExpand_qExpand N ℓ jq] at h

end ModularPolynomialData
p2m_export "ModularCurve" "ModularPolynomialData.eval₂_qExpand_eq_zero"

private theorem evalAtJ_eq_eval₂RingHom_intCast_jq :
    evalAtJ = Polynomial.eval₂RingHom (Int.castRingHom (LaurentSeries ℚ)) jq := by
  refine Polynomial.ringHom_ext' ?_ ?_
  · exact Subsingleton.elim _ _
  · rw [evalAtJ_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem qExpand_comp_evalAtJ_eq_eval₂RingHom (m : ℕ) [NeZero m] :
    (qExpand ℚ m).comp evalAtJ
      = Polynomial.eval₂RingHom (Int.castRingHom (LaurentSeries ℚ)) (jqN m) := by
  refine Polynomial.ringHom_ext' ?_ ?_
  · exact Subsingleton.elim _ _
  · rw [RingHom.comp_apply, evalAtJ_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rfl

namespace ModularPolynomialData
p2m_open_scoped "ModularCurve.ModularPolynomialData" in

private theorem _root_.ModularCurve.ModularPolynomialData.eval₂_biResultant_eq_zero {m n : ℕ} [NeZero m]
    [NeZero n] (data : ModularPolynomialData m) (data' : ModularPolynomialData n) :
    (biResultant data.Φ data'.Φ).eval₂ evalAtJ (jqN (m * n)) = 0 := by

  rw [evalAtJ_eq_eval₂RingHom_intCast_jq,
    show (biResultant data.Φ data'.Φ).eval₂
          (Polynomial.eval₂RingHom (Int.castRingHom (LaurentSeries ℚ)) jq) (jqN (m * n))
        = evalModularPair jq (jqN (m * n)) (biResultant data.Φ data'.Φ) from rfl]

  have hmpos : data.Φ.natDegree ≠ 0 := by
    rw [data.natDegree_eq]
    exact (dedekindPsi_pos m (NeZero.ne m)).ne'

  refine evalModularPair_biResultant_eq_zero_of_common data.monic hmpos
    (b := jqN m) ?_ ?_
  ·
    show data.Φ.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom (LaurentSeries ℚ)) jq)
        (jqN m) = 0
    rw [← evalAtJ_eq_eval₂RingHom_intCast_jq]
    exact data.eval_eq_zero
  ·
    show data'.Φ.eval₂
        (Polynomial.eval₂RingHom (Int.castRingHom (LaurentSeries ℚ)) (jqN m))
        (jqN (m * n)) = 0
    rw [← qExpand_comp_evalAtJ_eq_eval₂RingHom]
    exact data'.eval₂_qExpand_eq_zero m

end ModularPolynomialData
p2m_export "ModularCurve" "ModularPolynomialData.eval₂_biResultant_eq_zero"
end QExpansion

namespace ModularPolynomialData
p2m_open_scoped "ModularCurve.ModularPolynomialData" in

private def _root_.ModularCurve.ModularPolynomialData.biResultantPacket {m n : ℕ} [NeZero m] [NeZero n]
    (data : ModularPolynomialData m) (data' : ModularPolynomialData n)
    (hmn : Nat.Coprime m n) :
    ModularPolynomialData (m * n) where
  Φ := biResultant data.Φ data'.Φ
  monic := monic_biResultant data.monic data'.monic
  natDegree_eq := by
    rw [natDegree_biResultant data.monic data'.monic, data.natDegree_eq, data'.natDegree_eq,
      dedekindPsi_mul_of_coprime m n hmn]
  eval_eq_zero := data.eval₂_biResultant_eq_zero data'

end ModularPolynomialData
p2m_export "ModularCurve" "ModularPolynomialData.biResultantPacket"

theorem nonempty_modularPolynomialData_mul_of_coprime {m n : ℕ} [NeZero m] [NeZero n]
    (data : ModularPolynomialData m) (data' : ModularPolynomialData n)
    (hmn : Nat.Coprime m n) : Nonempty (ModularPolynomialData (m * n)) :=
  ⟨data.biResultantPacket data' hmn⟩

end ModularCurve
p2m_reactivate "P2MW.S_ModularCurve_dedekindPsi_mul_of_coprime.ModularCurve"

end
p2m_reactivate "P2MW.S_ModularCurve_dedekindPsi_mul_of_coprime.ModularCurve"

open _root_.ModularCurve _root_.P2MW.S_ModularCurve_dedekindPsi_mul_of_coprime.ModularCurve ModularCurve.PhiGen in

theorem solution (M N : ℕ) (h : Nat.Coprime M N) : dedekindPsi (M * N) = dedekindPsi M * dedekindPsi N :=
  ModularCurve.dedekindPsi_mul_of_coprime M N h

#print axioms solution
end P2MW.S_ModularCurve_dedekindPsi_mul_of_coprime
end

-- Theorems/Thm_ModularCurve_dedekindPsi_mul_of_coprime.lean
section
open ModularCurve
theorem ModularCurve.dedekindPsi_mul_of_coprime (M N : ℕ) (h : Nat.Coprime M N) : dedekindPsi (M * N) = dedekindPsi M * dedekindPsi N := by level50_revert_exact @_root_.P2MW.S_ModularCurve_dedekindPsi_mul_of_coprime.solution
end

-- P2M/Sol/S_ModularCurve_card_projectiveLine_zmod.lean
section
namespace P2MW.S_ModularCurve_card_projectiveLine_zmod

namespace ModularCurve
p2m_export "ModularCurve" "IsUnimodularRow isUnimodularRow_one_left isUnimodularRow_one_right ProjectiveLine ProjectiveLine.map dedekindPsi dedekindPsi_one dedekindPsi_prime_pow dedekindPsi_mul_of_coprime"
p2m_open "ModularCurve"

section PrimePower

private theorem isUnit_zmod_prime_pow_iff {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (z : ZMod (p ^ k)) :
    IsUnit z ↔ ZMod.castHom (dvd_pow_self p hk) (ZMod p) z ≠ 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.pos.ne'⟩
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h hzero
    exact (h.map (ZMod.castHom (dvd_pow_self p hk) (ZMod p))).ne_zero hzero
  · intro h
    by_contra hz
    apply h

    have hval : ¬z.val.Coprime (p ^ k) := fun hcop =>
      hz (by rw [← ZMod.natCast_zmod_val z]; exact (ZMod.isUnit_iff_coprime _ _).mpr hcop)
    have hdvd : p ∣ z.val := by
      by_contra hndvd
      exact hval (((hp.coprime_iff_not_dvd).mpr hndvd).symm.pow_right k)
    calc ZMod.castHom (dvd_pow_self p hk) (ZMod p) z
        = ZMod.castHom (dvd_pow_self p hk) (ZMod p) ((z.val : ℕ) : ZMod (p ^ k)) := by
          rw [ZMod.natCast_zmod_val]
      _ = ((z.val : ℕ) : ZMod p) := map_natCast _ _
      _ = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd

namespace IsUnimodularRow p2m_export "ModularCurve.IsUnimodularRow" "map" end IsUnimodularRow
namespace IsUnimodularRow
p2m_open_scoped "ModularCurve.IsUnimodularRow" in

private theorem _root_.ModularCurve.IsUnimodularRow.isUnit_or_isUnit {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0)
    {a c : ZMod (p ^ k)} (h : IsUnimodularRow a c) : IsUnit a ∨ IsUnit c := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hcon
  rw [not_or] at hcon
  have ha : ZMod.castHom (dvd_pow_self p hk) (ZMod p) a = 0 := by
    by_contra hne
    exact hcon.1 ((isUnit_zmod_prime_pow_iff hp hk a).mpr hne)
  have hc : ZMod.castHom (dvd_pow_self p hk) (ZMod p) c = 0 := by
    by_contra hne
    exact hcon.2 ((isUnit_zmod_prime_pow_iff hp hk c).mpr hne)
  obtain ⟨x, y, hxy⟩ := h
  apply_fun ZMod.castHom (dvd_pow_self p hk) (ZMod p) at hxy
  rw [map_add, map_mul, map_mul, map_one, ha, hc, mul_zero, mul_zero, add_zero] at hxy
  exact zero_ne_one hxy

end IsUnimodularRow
p2m_export "ModularCurve" "IsUnimodularRow.isUnit_or_isUnit"

private noncomputable def isUnitSubtypeEquivUnits (M : Type*) [Monoid M] :
    { z : M // IsUnit z } ≃ Mˣ where
  toFun z := z.2.unit
  invFun u := ⟨u, u.isUnit⟩
  left_inv z := Subtype.ext z.2.unit_spec
  right_inv u := Units.ext u.isUnit.unit_spec

private theorem card_not_isUnit_zmod_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    Nat.card { z : ZMod (p ^ k) // ¬IsUnit z } = p ^ (k - 1) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.pos.ne'⟩
  classical

  have hsplit : Nat.card { z : ZMod (p ^ k) // IsUnit z } +
      Nat.card { z : ZMod (p ^ k) // ¬IsUnit z } = p ^ k := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (IsUnit ·)),
      Nat.card_eq_fintype_card, ZMod.card]

  have hunits : Nat.card { z : ZMod (p ^ k) // IsUnit z } = (p ^ k).totient := by
    rw [Nat.card_congr (isUnitSubtypeEquivUnits (ZMod (p ^ k))), Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]

  have htot : (p ^ k).totient + p ^ (k - 1) = p ^ k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hp1 : p - 1 + 1 = p := Nat.succ_pred_eq_of_pos hp.pos
    calc (p ^ (j + 1)).totient + p ^ (j + 1 - 1)
        = p ^ j * (p - 1) + p ^ j := by rw [Nat.totient_prime_pow_succ hp, Nat.add_sub_cancel]
      _ = p ^ j * (p - 1 + 1) := by ring
      _ = p ^ j * p := by rw [hp1]
      _ = p ^ (j + 1) := (pow_succ p j).symm
  omega

private theorem card_projectiveLine_prime_pow (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) :
    Nat.card (ProjectiveLine (ZMod (p ^ k))) = p ^ k + p ^ (k - 1) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.pos.ne'⟩

  let f : ZMod (p ^ k) ⊕ { z : ZMod (p ^ k) // ¬IsUnit z } → ProjectiveLine (ZMod (p ^ k)) :=
    fun s => Sum.rec (fun t => ⟦⟨(1, t), isUnimodularRow_one_left t⟩⟧)
      (fun m => ⟦⟨(m.1, 1), isUnimodularRow_one_right m.1⟩⟧) s
  have hbij : Function.Bijective f := by
    constructor
    · rintro (t | m) (t' | m') hff
      ·
        obtain ⟨u, h1, h2⟩ := Quotient.exact hff
        have h1' : (u : ZMod (p ^ k)) * 1 = 1 := h1
        have h2' : (u : ZMod (p ^ k)) * t = t' := h2
        rw [mul_one] at h1'
        rw [h1', one_mul] at h2'
        exact congrArg Sum.inl h2'
      ·
        obtain ⟨u, h1, _⟩ := Quotient.exact hff
        have h1' : (u : ZMod (p ^ k)) * 1 = m'.1 := h1
        exact absurd (h1' ▸ (u.isUnit.mul isUnit_one)) m'.2
      ·
        obtain ⟨u, h1, _⟩ := Quotient.exact hff
        have h1' : (u : ZMod (p ^ k)) * m.1 = 1 := h1
        exact absurd ⟨⟨m.1, u, (mul_comm m.1 u).trans h1', h1'⟩, rfl⟩ m.2
      ·
        obtain ⟨u, h1, h2⟩ := Quotient.exact hff
        have h1' : (u : ZMod (p ^ k)) * m.1 = m'.1 := h1
        have h2' : (u : ZMod (p ^ k)) * 1 = 1 := h2
        rw [mul_one] at h2'
        rw [h2', one_mul] at h1'
        exact congrArg Sum.inr (Subtype.ext h1')
    · intro q
      obtain ⟨v, rfl⟩ := Quotient.exists_rep q
      by_cases ha : IsUnit v.1.1
      ·
        refine ⟨Sum.inl ((ha.unit⁻¹ : (ZMod (p ^ k))ˣ) * v.1.2), Quotient.sound ⟨ha.unit, ?_, ?_⟩⟩
        · show (ha.unit : ZMod (p ^ k)) * 1 = v.1.1
          rw [mul_one, ha.unit_spec]
        · show (ha.unit : ZMod (p ^ k)) * ((ha.unit⁻¹ : (ZMod (p ^ k))ˣ) * v.1.2) = v.1.2
          rw [Units.mul_inv_cancel_left]
      ·
        have hc : IsUnit v.1.2 := (v.2.isUnit_or_isUnit hp hk).resolve_left ha
        have hm : ¬IsUnit ((hc.unit⁻¹ : (ZMod (p ^ k))ˣ) * v.1.1) := fun hcon => by
          have : IsUnit ((hc.unit : ZMod (p ^ k)) * ((hc.unit⁻¹ : (ZMod (p ^ k))ˣ) * v.1.1)) :=
            hc.unit.isUnit.mul hcon
          rw [Units.mul_inv_cancel_left] at this
          exact ha this
        refine ⟨Sum.inr ⟨(hc.unit⁻¹ : (ZMod (p ^ k))ˣ) * v.1.1, hm⟩,
          Quotient.sound ⟨hc.unit, ?_, ?_⟩⟩
        · show (hc.unit : ZMod (p ^ k)) * ((hc.unit⁻¹ : (ZMod (p ^ k))ˣ) * v.1.1) = v.1.1
          rw [Units.mul_inv_cancel_left]
        · show (hc.unit : ZMod (p ^ k)) * 1 = v.1.2
          rw [mul_one, hc.unit_spec]
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_sum, Nat.card_eq_fintype_card, ZMod.card,
    card_not_isUnit_zmod_prime_pow hp hk]

end PrimePower

section CRT

private def crtFst (M N : ℕ) (h : M.Coprime N) : ZMod (M * N) →+* ZMod M :=
  (RingHom.fst (ZMod M) (ZMod N)).comp (ZMod.chineseRemainder h).toRingHom

private def crtSnd (M N : ℕ) (h : M.Coprime N) : ZMod (M * N) →+* ZMod N :=
  (RingHom.snd (ZMod M) (ZMod N)).comp (ZMod.chineseRemainder h).toRingHom

private theorem crtFst_apply (M N : ℕ) (h : M.Coprime N) (z : ZMod (M * N)) :
    crtFst M N h z = (ZMod.chineseRemainder h z).1 :=
  rfl

private theorem crtSnd_apply (M N : ℕ) (h : M.Coprime N) (z : ZMod (M * N)) :
    crtSnd M N h z = (ZMod.chineseRemainder h z).2 :=
  rfl

private theorem card_projectiveLine_mul (M N : ℕ) [NeZero M] [NeZero N] (h : M.Coprime N) :
    Nat.card (ProjectiveLine (ZMod (M * N))) =
      Nat.card (ProjectiveLine (ZMod M)) * Nat.card (ProjectiveLine (ZMod N)) := by
  have : NeZero (M * N) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne N)⟩
  set e := ZMod.chineseRemainder h with he

  let F : ProjectiveLine (ZMod (M * N)) → ProjectiveLine (ZMod M) × ProjectiveLine (ZMod N) :=
    fun q => (ProjectiveLine.map (crtFst M N h) q, ProjectiveLine.map (crtSnd M N h) q)
  have hbij : Function.Bijective F := by
    constructor
    ·
      intro q q'
      refine Quotient.inductionOn₂ q q' ?_
      intro v w hvw
      obtain ⟨hM, hN⟩ := Prod.mk.injEq .. ▸ hvw
      obtain ⟨u₁, h1M, h2M⟩ := Quotient.exact hM
      obtain ⟨u₂, h1N, h2N⟩ := Quotient.exact hN
      have h1M' : (u₁ : ZMod M) * crtFst M N h v.1.1 = crtFst M N h w.1.1 := h1M
      have h2M' : (u₁ : ZMod M) * crtFst M N h v.1.2 = crtFst M N h w.1.2 := h2M
      have h1N' : (u₂ : ZMod N) * crtSnd M N h v.1.1 = crtSnd M N h w.1.1 := h1N
      have h2N' : (u₂ : ZMod N) * crtSnd M N h v.1.2 = crtSnd M N h w.1.2 := h2N

      have hUmul : e.symm (↑u₁, ↑u₂) * e.symm (↑u₁⁻¹, ↑u₂⁻¹) = 1 := by
        rw [← map_mul, Prod.mk_mul_mk, Units.mul_inv, Units.mul_inv]
        exact map_one e.symm
      have hUmul' : e.symm (↑u₁⁻¹, ↑u₂⁻¹) * e.symm (↑u₁, ↑u₂) = 1 :=
        (mul_comm _ _).trans hUmul

      have key : ∀ z z' : ZMod (M * N), (u₁ : ZMod M) * (e z).1 = (e z').1 →
          (u₂ : ZMod N) * (e z).2 = (e z').2 →
          e.symm (↑u₁, ↑u₂) * z = z' := by
        intro z z' hz1 hz2
        apply e.injective
        rw [map_mul, RingEquiv.apply_symm_apply]
        calc (((u₁ : ZMod M), (u₂ : ZMod N)) : ZMod M × ZMod N) * e z
            = (↑u₁ * (e z).1, ↑u₂ * (e z).2) := Prod.mk_mul_mk ..
          _ = ((e z').1, (e z').2) := by rw [hz1, hz2]
          _ = e z' := rfl
      exact Quotient.sound ⟨⟨e.symm (↑u₁, ↑u₂), e.symm (↑u₁⁻¹, ↑u₂⁻¹), hUmul, hUmul'⟩,
        key v.1.1 w.1.1 h1M' h1N', key v.1.2 w.1.2 h2M' h2N'⟩
    ·
      rintro ⟨x, y⟩
      obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      obtain ⟨b, rfl⟩ := Quotient.exists_rep y
      obtain ⟨xa, ya, hab⟩ := a.2
      obtain ⟨xb, yb, hbb⟩ := b.2

      have hglue : IsUnimodularRow (e.symm (a.1.1, b.1.1)) (e.symm (a.1.2, b.1.2)) := by
        refine ⟨e.symm (xa, xb), e.symm (ya, yb), ?_⟩
        rw [← map_mul, ← map_mul, ← map_add, Prod.mk_mul_mk, Prod.mk_mul_mk, Prod.mk_add_mk,
          hab, hbb]
        exact map_one e.symm
      refine ⟨⟦⟨(e.symm (a.1.1, b.1.1), e.symm (a.1.2, b.1.2)), hglue⟩⟧, ?_⟩
      have e1 : crtFst M N h (e.symm (a.1.1, b.1.1)) = a.1.1 := by
        rw [crtFst_apply, RingEquiv.apply_symm_apply]
      have e2 : crtFst M N h (e.symm (a.1.2, b.1.2)) = a.1.2 := by
        rw [crtFst_apply, RingEquiv.apply_symm_apply]
      have e3 : crtSnd M N h (e.symm (a.1.1, b.1.1)) = b.1.1 := by
        rw [crtSnd_apply, RingEquiv.apply_symm_apply]
      have e4 : crtSnd M N h (e.symm (a.1.2, b.1.2)) = b.1.2 := by
        rw [crtSnd_apply, RingEquiv.apply_symm_apply]
      refine congrArg₂ Prod.mk (Quotient.sound ⟨1, ?_, ?_⟩) (Quotient.sound ⟨1, ?_, ?_⟩)
      · show (1 : ZMod M) * crtFst M N h (e.symm (a.1.1, b.1.1)) = a.1.1
        rw [one_mul, e1]
      · show (1 : ZMod M) * crtFst M N h (e.symm (a.1.2, b.1.2)) = a.1.2
        rw [one_mul, e2]
      · show (1 : ZMod N) * crtSnd M N h (e.symm (a.1.1, b.1.1)) = b.1.1
        rw [one_mul, e3]
      · show (1 : ZMod N) * crtSnd M N h (e.symm (a.1.2, b.1.2)) = b.1.2
        rw [one_mul, e4]
  rw [Nat.card_eq_of_bijective F hbij, Nat.card_prod]

end CRT

end ModularCurve

p2m_open "ModularCurve P2MW.S_ModularCurve_card_projectiveLine_zmod.ModularCurve"

theorem solution (N : ℕ) (hN : N ≠ 0) :
    Nat.card (ProjectiveLine (ZMod N)) = dedekindPsi N := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
      rw [card_projectiveLine_prime_pow p n hp hn.ne', dedekindPsi_prime_pow p n hp hn.ne']
  | zero => exact absurd rfl hN
  | one =>
      rw [dedekindPsi_one]
      have hrep : ∀ q : ProjectiveLine (ZMod 1),
          q = ⟦⟨((1 : ZMod 1), (0 : ZMod 1)), isUnimodularRow_one_left 0⟩⟧ := by
        intro q
        obtain ⟨v, rfl⟩ := Quotient.exists_rep q
        exact Quotient.sound ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => (hrep a).trans (hrep b).symm⟩,
        ⟨⟦⟨((1 : ZMod 1), (0 : ZMod 1)), isUnimodularRow_one_left 0⟩⟧⟩⟩
  | coprime a b ha hb hab iha ihb =>
      have : NeZero a := ⟨by omega⟩
      have : NeZero b := ⟨by omega⟩
      rw [card_projectiveLine_mul a b hab, iha (by omega), ihb (by omega),
        dedekindPsi_mul_of_coprime a b hab]
end P2MW.S_ModularCurve_card_projectiveLine_zmod
end

-- Theorems/Thm_ModularCurve_card_projectiveLine_zmod.lean
section
open ModularCurve
theorem ModularCurve.card_projectiveLine_zmod (N : ℕ) (hN : N ≠ 0) : Nat.card (ProjectiveLine (ZMod N)) = dedekindPsi N := by level50_revert_exact @_root_.P2MW.S_ModularCurve_card_projectiveLine_zmod.solution
end

-- P2M/Sol/S_ModularCurve_Gamma0_index.lean
section
namespace P2MW.S_ModularCurve_Gamma0_index

open ModularCurve Matrix CongruenceSubgroup Finset
open scoped MatrixGroups

open scoped MatrixGroups

section ArithmeticLemmas

private lemma natCast_dvd_int {p : ℕ} {z : ℤ} : (p : ℤ) ∣ z ↔ p ∣ z.natAbs :=
  Int.natCast_dvd

private def primeSel (c d : ℤ) : ℕ :=
  ∏ p ∈ c.natAbs.primeFactors, if p ∣ d.natAbs then 1 else p

private lemma dvd_primeSel {c d : ℤ} {p : ℕ} (hc : c ≠ 0) (hp : p.Prime)
    (hpc : (p : ℤ) ∣ c) (hpd : ¬(p : ℤ) ∣ d) : p ∣ primeSel c d := by
  have hmem : p ∈ c.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, natCast_dvd_int.mp hpc, Int.natAbs_ne_zero.mpr hc⟩
  have h := Finset.dvd_prod_of_mem (fun q : ℕ => if q ∣ d.natAbs then 1 else q) hmem
  simp only [if_neg (fun hcontra => hpd (natCast_dvd_int.mpr hcontra))] at h
  exact h

private lemma not_dvd_primeSel {c d : ℤ} {p : ℕ} (hp : p.Prime) (hpd : (p : ℤ) ∣ d) :
    ¬p ∣ primeSel c d := by
  intro hdvd
  obtain ⟨q, hq, hpq⟩ := (Nat.Prime.prime hp).dvd_finsetProd_iff _ |>.mp hdvd
  by_cases hqd : q ∣ d.natAbs
  · rw [if_pos hqd] at hpq
    exact hp.one_lt.ne' (Nat.dvd_one.mp hpq)
  · rw [if_neg hqd] at hpq
    have hq' : q.Prime := (Nat.mem_primeFactors.mp hq).1
    exact hqd (((Nat.prime_dvd_prime_iff_eq hp hq').mp hpq) ▸ natCast_dvd_int.mp hpd)

private theorem exists_coprime_lift (N : ℕ) [NeZero N] {c₀ d₀ : ℤ}
    (H : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ c₀ → (p : ℤ) ∣ d₀ → ¬(p : ℤ) ∣ (N : ℤ)) :
    ∃ γ δ : ℤ, Int.gcd γ δ = 1 ∧
      (γ : ZMod N) = (c₀ : ZMod N) ∧ (δ : ZMod N) = (d₀ : ZMod N) := by
  set γ : ℤ := if c₀ = 0 then (N : ℤ) else c₀ with hγ_def
  have hγ0 : γ ≠ 0 := by
    rw [hγ_def]; split
    · exact_mod_cast NeZero.ne N
    · assumption
  have hγc : (γ : ZMod N) = (c₀ : ZMod N) := by
    rw [hγ_def]; split
    · next h => simp [h]
    · rfl
  have Hγ : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ γ → (p : ℤ) ∣ d₀ → ¬(p : ℤ) ∣ (N : ℤ) := by
    intro p pp hpγ hpd
    refine H p pp ?_ hpd
    rw [hγ_def] at hpγ
    by_cases h : c₀ = 0
    · simp [h]
    · rwa [if_neg h] at hpγ
  refine ⟨γ, d₀ + (primeSel γ d₀ : ℤ) * (N : ℤ), ?_, hγc, ?_⟩
  · by_contra hne
    obtain ⟨p, pp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have h1 : (p : ℤ) ∣ γ :=
      natCast_dvd_int.mpr (hpdvd.trans (Nat.gcd_dvd_left _ _))
    have h2 : (p : ℤ) ∣ d₀ + (primeSel γ d₀ : ℤ) * (N : ℤ) :=
      natCast_dvd_int.mpr (hpdvd.trans (Nat.gcd_dvd_right _ _))
    by_cases hpd : (p : ℤ) ∣ d₀
    · have h3 : (p : ℤ) ∣ (primeSel γ d₀ : ℤ) * (N : ℤ) := by
        have := h2.sub hpd; rwa [add_sub_cancel_left] at this
      have h3' : p ∣ primeSel γ d₀ * N := by
        have : (p : ℤ) ∣ ((primeSel γ d₀ * N : ℕ) : ℤ) := by push_cast; exact h3
        exact_mod_cast this
      rcases (pp.prime.dvd_mul.mp h3') with h4 | h4
      · exact not_dvd_primeSel pp hpd h4
      · exact Hγ p pp h1 hpd (by exact_mod_cast h4)
    · have h3 : (p : ℤ) ∣ (primeSel γ d₀ : ℤ) :=
        natCast_dvd_int.mpr (dvd_primeSel hγ0 pp h1 hpd)
      refine hpd ?_
      have := h2.sub (h3.mul_right (N : ℤ)); rwa [add_sub_cancel_right] at this
  · push_cast; simp

private theorem exists_sl2_int_lift {N : ℕ} [NeZero N] {a b c d : ZMod N}
    (h : a * d - b * c = 1) :
    ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧
      (α : ZMod N) = a ∧ (β : ZMod N) = b ∧ (γ : ZMod N) = c ∧ (δ : ZMod N) = d := by
  set a₀ : ℤ := ZMod.cast a with ha₀
  set b₀ : ℤ := ZMod.cast b with hb₀
  set c₀ : ℤ := ZMod.cast c with hc₀
  set d₀ : ℤ := ZMod.cast d with hd₀
  have hcasta : ((a₀ : ℤ) : ZMod N) = a := ZMod.intCast_zmod_cast a
  have hcastb : ((b₀ : ℤ) : ZMod N) = b := ZMod.intCast_zmod_cast b
  have hcastc : ((c₀ : ℤ) : ZMod N) = c := ZMod.intCast_zmod_cast c
  have hcastd : ((d₀ : ℤ) : ZMod N) = d := ZMod.intCast_zmod_cast d
  have hdvd : (N : ℤ) ∣ a₀ * d₀ - b₀ * c₀ - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hcasta, hcastb, hcastc, hcastd]
    rw [sub_eq_zero]; exact h
  have H : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ c₀ → (p : ℤ) ∣ d₀ → ¬(p : ℤ) ∣ (N : ℤ) := by
    intro p pp hpc hpd hpN
    have hone : (p : ℤ) ∣ 1 := by
      have h1 : (p : ℤ) ∣ a₀ * d₀ - b₀ * c₀ - 1 := hpN.trans hdvd
      have h2 : (p : ℤ) ∣ a₀ * d₀ := hpd.mul_left a₀
      have h3 : (p : ℤ) ∣ b₀ * c₀ := hpc.mul_left b₀
      have key : (1 : ℤ) = a₀ * d₀ - b₀ * c₀ - (a₀ * d₀ - b₀ * c₀ - 1) := by ring
      rw [key]; exact (h2.sub h3).sub h1
    exact pp.one_lt.ne' (Nat.dvd_one.mp (by exact_mod_cast hone))
  obtain ⟨γ, δ, hγδ, hγ, hδ⟩ := exists_coprime_lift N H
  rw [hcastc] at hγ; rw [hcastd] at hδ
  set α₀ : ℤ := Int.gcdB γ δ with hα₀
  set β₀ : ℤ := -Int.gcdA γ δ with hβ₀
  have hdet₀ : α₀ * δ - β₀ * γ = 1 := by
    have hbez := Int.gcd_eq_gcd_ab γ δ
    rw [hγδ] at hbez; push_cast at hbez
    rw [hα₀, hβ₀]; linear_combination -hbez
  have hdet₀' : (α₀ : ZMod N) * d - (β₀ : ZMod N) * c = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod N)) hdet₀
    push_cast at this; rwa [hγ, hδ] at this
  set lam : ZMod N := b * (α₀ : ZMod N) - a * (β₀ : ZMod N) with hlam
  set l : ℤ := ZMod.cast lam with hl
  have hcastl : ((l : ℤ) : ZMod N) = lam := ZMod.intCast_zmod_cast lam
  refine ⟨α₀ + l * γ, β₀ + l * δ, γ, δ, ?_, ?_, ?_, hγ, hδ⟩
  · linear_combination hdet₀
  · push_cast; rw [hcastl, hγ, hlam]
    linear_combination (-(α₀ : ZMod N)) * h + a * hdet₀'
  · push_cast; rw [hcastl, hδ, hlam]
    linear_combination (-(β₀ : ZMod N)) * h + b * hdet₀'

end ArithmeticLemmas

private theorem sl2_surj (N : ℕ) [NeZero N] :
    Function.Surjective
      (Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod N))) := by
  intro M
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have hM := M.prop; rwa [Matrix.det_fin_two] at hM
  obtain ⟨α, β, γ, δ, h1, ha, hb, hc, hd⟩ := exists_sl2_int_lift hdet
  refine ⟨⟨!![α, β; γ, δ], by rw [Matrix.det_fin_two_of]; exact h1⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simpa [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply]
      using ‹_›

section QuotientBorel
variable {R : Type*} [CommRing R]

private theorem isUnimodularRow_firstCol (A : SpecialLinearGroup (Fin 2) R) :
    IsUnimodularRow (A.1 0 0) (A.1 1 0) := by
  refine ⟨A.1 1 1, -A.1 0 1, ?_⟩
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    have h := A.2; rwa [Matrix.det_fin_two] at h
  linear_combination hdet

private def firstColumnClass (A : SpecialLinearGroup (Fin 2) R) : ProjectiveLine R :=
  ⟦⟨(A.1 0 0, A.1 1 0), isUnimodularRow_firstCol A⟩⟧

private theorem firstColumnClass_eq_iff (A B : SpecialLinearGroup (Fin 2) R) :
    firstColumnClass A = firstColumnClass B ↔ A⁻¹ * B ∈ borel R := by
  constructor
  · intro hAB
    obtain ⟨u, h1, h2⟩ := Quotient.exact hAB
    have h1' : (u : R) * A.1 0 0 = B.1 0 0 := h1
    have h2' : (u : R) * A.1 1 0 = B.1 1 0 := h2
    show (A⁻¹ * B).1 1 0 = 0
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.SL2_inv_expl A,
      (Matrix.two_mul_expl _ B.1).2.2.1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← h1', ← h2']; ring
  · intro hAB
    have hB : B = A * (A⁻¹ * B) := (mul_inv_cancel_left A B).symm
    have hC10 : (A⁻¹ * B).1 1 0 = 0 := hAB
    have hCdet : (A⁻¹ * B).1 0 0 * (A⁻¹ * B).1 1 1 = 1 := by
      have h := (A⁻¹ * B).2; rw [Matrix.det_fin_two, hC10] at h; linear_combination h
    have hB00 : B.1 0 0 = A.1 0 0 * (A⁻¹ * B).1 0 0 + A.1 0 1 * (A⁻¹ * B).1 1 0 := by
      conv_lhs => rw [hB, SpecialLinearGroup.coe_mul]
      exact (Matrix.two_mul_expl A.1 (A⁻¹ * B).1).1
    have hB10 : B.1 1 0 = A.1 1 0 * (A⁻¹ * B).1 0 0 + A.1 1 1 * (A⁻¹ * B).1 1 0 := by
      conv_lhs => rw [hB, SpecialLinearGroup.coe_mul]
      exact (Matrix.two_mul_expl A.1 (A⁻¹ * B).1).2.2.1
    refine Quotient.sound ⟨⟨(A⁻¹ * B).1 0 0, (A⁻¹ * B).1 1 1, hCdet,
      (mul_comm _ _).trans hCdet⟩, ?_, ?_⟩
    · show (A⁻¹ * B).1 0 0 * A.1 0 0 = B.1 0 0; rw [hB00, hC10]; ring
    · show (A⁻¹ * B).1 0 0 * A.1 1 0 = B.1 1 0; rw [hB10, hC10]; ring

private theorem card_quotient_borel (R : Type*) [CommRing R] :
    Nat.card (SpecialLinearGroup (Fin 2) R ⧸ borel R) = Nat.card (ProjectiveLine R) := by
  have hwd : ∀ A B : SpecialLinearGroup (Fin 2) R, QuotientGroup.leftRel (borel R) A B →
      firstColumnClass A = firstColumnClass B := by
    intro A B hAB
    rw [QuotientGroup.leftRel_apply] at hAB
    exact (firstColumnClass_eq_iff A B).mpr hAB
  refine Nat.card_eq_of_bijective (fun q => Quotient.liftOn' q firstColumnClass hwd) ⟨?_, ?_⟩
  · intro q q'
    refine Quotient.inductionOn₂' q q' ?_
    intro A B hAB
    have hAB' : firstColumnClass A = firstColumnClass B := hAB
    exact (QuotientGroup.eq).mpr ((firstColumnClass_eq_iff A B).mp hAB')
  · intro q
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    obtain ⟨x, y, hxy⟩ := v.2
    refine ⟨QuotientGroup.mk ⟨!![v.1.1, -y; v.1.2, x], by
      rw [Matrix.det_fin_two_of]; linear_combination hxy⟩, ?_⟩
    show firstColumnClass _ = ⟦v⟧
    refine Quotient.sound ⟨1, ?_, ?_⟩
    · show (1 : R) * !![v.1.1, -y; v.1.2, x] 0 0 = v.1.1; simp
    · show (1 : R) * !![v.1.1, -y; v.1.2, x] 1 0 = v.1.2; simp

end QuotientBorel

private theorem Gamma0_eq_comap_borel (N : ℕ) :
    Gamma0 N = (borel (ZMod N)).comap
      (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod N))) := by
  ext A
  rw [Gamma0_mem, Subgroup.mem_comap, mem_borel_iff]
  constructor
  · intro hA
    show (Int.castRingHom (ZMod N)).mapMatrix A.1 1 0 = 0; simpa using hA
  · intro hA
    have hA' : (Int.castRingHom (ZMod N)).mapMatrix A.1 1 0 = 0 := hA; simpa using hA'

theorem solution (N : ℕ) [NeZero N] : (CongruenceSubgroup.Gamma0 N).index = dedekindPsi N := by
  have h1 : (Gamma0 N).index = (borel (ZMod N)).index := by
    rw [Gamma0_eq_comap_borel]
    exact Subgroup.index_comap_of_surjective _ (sl2_surj N)
  rw [h1, Subgroup.index_eq_card, card_quotient_borel,
    ModularCurve.card_projectiveLine_zmod N (NeZero.ne N)]
end P2MW.S_ModularCurve_Gamma0_index
end

-- Theorems/Thm_ModularCurve_Gamma0_index.lean
section
open ModularCurve
theorem ModularCurve.Gamma0_index (N : ℕ) [NeZero N] : (CongruenceSubgroup.Gamma0 N).index = dedekindPsi N := by level50_revert_exact @_root_.P2MW.S_ModularCurve_Gamma0_index.solution
end

#print axioms ModularCurve.Gamma0_index
