/- Adapted from Anthropic FLT (6e837e75355538c7f80bab5b956861e86c4eacc2).
   Apache-2.0. See Definitions/LICENSE, Definitions/NOTICE and Definitions/ATTRIBUTION.md.
   Operator identities are proved using the local coefficient formulas. -/
import Definitions.Def_CuspForm_HeckeAlgebra
import BCDTHeckeFinite
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.QuasiFinite.Basic

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open scoped MatrixGroups in
theorem CongruenceSubgroup.one_mem_strictPeriods_Gamma0 (N : ℕ) :
    (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma0]
  exact AddSubgroup.mem_zmultiples 1

theorem CuspForm.qCoeff_zero {N : ℕ} {k : ℤ} (f : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    ModularFormClass.qCoeff f 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero f one_pos (CongruenceSubgroup.one_mem_strictPeriods_Gamma0 N)

namespace CuspForm
open CongruenceSubgroup ModularFormClass

private theorem lin_eigen_iff {N : ℕ} (k : ℤ) (g f : CuspForm (Gamma0 N) k) (c : ℂ) :
    g = c • f ↔ ∀ n : ℕ, qCoeff g n = c * qCoeff f n := by
  have hm : ∀ n : ℕ, qCoeff (c • f) n = c * qCoeff f n := by
    intro n
    simp only [qCoeff]
    rw [ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma0 N) c f]
    simp
  constructor
  · rintro rfl
    exact hm
  · intro h
    apply M4cP1W2.eq_of_forall_qCoeff_eq (one_mem_strictPeriods_Gamma0 N)
    exact fun n => (h n).trans (hm n).symm

theorem heckeTLin_apply_eq_smul_iff {N : ℕ} (k : ℤ) {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N)
    (f : CuspForm (Gamma0 N) k) (c : ℂ) :
    heckeTLin k hp hpN f = c • f ↔
      ∀ n : ℕ, ModularForm.coeffHeckeT k p (qCoeff f) n = c * qCoeff f n := by
  rw [lin_eigen_iff, qCoeff_heckeTLin]

theorem heckeULin_apply_eq_smul_iff {N : ℕ} [NeZero N] (k : ℤ) {p : ℕ} (hpN : p ∣ N)
    (f : CuspForm (Gamma0 N) k) (c : ℂ) :
    heckeULin k hpN f = c • f ↔
      ∀ n : ℕ, ModularForm.coeffHeckeU p (qCoeff f) n = c * qCoeff f n := by
  rw [lin_eigen_iff, qCoeff_heckeULin]

end CuspForm

-- P2M/Sol/S_CuspForm_isNormalizedEigenform_iff_coeffHecke.lean
section
namespace P2MW.S_CuspForm_isNormalizedEigenform_iff_coeffHecke

set_option autoImplicit false

namespace M4cP2
namespace W25c

open ModularForm

section Arithmetic

variable (a : ℕ → ℂ)

theorem zpow_two_sub_one (p : ℕ) : (p : ℂ) ^ ((2 : ℤ) - 1) = p := by norm_num

theorem coeffHeckeT_two (p n : ℕ) :
    coeffHeckeT 2 p a n = a (n * p) + if p ∣ n then (p : ℂ) * a (n / p) else 0 := by
  rw [coeffHeckeT_apply, zpow_two_sub_one]

theorem coprime_pow_of_not_dvd {p m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (k : ℕ) :
    (p ^ k).Coprime m :=
  Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)

theorem heckeT_eigen_of_rec {p : ℕ} (hp : p.Prime) (h0 : a 0 = 0)
    (hmul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hrec : ∀ r : ℕ, a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) (n : ℕ) :
    coeffHeckeT 2 p a n = a p * a n := by
  rw [coeffHeckeT_two]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [h0]
  obtain ⟨r, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  cases r with
  | zero =>
    have hpm : ¬ p ∣ p ^ 0 * m := by simpa using hm
    rw [if_neg hpm, add_zero, pow_zero, one_mul, hmul m p
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)), mul_comm]
  | succ s =>
    have hpn : p ∣ p ^ (s + 1) * m := dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero s)) m
    have hdiv : p ^ (s + 1) * m / p = p ^ s * m := by
      rw [show p ^ (s + 1) * m = p * (p ^ s * m) by ring, Nat.mul_div_cancel_left _ hp.pos]
    rw [if_pos hpn, hdiv, show p ^ (s + 1) * m * p = p ^ (s + 2) * m by ring,
      hmul _ _ (coprime_pow_of_not_dvd hp hm (s + 2)), hmul _ _ (coprime_pow_of_not_dvd hp hm s),
      hmul _ _ (coprime_pow_of_not_dvd hp hm (s + 1)), hrec s]
    ring

theorem heckeU_eigen_of_rec {p : ℕ} (hp : p.Prime) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (hmul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hrec : ∀ r : ℕ, a (p ^ (r + 2)) = a p * a (p ^ (r + 1))) (n : ℕ) :
    coeffHeckeU p a n = a p * a n := by
  rw [coeffHeckeU_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [h0]
  obtain ⟨r, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hstep : a (p ^ (r + 1)) = a p * a (p ^ r) := by
    cases r with
    | zero => rw [zero_add, pow_one, pow_zero, h1, mul_one]
    | succ s => exact hrec s
  rw [show p ^ r * m * p = p ^ (r + 1) * m by ring, hmul _ _ (coprime_pow_of_not_dvd hp hm (r + 1)),
    hmul _ _ (coprime_pow_of_not_dvd hp hm r), hstep]
  ring

theorem rec_of_heckeT_eigen {p : ℕ} (hp : p.Prime)
    (hT : ∀ n : ℕ, coeffHeckeT 2 p a n = a p * a n) (r : ℕ) :
    a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r) := by
  have h := hT (p ^ (r + 1))
  have hpn : p ∣ p ^ (r + 1) := dvd_pow_self p (Nat.succ_ne_zero r)
  have hdiv : p ^ (r + 1) / p = p ^ r := by
    rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
  rw [coeffHeckeT_two, if_pos hpn, hdiv, ← pow_succ] at h
  linear_combination h

theorem rec_of_heckeU_eigen {p : ℕ} (hU : ∀ n : ℕ, coeffHeckeU p a n = a p * a n) (r : ℕ) :
    a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) := by
  have h := hU (p ^ (r + 1))
  rwa [coeffHeckeU_apply, ← pow_succ] at h

theorem pow_mul_of_heckeT_eigen {p : ℕ} (hp : p.Prime) (h1 : a 1 = 1)
    (hT : ∀ n : ℕ, coeffHeckeT 2 p a n = a p * a n) :
    ∀ r m : ℕ, ¬ p ∣ m → a (p ^ r * m) = a (p ^ r) * a m := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro m hm
    match r, ih with
    | 0, _ => rw [pow_zero, one_mul, h1, one_mul]
    | 1, _ =>
      have h := hT m
      rw [coeffHeckeT_two, if_neg hm, add_zero] at h
      rw [pow_one, mul_comm p m, h]
    | s + 2, ih =>
      have h := hT (p ^ (s + 1) * m)
      have hpn : p ∣ p ^ (s + 1) * m := dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero s)) m
      have hdiv : p ^ (s + 1) * m / p = p ^ s * m := by
        rw [show p ^ (s + 1) * m = p * (p ^ s * m) by ring, Nat.mul_div_cancel_left _ hp.pos]
      rw [coeffHeckeT_two, if_pos hpn, hdiv, show p ^ (s + 1) * m * p = p ^ (s + 2) * m by ring,
        ih (s + 1) (by omega) m hm, ih s (by omega) m hm] at h
      rw [rec_of_heckeT_eigen a hp hT s]
      linear_combination h

theorem pow_mul_of_heckeU_eigen {p : ℕ} (h1 : a 1 = 1)
    (hU : ∀ n : ℕ, coeffHeckeU p a n = a p * a n) :
    ∀ r m : ℕ, ¬ p ∣ m → a (p ^ r * m) = a (p ^ r) * a m := by
  intro r
  induction r with
  | zero => intro m _; rw [pow_zero, one_mul, h1, one_mul]
  | succ s ih =>
    intro m hm
    have h := hU (p ^ s * m)
    rw [coeffHeckeU_apply, show p ^ s * m * p = p ^ (s + 1) * m by ring, ih m hm] at h
    have hstep : a (p ^ (s + 1)) = a p * a (p ^ s) := by
      cases s with
      | zero => rw [zero_add, pow_one, pow_zero, h1, mul_one]
      | succ t => exact rec_of_heckeU_eigen a hU t
    rw [h, hstep]
    ring

theorem mul_of_coprime_of_pow_mul (h1 : a 1 = 1)
    (hpow : ∀ p : ℕ, p.Prime → ∀ r m : ℕ, ¬ p ∣ m → a (p ^ r * m) = a (p ^ r) * a m) :
    ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n hmn
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · interval_cases m
      · rw [Nat.coprime_zero_left] at hmn
        subst hmn
        rw [mul_one, h1, mul_one]
      · rw [one_mul, h1, one_mul]
    · have hm0 : m ≠ 0 := by omega
      have hm1 : m ≠ 1 := by omega
      set p := m.minFac with hp_def
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      obtain ⟨r, m', hm', hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
      have hr : r ≠ 0 := by
        rintro rfl
        rw [pow_zero, one_mul] at hmeq
        exact hm' (hmeq ▸ hpm)
      have hm'pos : 0 < m' := Nat.pos_of_ne_zero (fun h0 => hm0 (by rw [hmeq, h0, mul_zero]))
      have hm'lt : m' < m := by
        have hpr : 2 ≤ p ^ r := by
          calc 2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos (Nat.pos_of_ne_zero hr)
        calc m' = 1 * m' := (one_mul _).symm
          _ < p ^ r * m' := Nat.mul_lt_mul_of_pos_right (by omega) hm'pos
          _ = m := hmeq.symm
      have hpn : ¬ p ∣ n := fun hdvd =>
        hp.ne_one (Nat.eq_one_of_dvd_coprimes hmn hpm hdvd)
      have hm'n : m'.Coprime n :=
        Nat.Coprime.coprime_dvd_left (⟨p ^ r, by rw [hmeq]; ring⟩ : m' ∣ m) hmn
      have hpm'n : ¬ p ∣ m' * n := fun hdvd =>
        (hp.dvd_mul.mp hdvd).elim hm' hpn
      rw [hmeq, show p ^ r * m' * n = p ^ r * (m' * n) by ring, hpow p hp r (m' * n) hpm'n,
        ih m' hm'lt n hm'n, hpow p hp r m' hm']
      ring

end Arithmetic

open ModularFormClass

theorem isNormalizedEigenform_iff_coeffHecke {N : ℕ} (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) :
    f.IsNormalizedEigenform ↔
      (qCoeff f 1 = 1 ∧ ∀ p : ℕ, p.Prime →
        ((¬ p ∣ N → ∀ n : ℕ, coeffHeckeT 2 p (qCoeff f) n = qCoeff f p * qCoeff f n) ∧
          (p ∣ N → ∀ n : ℕ, coeffHeckeU p (qCoeff f) n = qCoeff f p * qCoeff f n))) := by
  have h0 : qCoeff f 0 = 0 := CuspForm.qCoeff_zero f
  constructor
  · intro hf
    refine ⟨hf.qCoeff_one, fun p hp => ⟨fun hpN n => ?_, fun hpN n => ?_⟩⟩
    · exact heckeT_eigen_of_rec (qCoeff f) hp h0 hf.qCoeff_mul_of_coprime
        (fun r => hf.qCoeff_prime_pow_of_not_dvd p r hp hpN) n
    · exact heckeU_eigen_of_rec (qCoeff f) hp h0 hf.qCoeff_one hf.qCoeff_mul_of_coprime
        (fun r => hf.qCoeff_prime_pow_of_dvd p r hp hpN) n
  · rintro ⟨h1, hE⟩
    have hpow : ∀ p : ℕ, p.Prime → ∀ r m : ℕ, ¬ p ∣ m →
        qCoeff f (p ^ r * m) = qCoeff f (p ^ r) * qCoeff f m := by
      intro p hp
      by_cases hpN : p ∣ N
      · exact pow_mul_of_heckeU_eigen (qCoeff f) h1 ((hE p hp).2 hpN)
      · exact pow_mul_of_heckeT_eigen (qCoeff f) hp h1 ((hE p hp).1 hpN)
    exact
      { qCoeff_one := h1
        qCoeff_mul_of_coprime := mul_of_coprime_of_pow_mul (qCoeff f) h1 hpow
        qCoeff_prime_pow_of_not_dvd := fun p r hp hpN =>
          rec_of_heckeT_eigen (qCoeff f) hp ((hE p hp).1 hpN) r
        qCoeff_prime_pow_of_dvd := fun p r hp hpN =>
          rec_of_heckeU_eigen (qCoeff f) ((hE p hp).2 hpN) r }

end M4cP2.W25c

theorem solution {N : ℕ} (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) : f.IsNormalizedEigenform ↔ (ModularFormClass.qCoeff f 1 = 1 ∧ ∀ p : ℕ, p.Prime → ((¬ p ∣ N → ∀ n : ℕ, ModularForm.coeffHeckeT 2 p (ModularFormClass.qCoeff f) n = ModularFormClass.qCoeff f p * ModularFormClass.qCoeff f n) ∧ (p ∣ N → ∀ n : ℕ, ModularForm.coeffHeckeU p (ModularFormClass.qCoeff f) n = ModularFormClass.qCoeff f p * ModularFormClass.qCoeff f n))) :=
  M4cP2.W25c.isNormalizedEigenform_iff_coeffHecke f
end P2MW.S_CuspForm_isNormalizedEigenform_iff_coeffHecke
end

-- Theorems/Thm_CuspForm_isNormalizedEigenform_iff_coeffHecke.lean
section
theorem CuspForm.isNormalizedEigenform_iff_coeffHecke {N : ℕ} (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) : f.IsNormalizedEigenform ↔ (ModularFormClass.qCoeff f 1 = 1 ∧ ∀ p : ℕ, p.Prime → ((¬ p ∣ N → ∀ n : ℕ, ModularForm.coeffHeckeT 2 p (ModularFormClass.qCoeff f) n = ModularFormClass.qCoeff f p * ModularFormClass.qCoeff f n) ∧ (p ∣ N → ∀ n : ℕ, ModularForm.coeffHeckeU p (ModularFormClass.qCoeff f) n = ModularFormClass.qCoeff f p * ModularFormClass.qCoeff f n))) := by level50_revert_exact @_root_.P2MW.S_CuspForm_isNormalizedEigenform_iff_coeffHecke.solution
end

open CongruenceSubgroup ModularFormClass in
theorem CuspForm.isNormalizedEigenform_iff_heckeTLin {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2) :
    f.IsNormalizedEigenform ↔ (qCoeff f 1 = 1 ∧ ∀ (p : ℕ) (hp : p.Prime),
      ((hpN : ¬ p ∣ N) → CuspForm.heckeTLin 2 hp hpN f = qCoeff f p • f) ∧
      ((hpN : p ∣ N) → CuspForm.heckeULin 2 hpN f = qCoeff f p • f)) := by
  simp only [CuspForm.isNormalizedEigenform_iff_coeffHecke, CuspForm.heckeTLin_apply_eq_smul_iff,
    CuspForm.heckeULin_apply_eq_smul_iff]

-- P2M/Sol/S_CuspForm_exists_isNormalizedEigenform_annihilator_le_of_isPrime.lean
section
namespace P2MW.S_CuspForm_exists_isNormalizedEigenform_annihilator_le_of_isPrime

set_option autoImplicit false
set_option maxHeartbeats 6400000

open Function

noncomputable section

namespace P2mWs11ER

section Socle

variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A] [Module.Finite K A]
variable {V : Type*} [AddCommGroup V] [Module K V]

include K in
theorem exists_pow_succ_eq (𝔪 : Ideal A) : ∃ n : ℕ, 0 < n ∧ 𝔪 ^ (n + 1) = 𝔪 ^ n := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := A) (M := A)
    ⟨fun k => OrderDual.toDual (𝔪 ^ k), fun i j hij =>
      OrderDual.toDual_le_toDual.mpr (Ideal.pow_le_pow_right hij)⟩
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  have h1 : 𝔪 ^ (n + 1) = 𝔪 ^ n := (OrderDual.toDual_inj.mp (hn (n + 1) (Nat.le_succ n))).symm
  have h2 : 𝔪 ^ (n + 2) = 𝔪 ^ n := (OrderDual.toDual_inj.mp (hn (n + 2) (by omega))).symm
  rw [h1, h2]

include K in
theorem exists_notMem_mul_eq_zero (𝔪 : Ideal A) (h𝔪 : 𝔪.IsMaximal) :
    ∃ (ε : A) (n : ℕ), 0 < n ∧ ε ∉ 𝔪 ∧ ∀ x ∈ 𝔪 ^ n, ε * x = 0 := by
  obtain ⟨n, hn0, hn⟩ := exists_pow_succ_eq (K := K) 𝔪
  have : IsNoetherian K A := IsNoetherian.iff_fg.mpr inferInstance
  have : IsNoetherianRing A := isNoetherian_of_tower K inferInstance
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    𝔪 (𝔪 ^ n) (IsNoetherian.noetherian _)
    (le_of_eq (by rw [Ideal.smul_eq_mul, ← pow_succ', hn]))
  refine ⟨r, n, hn0, fun hr𝔪 => h𝔪.ne_top ?_, fun x hx => by simpa using hr x hx⟩
  exact (Ideal.eq_top_iff_one 𝔪).mpr (by simpa using 𝔪.sub_mem hr𝔪 hr1)

variable (ρ : A →ₐ[K] Module.End K V)

omit [Module.Finite K A] in
theorem exists_forall_mem_apply_eq_zero_of_pow (𝔪 : Ideal A) :
    ∀ (j : ℕ) (w : V), w ≠ 0 → (∀ T ∈ 𝔪 ^ j, ρ T w = 0) →
      ∃ u : V, u ≠ 0 ∧ ∀ S ∈ 𝔪, ρ S u = 0 := by
  intro j
  induction j with
  | zero =>
    intro w hw hjw
    refine absurd ?_ hw
    simpa using hjw 1 (by simp)
  | succ j ih =>
    intro w hw hjw
    by_cases hsoc : ∀ S ∈ 𝔪, ρ S w = 0
    · exact ⟨w, hw, hsoc⟩
    · obtain ⟨S, hS⟩ := not_forall.mp hsoc
      obtain ⟨hS𝔪, hSw⟩ := Classical.not_imp.mp hS
      refine ih (ρ S w) hSw fun T hT => ?_
      have hTS : T * S ∈ 𝔪 ^ (j + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul hT hS𝔪
      have hcomp : ρ T (ρ S w) = ρ (T * S) w := by rw [map_mul]; rfl
      rw [hcomp]
      exact hjw _ hTS

theorem exists_forall_mem_apply_eq_zero (hρ : Function.Injective ρ)
    (𝔪 : Ideal A) (h𝔪 : 𝔪.IsMaximal) :
    ∃ v : V, v ≠ 0 ∧ ∀ T ∈ 𝔪, ρ T v = 0 := by
  obtain ⟨ε, n, _, hε𝔪, hε⟩ := exists_notMem_mul_eq_zero (K := K) 𝔪 h𝔪
  have hε0 : ε ≠ 0 := fun h => hε𝔪 (h ▸ 𝔪.zero_mem)
  have hρε : ρ ε ≠ 0 := fun h => hε0 (hρ (by rw [h, map_zero]))
  obtain ⟨v, hv⟩ : ∃ v : V, ρ ε v ≠ 0 := by
    by_contra h
    exact hρε (LinearMap.ext fun v => not_not.mp fun hv => h ⟨v, hv⟩)
  refine exists_forall_mem_apply_eq_zero_of_pow ρ 𝔪 n (ρ ε v) hv fun T hT => ?_
  have hcomp : ρ T (ρ ε v) = ρ (T * ε) v := by rw [map_mul]; rfl
  rw [hcomp, mul_comm, hε T hT, map_zero]
  rfl

end Socle

open CuspForm ModularForm ModularFormClass

section Hecke

variable (N : ℕ) [NeZero N]

abbrev S2 : Type := CuspForm (CongruenceSubgroup.Gamma0 N) 2

def fullC : Subalgebra ℂ (Module.End ℂ (S2 N)) :=
  Algebra.adjoin ℂ (CuspForm.heckeGenerators N 2 (∅ : Set ℕ))

scoped instance fullC.instIsMulCommutative : IsMulCommutative (fullC N) :=
  Algebra.isMulCommutative_adjoin ℂ fun _ hT _ hT' => CuspForm.commute_of_mem_heckeGenerators hT hT'

p2m_reactivate "P2MW.S_CuspForm_exists_isNormalizedEigenform_annihilator_le_of_isPrime.P2mWs11ER.fullC"
open scoped IsMulCommutative in
scoped instance fullC.instCommRing : CommRing (fullC N) := inferInstance

p2m_reactivate "P2MW.S_CuspForm_exists_isNormalizedEigenform_annihilator_le_of_isPrime.P2mWs11ER.fullC"
scoped instance fullC.instModuleFinite : Module.Finite ℂ (fullC N) := by
  have : FiniteDimensional ℂ (S2 N) := CuspForm.finiteDimensional_Gamma0 N 2
  exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (Subalgebra.toSubmodule (fullC N)))

p2m_reactivate "P2MW.S_CuspForm_exists_isNormalizedEigenform_annihilator_le_of_isPrime.P2mWs11ER.fullC"
variable {N}

set_option synthInstance.maxHeartbeats 1600000 in

theorem exists_sub_algebraMap_mem (𝔪 : Ideal (fullC N)) (h𝔪 : 𝔪.IsMaximal) (T : fullC N) :
    ∃ c : ℂ, T - algebraMap ℂ (fullC N) c ∈ 𝔪 := by
  have := h𝔪
  let : Field (fullC N ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have : Module.Finite ℂ (fullC N ⧸ 𝔪) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℂ 𝔪).toLinearMap Ideal.Quotient.mk_surjective
  have : Algebra.IsIntegral ℂ (fullC N ⧸ 𝔪) := Algebra.IsIntegral.of_finite ℂ _
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := ℂ) (K := fullC N ⧸ 𝔪)).2 (Ideal.Quotient.mk 𝔪 T)
  refine ⟨c, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, ← hc, ← Ideal.Quotient.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply ℂ (fullC N) (fullC N ⧸ 𝔪)]

variable {g : S2 N}

theorem qCoeff_eq_zero_of_qCoeff_one_eq_zero
    (hT : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N), ∃ c : ℂ, CuspForm.heckeTLin 2 hℓ hℓN g = c • g)
    (hU : ∀ (ℓ : ℕ) (_hℓ : ℓ.Prime) (hℓN : ℓ ∣ N), ∃ c : ℂ, CuspForm.heckeULin 2 hℓN g = c • g)
    (h1 : qCoeff g 1 = 0) : ∀ n : ℕ, qCoeff g n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => exact CuspForm.qCoeff_zero g
    | 1, _ => exact h1
    | (m + 2), ih =>
      obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd (n := m + 2) (by omega)
      obtain ⟨d, hd⟩ := hℓdvd
      have hℓ2 : 2 ≤ ℓ := hℓ.two_le
      have hd0 : d ≠ 0 := by rintro rfl; omega
      have hdlt : d < m + 2 := by
        rcases Nat.lt_or_ge d (m + 2) with h | h
        · exact h
        · exfalso; nlinarith
      by_cases hℓN : ℓ ∣ N
      · obtain ⟨c, hc⟩ := hU ℓ hℓ hℓN
        have key := (CuspForm.heckeULin_apply_eq_smul_iff 2 hℓN g c).mp hc d
        rw [ModularForm.coeffHeckeU_apply, ih d hdlt, mul_zero] at key
        rw [hd, mul_comm, key]
      · obtain ⟨c, hc⟩ := hT ℓ hℓ hℓN
        have key := (CuspForm.heckeTLin_apply_eq_smul_iff 2 hℓ hℓN g c).mp hc d
        rw [ModularForm.coeffHeckeT_apply, ih d hdlt, mul_zero] at key
        have htail : (if ℓ ∣ d then (ℓ : ℂ) ^ ((2 : ℤ) - 1) * qCoeff g (d / ℓ) else 0) = 0 := by
          split_ifs with hdvd
          · rw [ih (d / ℓ) (lt_of_le_of_lt (Nat.div_le_self d ℓ) hdlt), mul_zero]
          · rfl
        rw [htail, add_zero] at key
        rw [hd, mul_comm, key]

theorem qCoeff_one_ne_zero_of_ne_zero
    (hT : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N), ∃ c : ℂ, CuspForm.heckeTLin 2 hℓ hℓN g = c • g)
    (hU : ∀ (ℓ : ℕ) (_hℓ : ℓ.Prime) (hℓN : ℓ ∣ N), ∃ c : ℂ, CuspForm.heckeULin 2 hℓN g = c • g)
    (hg : g ≠ 0) : qCoeff g 1 ≠ 0 := by
  intro h1
  refine hg (M4cP1W2.eq_of_forall_qCoeff_eq
    (CongruenceSubgroup.one_mem_strictPeriods_Gamma0 N) fun n => ?_)
  rw [qCoeff_eq_zero_of_qCoeff_one_eq_zero hT hU h1 n]
  show (0 : ℂ) = qCoeff (⇑(0 : S2 N)) n
  rw [FunLike.coe_zero]
  simp [ModularFormClass.qCoeff, UpperHalfPlane.qExpansion_zero]

omit [NeZero N] in
theorem smul_eigen_T {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) {c : ℂ} (a : ℂ)
    (h : CuspForm.heckeTLin 2 hℓ hℓN g = c • g) :
    CuspForm.heckeTLin 2 hℓ hℓN (a • g) = c • (a • g) := by
  rw [map_smul, h, smul_comm]

theorem smul_eigen_U {ℓ : ℕ} (hℓN : ℓ ∣ N) {c : ℂ} (a : ℂ)
    (h : CuspForm.heckeULin 2 hℓN g = c • g) :
    CuspForm.heckeULin 2 hℓN (a • g) = c • (a • g) := by
  rw [map_smul, h, smul_comm]

theorem exists_isNormalizedEigenform_smul_eq
    (hT : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N), ∃ c : ℂ, CuspForm.heckeTLin 2 hℓ hℓN g = c • g)
    (hU : ∀ (ℓ : ℕ) (_hℓ : ℓ.Prime) (hℓN : ℓ ∣ N), ∃ c : ℂ, CuspForm.heckeULin 2 hℓN g = c • g)
    (hg : g ≠ 0) :
    ∃ f : S2 N, f.IsNormalizedEigenform ∧ ∃ a : ℂ, a ≠ 0 ∧ f = a • g := by
  have ha := qCoeff_one_ne_zero_of_ne_zero hT hU hg
  set a : ℂ := (qCoeff g 1)⁻¹ with ha_def
  have ha0 : a ≠ 0 := inv_ne_zero ha

  have hTf : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
      ∃ c : ℂ, CuspForm.heckeTLin 2 hℓ hℓN (a • g) = c • (a • g) :=
    fun ℓ hℓ hℓN => by obtain ⟨c, hc⟩ := hT ℓ hℓ hℓN; exact ⟨c, smul_eigen_T hℓ hℓN a hc⟩
  have hUf : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ℓ ∣ N),
      ∃ c : ℂ, CuspForm.heckeULin 2 hℓN (a • g) = c • (a • g) :=
    fun ℓ hℓ hℓN => by obtain ⟨c, hc⟩ := hU ℓ hℓ hℓN; exact ⟨c, smul_eigen_U hℓN a hc⟩

  have hsmul : ∀ n : ℕ, qCoeff (⇑(a • g)) n = a * qCoeff g n := by
    intro n
    have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 ⇑g) 0 :=
      ModularFormClass.analyticAt_cuspFunction_zero g one_pos
        (CongruenceSubgroup.one_mem_strictPeriods_Gamma0 N)
    show (UpperHalfPlane.qExpansion 1 ⇑(a • g)).coeff n = a * (UpperHalfPlane.qExpansion 1 ⇑g).coeff n
    rw [show (⇑(a • g) : UpperHalfPlane → ℂ) = a • ⇑g from rfl, UpperHalfPlane.qExpansion_smul han]
    simp
  have hf1 : qCoeff (⇑(a • g)) 1 = 1 := by rw [hsmul, ha_def, inv_mul_cancel₀ ha]
  refine ⟨a • g, ?_, a, ha0, rfl⟩
  rw [CuspForm.isNormalizedEigenform_iff_heckeTLin]
  refine ⟨hf1, fun p hp => ⟨fun hpN => ?_, fun hpN => ?_⟩⟩
  · obtain ⟨c, hc⟩ := hTf p hp hpN
    have hc1 := (CuspForm.heckeTLin_apply_eq_smul_iff 2 hp hpN (a • g) c).mp hc 1
    rw [ModularForm.coeffHeckeT_apply, one_mul, if_neg (fun h => hp.ne_one (Nat.dvd_one.mp h)),
      add_zero, hf1, mul_one] at hc1
    rw [hc, ← hc1]
  · obtain ⟨c, hc⟩ := hUf p hp hpN
    have hc1 := (CuspForm.heckeULin_apply_eq_smul_iff 2 hpN (a • g) c).mp hc 1
    rw [ModularForm.coeffHeckeU_apply, one_mul, hf1, mul_one] at hc1
    rw [hc, ← hc1]

theorem exists_isNormalizedEigenform_of_isMaximal (𝔪 : Ideal (fullC N)) (h𝔪 : 𝔪.IsMaximal) :
    ∃ f : S2 N, f.IsNormalizedEigenform ∧ ∀ T ∈ 𝔪, ((fullC N).val T) f = 0 := by
  obtain ⟨g, hg0, hg⟩ := exists_forall_mem_apply_eq_zero (K := ℂ) (fullC N).val Subtype.val_injective 𝔪 h𝔪
  have heigen : ∀ T : fullC N, ∃ c : ℂ, ((fullC N).val T) g = c • g := by
    intro T
    obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem 𝔪 h𝔪 T
    refine ⟨c, ?_⟩
    have h0 : ((fullC N).val (T - algebraMap ℂ (fullC N) c)) g = 0 := hg _ hc
    rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, sub_eq_zero, Module.algebraMap_end_apply] at h0
    exact h0
  have hTgen : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N), ∃ c : ℂ, CuspForm.heckeTLin 2 hℓ hℓN g = c • g := by
    intro ℓ hℓ hℓN
    exact heigen ⟨CuspForm.heckeTLin 2 hℓ hℓN, Algebra.subset_adjoin
      (CuspForm.heckeTLin_mem_heckeGenerators hℓ hℓN (by simp))⟩
  have hUgen : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ℓ ∣ N), ∃ c : ℂ, CuspForm.heckeULin 2 hℓN g = c • g := by
    intro ℓ hℓ hℓN
    exact heigen ⟨CuspForm.heckeULin 2 hℓN, Algebra.subset_adjoin
      (CuspForm.heckeULin_mem_heckeGenerators hℓ hℓN (by simp))⟩
  obtain ⟨f, hf, a, ha0, hfa⟩ := exists_isNormalizedEigenform_smul_eq hTgen hUgen hg0
  refine ⟨f, hf, fun T hT => ?_⟩
  rw [hfa, map_smul, hg T hT, smul_zero]

theorem coe_mem_fullC (S : Set ℕ) (t : CuspForm.heckeAlgebra N 2 S) :
    (t : Module.End ℂ (S2 N)) ∈ fullC N := by
  have hle : CuspForm.heckeAlgebra N 2 S ≤ (fullC N).restrictScalars ℤ := by
    refine Algebra.adjoin_le ?_
    intro T hT
    exact Algebra.subset_adjoin (CuspForm.heckeGenerators_mono (Set.empty_subset S) hT)
  exact hle t.2

theorem isNilpotent_of_forall_apply_eq_zero
    (F : ∀ 𝔪 : Ideal (fullC N), 𝔪.IsMaximal → S2 N)
    (hF0 : ∀ 𝔪 h𝔪, F 𝔪 h𝔪 ≠ 0)
    (hF : ∀ 𝔪 h𝔪, ∀ T ∈ 𝔪, ((fullC N).val T) (F 𝔪 h𝔪) = 0)
    (x : fullC N) (hx : ∀ 𝔪 h𝔪, ((fullC N).val x) (F 𝔪 h𝔪) = 0) :
    IsNilpotent x := by
  have : IsArtinianRing (fullC N) := IsArtinianRing.of_finite ℂ _
  rw [← mem_nilradical, nilradical_eq_sInf]
  refine Submodule.mem_sInf.mpr fun 𝔮 h𝔮 => ?_
  have : Ideal.IsPrime 𝔮 := h𝔮
  have h𝔮max : Ideal.IsMaximal 𝔮 := IsArtinianRing.isMaximal_of_isPrime 𝔮
  by_contra hx𝔮
  obtain ⟨z, m, hm, hzm⟩ := h𝔮max.exists_inv hx𝔮
  have happ : ((fullC N).val (z * x + m)) (F 𝔮 h𝔮max) = F 𝔮 h𝔮max := by
    rw [hzm]
    rfl
  rw [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, hx 𝔮 h𝔮max, map_zero,
    zero_add, hF 𝔮 h𝔮max m hm] at happ
  exact hF0 𝔮 h𝔮max happ.symm

end Hecke
p2m_reactivate "P2MW.S_CuspForm_exists_isNormalizedEigenform_annihilator_le_of_isPrime.P2mWs11ER.fullC"

end P2mWs11ER
p2m_reactivate "P2MW.S_CuspForm_exists_isNormalizedEigenform_annihilator_le_of_isPrime.P2mWs11ER.fullC P2MW.S_CuspForm_exists_isNormalizedEigenform_annihilator_le_of_isPrime.P2mWs11ER"

open P2mWs11ER in
theorem solution {N : ℕ} [NeZero N]
    (S : Set ℕ) (𝔭 : Ideal (CuspForm.heckeAlgebra N 2 S)) (h𝔭 : 𝔭.IsPrime) :
    ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2, f.IsNormalizedEigenform ∧
      ∀ t : CuspForm.heckeAlgebra N 2 S,
        (t : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) f = 0 → t ∈ 𝔭 := by
  classical
  have := h𝔭

  have hchoice : ∀ 𝔪 : {I : Ideal (fullC N) // I.IsMaximal},
      ∃ f : S2 N, f.IsNormalizedEigenform ∧ ∀ T ∈ 𝔪.1, ((fullC N).val T) f = 0 :=
    fun 𝔪 => exists_isNormalizedEigenform_of_isMaximal 𝔪.1 𝔪.2
  choose F hF1 hF2 using hchoice
  have : IsArtinianRing (fullC N) := IsArtinianRing.of_finite ℂ _
  have : Finite {I : Ideal (fullC N) // I.IsMaximal} :=
    (IsArtinianRing.setOfPred_isMaximal_finite (fullC N)).to_subtype
  let : Fintype {I : Ideal (fullC N) // I.IsMaximal} := Fintype.ofFinite _
  have hF0 : ∀ 𝔪 : {I : Ideal (fullC N) // I.IsMaximal}, F 𝔪 ≠ 0 := by
    intro 𝔪 h0
    have h1 := (hF1 𝔪).qCoeff_one
    rw [h0, FunLike.coe_zero] at h1
    simp [ModularFormClass.qCoeff, UpperHalfPlane.qExpansion_zero] at h1
  by_contra hcon

  have hwit : ∀ 𝔪 : {I : Ideal (fullC N) // I.IsMaximal},
      ∃ y : CuspForm.heckeAlgebra N 2 S, (y : Module.End ℂ (S2 N)) (F 𝔪) = 0 ∧ y ∉ 𝔭 := by
    intro 𝔪
    by_contra hy
    exact hcon ⟨F 𝔪, hF1 𝔪, fun t ht => not_not.mp fun hnt => hy ⟨t, ht, hnt⟩⟩
  choose y hy1 hy2 using hwit
  set x : CuspForm.heckeAlgebra N 2 S := ∏ 𝔪, y 𝔪 with hx_def
  have hx𝔭 : x ∉ 𝔭 := by
    intro hx
    obtain ⟨𝔪, _, h𝔪⟩ := Ideal.IsPrime.prod_mem_iff.mp hx
    exact hy2 𝔪 h𝔪
  have hxkill : ∀ 𝔪 : {I : Ideal (fullC N) // I.IsMaximal}, (x : Module.End ℂ (S2 N)) (F 𝔪) = 0 := by
    intro 𝔪
    have hperm : x = (∏ 𝔪' ∈ Finset.univ.erase 𝔪, y 𝔪') * y 𝔪 := by
      rw [hx_def, Finset.prod_erase_mul _ _ (Finset.mem_univ 𝔪)]
    rw [hperm, Subalgebra.coe_mul, Module.End.mul_apply, hy1 𝔪, map_zero]

  let x' : fullC N := ⟨(x : Module.End ℂ (S2 N)), coe_mem_fullC S x⟩
  have hnil : IsNilpotent x' :=
    isNilpotent_of_forall_apply_eq_zero (fun 𝔪 h𝔪 => F ⟨𝔪, h𝔪⟩) (fun 𝔪 h𝔪 => hF0 ⟨𝔪, h𝔪⟩)
      (fun 𝔪 h𝔪 => hF2 ⟨𝔪, h𝔪⟩) x' (fun 𝔪 h𝔪 => hxkill ⟨𝔪, h𝔪⟩)
  obtain ⟨k, hk⟩ := hnil
  have hxk : x ^ k = 0 := by
    apply Subtype.ext
    have := congrArg Subtype.val hk
    simpa [x'] using this
  exact hx𝔭 (h𝔭.mem_of_pow_mem k (by rw [hxk]; exact 𝔭.zero_mem))

end
end P2MW.S_CuspForm_exists_isNormalizedEigenform_annihilator_le_of_isPrime
end

-- Theorems/Thm_CuspForm_exists_isNormalizedEigenform_annihilator_le_of_isPrime.lean
section
theorem CuspForm.exists_isNormalizedEigenform_annihilator_le_of_isPrime {N : ℕ} [NeZero N]
    (S : Set ℕ) (𝔭 : Ideal (CuspForm.heckeAlgebra N 2 S)) (h𝔭 : 𝔭.IsPrime) :
    ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2, f.IsNormalizedEigenform ∧
      ∀ t : CuspForm.heckeAlgebra N 2 S,
        (t : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) f = 0 → t ∈ 𝔭 := by level50_revert_exact @_root_.P2MW.S_CuspForm_exists_isNormalizedEigenform_annihilator_le_of_isPrime.solution
end

-- P2M/Sol/S_CuspForm_IsNormalizedEigenform_exists_ringHom_heckeAlgebra.lean
section
namespace P2MW.S_CuspForm_IsNormalizedEigenform_exists_ringHom_heckeAlgebra

noncomputable section

open ModularForm ModularFormClass

namespace FrobChareqC2

variable {N : ℕ} {k : ℤ}

theorem hΓ (N : ℕ) :
    (1 : ℝ) ∈ (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma0 N)).strictPeriods :=
  CongruenceSubgroup.one_mem_strictPeriods_Gamma0 N

theorem qCoeff_add (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) (n : ℕ) :
    qCoeff ⇑(f + g) n = qCoeff ⇑f n + qCoeff ⇑g n := by
  simp only [qCoeff, FunLike.coe_add]
  rw [ModularForm.qExpansion_add one_pos (hΓ N) f g, map_add]

theorem qCoeff_smul (c : ℂ) (f : CuspForm (CongruenceSubgroup.Gamma0 N) k) (n : ℕ) :
    qCoeff ⇑(c • f) n = c * qCoeff ⇑f n := by
  have h1 : ⇑(c • f) = c • ⇑f := by ext z; simp
  simp only [qCoeff, h1]
  rw [ModularForm.qExpansion_smul one_pos (hΓ N) c f]
  simp

end FrobChareqC2

p2m_open "P2MW.S_CuspForm_IsNormalizedEigenform_exists_ringHom_heckeAlgebra.FrobChareqC2 CuspForm ModularForm.CuspForm"

namespace FrobChareqC2

def eigenChar {N : ℕ} [NeZero N] (S : Set ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) :
    heckeAlgebra N 2 S → ℂ := fun t =>
  qCoeff ((t : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) f) 1

theorem eigen_of_mem {N : ℕ} [NeZero N] {S : Set ℕ} {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2}
    (hf : f.IsNormalizedEigenform) {t : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)}
    (ht : t ∈ heckeAlgebra N 2 S) : t f = (qCoeff ⇑(t f) 1) • f := by
  have h1 : qCoeff ⇑f 1 = 1 := hf.qCoeff_one
  have hgen := (CuspForm.isNormalizedEigenform_iff_heckeTLin f).mp hf
  refine Algebra.adjoin_induction
    (p := fun (t : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) _ =>
      t f = (qCoeff ⇑(t f) 1) • f) ?_ ?_ ?_ ?_ ht
  · rintro x (⟨ℓ, hℓ, hℓN, -, rfl⟩ | ⟨q, hqN, hq, -, rfl⟩)
    · have h := (hgen.2 ℓ hℓ).1 hℓN
      rw [h, qCoeff_smul, h1, mul_one]
    · have h := (hgen.2 q hq).2 hqN
      rw [h, qCoeff_smul, h1, mul_one]
  · intro r
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
      ← Int.cast_smul_eq_zsmul ℂ, qCoeff_smul, h1, mul_one]
  · intro x y _ _ hx hy
    rw [LinearMap.add_apply, qCoeff_add, add_smul, ← hx, ← hy]
  · intro x y _ _ hx hy
    rw [Module.End.mul_apply, hy, map_smul, hx, smul_smul, qCoeff_smul, h1, mul_one]

end FrobChareqC2

theorem solution {N : ℕ} [NeZero N] {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2} (hf : f.IsNormalizedEigenform) (S : Set ℕ) : ∃ χ : CuspForm.heckeAlgebra N 2 S →+* ℂ, (∀ t : CuspForm.heckeAlgebra N 2 S, (t : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) f = χ t • f) ∧ (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (hℓS : ℓ ∉ S), χ (CuspForm.heckeAlgebra.T hℓ hℓN hℓS) = ModularFormClass.qCoeff f ℓ) ∧ ∀ (q : ℕ) (hq : q.Prime) (hqN : q ∣ N) (hqS : q ∉ S), χ (CuspForm.heckeAlgebra.U hq hqN hqS) = ModularFormClass.qCoeff f q := by
  have h1 : qCoeff ⇑f 1 = 1 := hf.qCoeff_one
  have hgen := (CuspForm.isNormalizedEigenform_iff_heckeTLin f).mp hf
  have key : ∀ t : heckeAlgebra N 2 S,
      (t : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) f = eigenChar S f t • f :=
    fun t => eigen_of_mem hf t.2
  let χ : heckeAlgebra N 2 S →+* ℂ :=
    { toFun := eigenChar S f
      map_one' := by
        show qCoeff ⇑((1 : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) f) 1 = 1
        rw [Module.End.one_apply, h1]
      map_mul' := fun t t' => by
        show qCoeff ⇑(((t : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) * (t' : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2))) f) 1 = eigenChar S f t * eigenChar S f t'
        rw [Module.End.mul_apply, key t', map_smul, key t, smul_smul, qCoeff_smul, h1, mul_one, mul_comm]
      map_zero' := by
        show qCoeff ⇑((0 : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) f) 1 = 0
        rw [LinearMap.zero_apply]
        have := qCoeff_smul (0 : ℂ) f 1
        rw [zero_smul, zero_mul] at this
        exact this
      map_add' := fun t t' => by
        show qCoeff ⇑(((t : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) + (t' : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2))) f) 1 = eigenChar S f t + eigenChar S f t'
        rw [LinearMap.add_apply, qCoeff_add]
        rfl }
  refine ⟨χ, key, fun ℓ hℓ hℓN hℓS => ?_, fun q hq hqN hqS => ?_⟩
  · show qCoeff ⇑((CuspForm.heckeTLin 2 hℓ hℓN) f) 1 = qCoeff ⇑f ℓ
    rw [(hgen.2 ℓ hℓ).1 hℓN, qCoeff_smul, h1, mul_one]
  · show qCoeff ⇑((CuspForm.heckeULin 2 hqN) f) 1 = qCoeff ⇑f q
    rw [(hgen.2 q hq).2 hqN, qCoeff_smul, h1, mul_one]

end
end P2MW.S_CuspForm_IsNormalizedEigenform_exists_ringHom_heckeAlgebra
end

-- Theorems/Thm_CuspForm_IsNormalizedEigenform_exists_ringHom_heckeAlgebra.lean
section
theorem CuspForm.IsNormalizedEigenform.exists_ringHom_heckeAlgebra {N : ℕ} [NeZero N] {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2} (hf : f.IsNormalizedEigenform) (S : Set ℕ) : ∃ χ : CuspForm.heckeAlgebra N 2 S →+* ℂ, (∀ t : CuspForm.heckeAlgebra N 2 S, (t : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) f = χ t • f) ∧ (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (hℓS : ℓ ∉ S), χ (CuspForm.heckeAlgebra.T hℓ hℓN hℓS) = ModularFormClass.qCoeff f ℓ) ∧ ∀ (q : ℕ) (hq : q.Prime) (hqN : q ∣ N) (hqS : q ∉ S), χ (CuspForm.heckeAlgebra.U hq hqN hqS) = ModularFormClass.qCoeff f q := by level50_revert_exact @_root_.P2MW.S_CuspForm_IsNormalizedEigenform_exists_ringHom_heckeAlgebra.solution
end

#print axioms CuspForm.exists_isNormalizedEigenform_annihilator_le_of_isPrime
#print axioms CuspForm.IsNormalizedEigenform.exists_ringHom_heckeAlgebra

namespace CuspForm

open CongruenceSubgroup ModularFormClass

/-- A characteristic-zero Hecke character is realized over the complex numbers
with exactly the same kernel. The integral Hecke algebra is finite over ℤ,
so comparable primes lying above zero coincide. -/
theorem exists_eigenform_same_ker {N : ℕ} [NeZero N] {S : Set ℕ}
    {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (χ : heckeAlgebra N 2 S →+* R) :
    ∃ f : CuspForm (Gamma0 N) 2, f.IsNormalizedEigenform ∧
      ∃ μ : heckeAlgebra N 2 S →+* ℂ, RingHom.ker μ = RingHom.ker χ ∧
        (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (hℓS : ℓ ∉ S),
          μ (heckeAlgebra.T hℓ hℓN hℓS) = qCoeff f ℓ) ∧
        ∀ (q : ℕ) (hq : q.Prime) (hqN : q ∣ N) (hqS : q ∉ S),
          μ (heckeAlgebra.U hq hqN hqS) = qCoeff f q := by
  have := moduleFinite_heckeAlgebra_two N S
  have hχ := RingHom.ker_isPrime χ
  obtain ⟨f,hf,h⟩ := exists_isNormalizedEigenform_annihilator_le_of_isPrime
    S (RingHom.ker χ) inferInstance
  obtain ⟨μ,he,hT,hU⟩ := hf.exists_ringHom_heckeAlgebra S
  have hμ := RingHom.ker_isPrime μ
  refine ⟨f,hf,μ,?_,hT,hU⟩
  apply Algebra.QuasiFinite.eq_of_le_of_under_eq (R := ℤ)
  · intro t ht
    apply h t
    rw [he, RingHom.mem_ker.mp ht, zero_smul]
  · ext a
    simp only [Ideal.mem_under, RingHom.mem_ker, algebraMap_int_eq, Int.coe_castRingHom,
      map_intCast, Int.cast_eq_zero]

/-- Integer values of the characteristic-zero Hecke character recover the
corresponding complex Fourier coefficients, even with omitted operators. -/
theorem exists_eigenform_int_coeff {N : ℕ} [NeZero N] {S : Set ℕ}
    {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (χ : heckeAlgebra N 2 S →+* R) :
    ∃ f : CuspForm (Gamma0 N) 2, f.IsNormalizedEigenform ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (hℓS : ℓ ∉ S) (a : ℤ),
        χ (heckeAlgebra.T hℓ hℓN hℓS) = (a : R) → qCoeff f ℓ = (a : ℂ) := by
  obtain ⟨f,hf,μ,hμ,hT,-⟩ := exists_eigenform_same_ker χ
  refine ⟨f,hf,fun ℓ hℓ hℓN hℓS a ha => ?_⟩
  have ht : heckeAlgebra.T hℓ hℓN hℓS - (a : heckeAlgebra N 2 S) ∈ RingHom.ker μ := by
    rw [hμ, RingHom.mem_ker, map_sub, map_intCast, ha, sub_self]
  rw [RingHom.mem_ker, map_sub, map_intCast, hT, sub_eq_zero] at ht
  exact ht

#print axioms exists_eigenform_same_ker
#print axioms exists_eigenform_int_coeff

end CuspForm
