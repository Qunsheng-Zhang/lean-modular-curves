/- Adapted from Anthropic FLT, 6e837e75355538c7f80bab5b956861e86c4eacc2.
   Sources are marked below. Apache-2.0. See Definitions/LICENSE, NOTICE and ATTRIBUTION.md.
   The analytic operator theorems are provided by the Level50Operator modules. -/
import Level50OperatorMatrix
import Level50OperatorCusps
import Level50OperatorFourier
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Lie.OfAssociative

-- Definitions/Def_ModularForm_HeckeOperatorForms.lean
set_option autoImplicit false

noncomputable section

namespace ModularForm

variable {N : ℕ} {p : ℕ}

def heckeTLin (k : ℤ) (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ModularForm (CongruenceSubgroup.Gamma0 N) k →ₗ[ℂ] ModularForm (CongruenceSubgroup.Gamma0 N) k :=
  have : NeZero N := ⟨fun h => hpN (h ▸ dvd_zero p)⟩
  { toFun := fun f =>
      { toFun := heckeT k p ⇑f
        slash_action_eq' := fun γ hγ => heckeT_slash_eq_self_of_mem_Gamma0' k hp hpN
          (fun γ hγ => SlashInvariantFormClass.slash_action_eq f γ hγ) γ hγ
        holo' := M4cP1W2.mdifferentiable_heckeT k p (ModularFormClass.holo f)
        bdd_at_cusps' := fun hc => ModularForm.S06W2.isBoundedAt_heckeT f p hc }
    map_add' := fun f g => DFunLike.coe_injective <|
      show heckeT k p ⇑(f + g) = heckeT k p ⇑f + heckeT k p ⇑g by rw [FunLike.coe_add, heckeT_add]
    map_smul' := fun c f => DFunLike.coe_injective <|
      show heckeT k p ⇑(c • f) = c • heckeT k p ⇑f by rw [FunLike.coe_smul, heckeT_smul] }

def heckeULin (k : ℤ) [NeZero N] (hpN : p ∣ N) :
    ModularForm (CongruenceSubgroup.Gamma0 N) k →ₗ[ℂ] ModularForm (CongruenceSubgroup.Gamma0 N) k where
  toFun f :=
    { toFun := heckeU k p ⇑f
      slash_action_eq' := fun γ hγ => heckeU_slash_eq_self_of_mem_Gamma0' k hpN
        (fun γ hγ => SlashInvariantFormClass.slash_action_eq f γ hγ) γ hγ
      holo' := M4cP1W2.mdifferentiable_heckeU k p (ModularFormClass.holo f)
      bdd_at_cusps' := fun hc => ModularForm.S06W2.isBoundedAt_heckeU f p hc }
  map_add' f g := DFunLike.coe_injective <|
    show heckeU k p ⇑(f + g) = heckeU k p ⇑f + heckeU k p ⇑g by rw [FunLike.coe_add, heckeU_add]
  map_smul' c f := DFunLike.coe_injective <|
    show heckeU k p ⇑(c • f) = c • heckeU k p ⇑f by rw [FunLike.coe_smul, heckeU_smul]

@[simp] theorem coe_heckeTLin_apply (k : ℤ) (hp : p.Prime) (hpN : ¬ p ∣ N)
    (f : ModularForm (CongruenceSubgroup.Gamma0 N) k) : ⇑(heckeTLin k hp hpN f) = heckeT k p ⇑f := rfl

@[simp] theorem coe_heckeULin_apply (k : ℤ) [NeZero N] (hpN : p ∣ N)
    (f : ModularForm (CongruenceSubgroup.Gamma0 N) k) : ⇑(heckeULin k hpN f) = heckeU k p ⇑f := rfl

theorem heckeTLin_apply_apply (k : ℤ) (hp : p.Prime) (hpN : ¬ p ∣ N)
    (f : ModularForm (CongruenceSubgroup.Gamma0 N) k) (τ : UpperHalfPlane) :
    heckeTLin k hp hpN f τ = heckeT k p ⇑f τ := rfl

theorem heckeULin_apply_apply (k : ℤ) [NeZero N] (hpN : p ∣ N)
    (f : ModularForm (CongruenceSubgroup.Gamma0 N) k) (τ : UpperHalfPlane) :
    heckeULin k hpN f τ = heckeU k p ⇑f τ := rfl

end ModularForm

namespace CuspForm

open ModularForm

variable {N : ℕ} {p : ℕ}

def heckeTLin (k : ℤ) (hp : p.Prime) (hpN : ¬ p ∣ N) :
    CuspForm (CongruenceSubgroup.Gamma0 N) k →ₗ[ℂ] CuspForm (CongruenceSubgroup.Gamma0 N) k :=
  have : NeZero N := ⟨fun h => hpN (h ▸ dvd_zero p)⟩
  { toFun := fun f =>
      { toFun := heckeT k p ⇑f
        slash_action_eq' := fun γ hγ => heckeT_slash_eq_self_of_mem_Gamma0' k hp hpN
          (fun γ hγ => SlashInvariantFormClass.slash_action_eq f γ hγ) γ hγ
        holo' := M4cP1W2.mdifferentiable_heckeT k p (CuspFormClass.holo f)
        zero_at_cusps' := fun hc => ModularForm.S06W2.isZeroAt_heckeT f p hc }
    map_add' := fun f g => DFunLike.coe_injective <|
      show heckeT k p ⇑(f + g) = heckeT k p ⇑f + heckeT k p ⇑g by rw [FunLike.coe_add, heckeT_add]
    map_smul' := fun c f => DFunLike.coe_injective <|
      show heckeT k p ⇑(c • f) = c • heckeT k p ⇑f by rw [FunLike.coe_smul, heckeT_smul] }

def heckeULin (k : ℤ) [NeZero N] (hpN : p ∣ N) :
    CuspForm (CongruenceSubgroup.Gamma0 N) k →ₗ[ℂ] CuspForm (CongruenceSubgroup.Gamma0 N) k where
  toFun f :=
    { toFun := heckeU k p ⇑f
      slash_action_eq' := fun γ hγ => heckeU_slash_eq_self_of_mem_Gamma0' k hpN
        (fun γ hγ => SlashInvariantFormClass.slash_action_eq f γ hγ) γ hγ
      holo' := M4cP1W2.mdifferentiable_heckeU k p (CuspFormClass.holo f)
      zero_at_cusps' := fun hc => ModularForm.S06W2.isZeroAt_heckeU f p hc }
  map_add' f g := DFunLike.coe_injective <|
    show heckeU k p ⇑(f + g) = heckeU k p ⇑f + heckeU k p ⇑g by rw [FunLike.coe_add, heckeU_add]
  map_smul' c f := DFunLike.coe_injective <|
    show heckeU k p ⇑(c • f) = c • heckeU k p ⇑f by rw [FunLike.coe_smul, heckeU_smul]

@[simp] theorem coe_heckeTLin_apply (k : ℤ) (hp : p.Prime) (hpN : ¬ p ∣ N)
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) k) : ⇑(heckeTLin k hp hpN f) = heckeT k p ⇑f := rfl

@[simp] theorem coe_heckeULin_apply (k : ℤ) [NeZero N] (hpN : p ∣ N)
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) k) : ⇑(heckeULin k hpN f) = heckeU k p ⇑f := rfl

theorem heckeTLin_apply_apply (k : ℤ) (hp : p.Prime) (hpN : ¬ p ∣ N)
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) k) (τ : UpperHalfPlane) :
    heckeTLin k hp hpN f τ = heckeT k p ⇑f τ := rfl

theorem heckeULin_apply_apply (k : ℤ) [NeZero N] (hpN : p ∣ N)
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) k) (τ : UpperHalfPlane) :
    heckeULin k hpN f τ = heckeU k p ⇑f τ := rfl

end CuspForm

end

-- P2M/Sol/S_ModularForm_coeffHeckeT_comm.lean
namespace ModularForm
theorem coeffHeckeU_comm (p q : ℕ) (a : ℕ → ℂ) :
    coeffHeckeU p (coeffHeckeU q a) = coeffHeckeU q (coeffHeckeU p a) := by
  funext n
  simp only [coeffHeckeU_apply, Nat.mul_right_comm]

theorem coeffHeckeT_coeffHeckeU_comm (k : ℤ) {p q : ℕ} (hpq : Nat.Coprime p q) (a : ℕ → ℂ) :
    coeffHeckeT k p (coeffHeckeU q a) = coeffHeckeU q (coeffHeckeT k p a) := by
  funext n
  simp only [coeffHeckeT_apply, coeffHeckeU_apply]
  have hiff : p ∣ n * q ↔ p ∣ n := hpq.dvd_mul_right
  by_cases hpn : p ∣ n
  · rw [if_pos hpn, if_pos (hiff.mpr hpn), Nat.mul_right_comm, Nat.div_mul_right_comm hpn]
  · rw [if_neg hpn, if_neg (fun h => hpn (hiff.mp h)), Nat.mul_right_comm]

theorem coeffHeckeT_comm (k : ℤ) {p q : ℕ} (hpq : Nat.Coprime p q) (a : ℕ → ℂ) :
    coeffHeckeT k p (coeffHeckeT k q a) = coeffHeckeT k q (coeffHeckeT k p a) := by
  funext n
  simp only [coeffHeckeT_apply]
  have hq : q ∣ n * p ↔ q ∣ n := hpq.symm.dvd_mul_right
  have hp : p ∣ n * q ↔ p ∣ n := hpq.dvd_mul_right
  have hpq' : ∀ {m : ℕ}, p ∣ m → (q ∣ m / p ↔ p * q ∣ m) := fun h =>
    Nat.dvd_div_iff_mul_dvd h
  have hqp' : ∀ {m : ℕ}, q ∣ m → (p ∣ m / q ↔ q * p ∣ m) := fun h =>
    Nat.dvd_div_iff_mul_dvd h
  by_cases hpn : p ∣ n <;> by_cases hqn : q ∣ n
  ·
    have hpqn : p * q ∣ n := hpq.mul_dvd_of_dvd_of_dvd hpn hqn
    rw [if_pos (hq.mpr hqn), if_pos hpn, if_pos ((hpq' hpn).mpr hpqn), if_pos (hp.mpr hpn),
      if_pos hqn, if_pos ((hqp' hqn).mpr (mul_comm p q ▸ hpqn)),
      Nat.mul_right_comm, Nat.div_mul_right_comm hqn, Nat.div_mul_right_comm hpn,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm q p]
    ring
  ·
    have h1 : ¬ q ∣ n / p := fun h => hqn (Nat.dvd_trans (Nat.dvd_mul_left q p) ((hpq' hpn).mp h))
    rw [if_neg (fun h => hqn (hq.mp h)), if_pos hpn, if_neg h1, if_pos (hp.mpr hpn), if_neg hqn,
      Nat.mul_right_comm, Nat.div_mul_right_comm hpn]
    ring
  ·
    have h1 : ¬ p ∣ n / q := fun h => hpn (Nat.dvd_trans (Nat.dvd_mul_left p q) ((hqp' hqn).mp h))
    rw [if_pos (hq.mpr hqn), if_neg hpn, if_neg (fun h => hpn (hp.mp h)), if_pos hqn, if_neg h1,
      Nat.mul_right_comm, Nat.div_mul_right_comm hqn]
    ring
  ·
    rw [if_neg (fun h => hqn (hq.mp h)), if_neg hpn, if_neg (fun h => hpn (hp.mp h)), if_neg hqn,
      Nat.mul_right_comm]

end ModularForm

open CongruenceSubgroup ModularFormClass
open scoped MatrixGroups
namespace CuspForm

variable {N : ℕ} [NeZero N] (k : ℤ) {p q : ℕ}

omit [NeZero N] in
private theorem one_strict_period :
    (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma0]
  exact AddSubgroup.mem_zmultiples 1

omit [NeZero N] in
theorem qCoeff_heckeTLin (hp : p.Prime) (hpN : ¬ p ∣ N) (f : CuspForm (Gamma0 N) k) :
    qCoeff (heckeTLin k hp hpN f) = ModularForm.coeffHeckeT k p (qCoeff f) :=
  funext (M4cP1W2.qCoeff_heckeT_class hp.ne_zero f one_strict_period)

theorem qCoeff_heckeULin (hpN : p ∣ N) (f : CuspForm (Gamma0 N) k) :
    qCoeff (heckeULin k hpN f) = ModularForm.coeffHeckeU p (qCoeff f) :=
  funext (M4cP1W2.qCoeff_heckeU_class (ne_zero_of_dvd_ne_zero (NeZero.ne N) hpN)
    f one_strict_period)

omit [NeZero N] in
theorem heckeTLin_comm (hp : p.Prime) (hpN : ¬ p ∣ N) (hq : q.Prime) (hqN : ¬ q ∣ N) :
    Commute (heckeTLin k hp hpN) (heckeTLin k hq hqN) := by
  have : NeZero N := ⟨fun h => hpN (h ▸ dvd_zero p)⟩
  by_cases he : p = q
  · subst q
    exact Commute.refl _
  apply LinearMap.ext
  intro f
  apply M4cP1W2.eq_of_forall_qCoeff_eq one_strict_period
  rw [Module.End.mul_apply, Module.End.mul_apply, qCoeff_heckeTLin, qCoeff_heckeTLin,
    qCoeff_heckeTLin, qCoeff_heckeTLin,
    ModularForm.coeffHeckeT_comm k ((Nat.coprime_primes hp hq).mpr he)]
  exact fun _ => rfl

theorem heckeTLin_heckeULin_comm (hp : p.Prime) (hpN : ¬ p ∣ N) (hqN : q ∣ N) :
    Commute (heckeTLin k hp hpN) (heckeULin k hqN) := by
  have hc := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ q from fun hd => hpN (hd.trans hqN))
  apply LinearMap.ext
  intro f
  apply M4cP1W2.eq_of_forall_qCoeff_eq one_strict_period
  rw [Module.End.mul_apply, Module.End.mul_apply, qCoeff_heckeTLin, qCoeff_heckeULin,
    qCoeff_heckeULin, qCoeff_heckeTLin, ModularForm.coeffHeckeT_coeffHeckeU_comm k hc]
  exact fun _ => rfl

theorem heckeULin_comm (hpN : p ∣ N) (hqN : q ∣ N) :
    Commute (heckeULin k hpN) (heckeULin k hqN) := by
  apply LinearMap.ext
  intro f
  apply M4cP1W2.eq_of_forall_qCoeff_eq one_strict_period
  rw [Module.End.mul_apply, Module.End.mul_apply, qCoeff_heckeULin, qCoeff_heckeULin,
    qCoeff_heckeULin, qCoeff_heckeULin, ModularForm.coeffHeckeU_comm p q]
  exact fun _ => rfl

end CuspForm

#print axioms CuspForm.heckeTLin_comm
#print axioms CuspForm.heckeTLin_heckeULin_comm
#print axioms CuspForm.heckeULin_comm
