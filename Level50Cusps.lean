/- Adapted from Anthropic FLT, 6e837e75355538c7f80bab5b956861e86c4eacc2.
   Apache-2.0, see Definitions/LICENSE and NOTICE. The source paths are marked
   below. Each original file has its own section. -/
import Level50Port
import Level50IndexDefs
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.ChineseRemainder


-- Definitions/Def_ModularCurve_CuspSpace.lean
section
open Matrix Matrix.SpecialLinearGroup OnePoint CongruenceSubgroup

open scoped MatrixGroups

namespace ModularCurve

noncomputable section

def ratPoint (a c : ℤ) : OnePoint ℚ :=
  if c = 0 then ∞ else (((a : ℚ) / (c : ℚ) : ℚ) : OnePoint ℚ)

@[simp] lemma ratPoint_zero_right (a : ℤ) : ratPoint a 0 = ∞ := if_pos rfl

lemma ratPoint_of_ne_zero (a : ℤ) {c : ℤ} (hc : c ≠ 0) :
    ratPoint a c = (((a : ℚ) / (c : ℚ) : ℚ) : OnePoint ℚ) := if_neg hc

@[simp] lemma ratPoint_one_zero : ratPoint 1 0 = ∞ := if_pos rfl

@[simp] lemma ratPoint_zero_one : ratPoint 0 1 = ((0 : ℚ) : OnePoint ℚ) := by
  simp [ratPoint]

lemma ratPoint_eq_infty_iff {a c : ℤ} : ratPoint a c = ∞ ↔ c = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · simp [ratPoint_of_ne_zero a hc, hc]

lemma ratPoint_mul_left {l : ℤ} (hl : l ≠ 0) (a c : ℤ) :
    ratPoint (l * a) (l * c) = ratPoint a c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [ratPoint_of_ne_zero _ (mul_ne_zero hl hc), ratPoint_of_ne_zero _ hc]
    push_cast
    rw [mul_div_mul_left _ _ (by exact_mod_cast hl)]

lemma ratPoint_neg_neg (a c : ℤ) : ratPoint (-a) (-c) = ratPoint a c := by
  simpa using ratPoint_mul_left (l := -1) (by norm_num) a c

lemma exists_ratPoint_eq (x : OnePoint ℚ) : ∃ a c : ℤ, IsCoprime a c ∧ ratPoint a c = x := by
  cases x with
  | infty => exact ⟨1, 0, isCoprime_one_left, rfl⟩
  | coe q =>
    refine ⟨q.num, (q.den : ℤ), ?_, ?_⟩
    · rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [Int.gcd] using q.reduced
    · rw [ratPoint_of_ne_zero _ (by exact_mod_cast q.den_nz), OnePoint.coe_eq_coe,
        show ((q.den : ℤ) : ℚ) = (q.den : ℚ) by push_cast; ring, Rat.num_div_den]

@[simp] lemma mapGL_apply_coe (γ : SL(2, ℤ)) (i j : Fin 2) :
    (mapGL ℚ γ) i j = ((γ i j : ℤ) : ℚ) := by
  simp [mapGL]

lemma mapGL_smul_infty (γ : SL(2, ℤ)) :
    mapGL ℚ γ • (∞ : OnePoint ℚ) = ratPoint (γ 0 0) (γ 1 0) := by
  rw [smul_infty_eq_ite, mapGL_apply_coe, mapGL_apply_coe]
  rcases eq_or_ne (γ 1 0) 0 with h | h
  · simp [h]
  · rw [if_neg (by exact_mod_cast h), ratPoint_of_ne_zero _ h]

lemma mapGL_smul_ratPoint (γ : SL(2, ℤ)) {a c : ℤ} (h : a ≠ 0 ∨ c ≠ 0) :
    mapGL ℚ γ • ratPoint a c =
      ratPoint (γ 0 0 * a + γ 0 1 * c) (γ 1 0 * a + γ 1 1 * c) := by
  rcases eq_or_ne c 0 with rfl | hc
  ·
    replace h : a ≠ 0 := h.resolve_right (by simp)
    rw [ratPoint_zero_right, mapGL_smul_infty]
    simp only [mul_zero, add_zero]
    rw [mul_comm (γ 0 0) a, mul_comm (γ 1 0) a, ratPoint_mul_left h]
  ·
    rw [ratPoint_of_ne_zero _ hc, smul_some_eq_ite]
    have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    have hden : (mapGL ℚ γ) 1 0 * ((a : ℚ) / c) + (mapGL ℚ γ) 1 1
        = (((γ 1 0 * a + γ 1 1 * c : ℤ) : ℚ)) / (c : ℚ) := by
      simp only [mapGL_apply_coe]
      field_simp
      push_cast
      ring
    have hnum : (mapGL ℚ γ) 0 0 * ((a : ℚ) / c) + (mapGL ℚ γ) 0 1
        = (((γ 0 0 * a + γ 0 1 * c : ℤ) : ℚ)) / (c : ℚ) := by
      simp only [mapGL_apply_coe]
      field_simp
      push_cast
      ring
    rcases eq_or_ne (γ 1 0 * a + γ 1 1 * c) 0 with h0 | h0
    · rw [if_pos (by rw [hden, h0]; simp), h0, ratPoint_zero_right]
    · rw [if_neg (by rw [hden]; exact div_ne_zero (by exact_mod_cast h0) hcQ),
        ratPoint_of_ne_zero _ h0, hnum, hden, OnePoint.coe_eq_coe,
        div_div_div_cancel_right₀ hcQ]

lemma isCoprime_smul_pair (γ : SL(2, ℤ)) {a c : ℤ} (h : IsCoprime a c) :
    IsCoprime (γ 0 0 * a + γ 0 1 * c) (γ 1 0 * a + γ 1 1 * c) := by
  have := IsCoprime.mulVecSL (v := ![a, c]) (by simpa using h) γ
  simpa [Matrix.mulVec_fin_two] using this

variable (N : ℕ)

def Gamma0Q : Subgroup (GL (Fin 2) ℚ) := (Gamma0 N).map (mapGL ℚ)

lemma mem_Gamma0Q {g : GL (Fin 2) ℚ} :
    g ∈ Gamma0Q N ↔ ∃ γ ∈ Gamma0 N, mapGL ℚ γ = g := Iff.rfl

abbrev CuspSpace : Type := MulAction.orbitRel.Quotient (Gamma0Q N) (OnePoint ℚ)

namespace CuspSpace

def mk (x : OnePoint ℚ) : CuspSpace N := ⟦x⟧

lemma mk_surjective : Function.Surjective (mk N) := by
  rintro ⟨x⟩; exact ⟨x, rfl⟩

variable {N}

lemma mk_eq_mk_iff {x y : OnePoint ℚ} :
    mk N x = mk N y ↔ ∃ γ ∈ Gamma0 N, mapGL ℚ γ • y = x := by
  rw [mk, mk, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, γ, hγ, rfl⟩, hg⟩
    exact ⟨γ, hγ, hg⟩
  · rintro ⟨γ, hγ, hg⟩
    exact ⟨⟨mapGL ℚ γ, γ, hγ, rfl⟩, hg⟩

lemma mk_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (x : OnePoint ℚ) :
    mk N (mapGL ℚ γ • x) = mk N x :=
  mk_eq_mk_iff.mpr ⟨γ, hγ, rfl⟩

variable (N)

lemma mk_smul_infty_eq_of_mem {a b : SL(2, ℤ)} (hab : a⁻¹ * b ∈ Gamma0 N) :
    mk N (mapGL ℚ a⁻¹ • ∞) = mk N (mapGL ℚ b⁻¹ • ∞) := by
  have key : mapGL ℚ b⁻¹ • (∞ : OnePoint ℚ)
      = mapGL ℚ (a⁻¹ * b)⁻¹ • (mapGL ℚ a⁻¹ • (∞ : OnePoint ℚ)) := by
    have h1 : (a⁻¹ * b)⁻¹ * a⁻¹ = b⁻¹ := by group
    rw [← mul_smul, ← map_mul, h1]
  rw [key]
  exact (mk_smul (inv_mem hab) _).symm

def fromCoset : SL(2, ℤ) ⧸ Gamma0 N → CuspSpace N :=
  Quotient.lift (fun g => mk N (mapGL ℚ g⁻¹ • ∞))
    (fun _ _ hab => mk_smul_infty_eq_of_mem N (QuotientGroup.leftRel_apply.mp hab))

@[simp] lemma fromCoset_mk (g : SL(2, ℤ)) :
    fromCoset N ((g : SL(2, ℤ) ⧸ Gamma0 N)) = mk N (mapGL ℚ g⁻¹ • ∞) := rfl

lemma fromCoset_surjective : Function.Surjective (fromCoset N) := by
  rintro ⟨x⟩
  obtain ⟨g, hg⟩ := OnePoint.exists_mem_SL2 ℤ x
  exact ⟨(g⁻¹ : SL(2, ℤ)), by rw [fromCoset_mk, inv_inv, hg]; rfl⟩

instance instFinite [NeZero N] : Finite (CuspSpace N) :=
  Finite.of_surjective _ (fromCoset_surjective N)

instance instNonempty : Nonempty (CuspSpace N) := ⟨mk N ∞⟩

instance instSubsingletonOfOne : Subsingleton (CuspSpace 1) := by
  constructor
  rintro ⟨x⟩ ⟨y⟩
  obtain ⟨g, hg⟩ := OnePoint.exists_mem_SL2 ℤ x
  obtain ⟨h, hh⟩ := OnePoint.exists_mem_SL2 ℤ y
  show mk 1 x = mk 1 y
  have hmem : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 1 := fun γ => by
    rw [Gamma0_mem]; exact Subsingleton.elim _ _
  rw [← hg, ← hh]
  symm
  rw [show (mapGL ℚ h • (∞ : OnePoint ℚ)) = mapGL ℚ (h * g⁻¹) • (mapGL ℚ g • (∞ : OnePoint ℚ))
    by rw [← mul_smul, ← map_mul, inv_mul_cancel_right]]
  exact mk_smul (hmem _) _

def cuspDenomAux (x : OnePoint ℚ) : ℕ :=
  x.elim N fun q => Nat.gcd q.den N

@[simp] lemma cuspDenomAux_infty : cuspDenomAux N ∞ = N := rfl

@[simp] lemma cuspDenomAux_coe (q : ℚ) : cuspDenomAux N (q : OnePoint ℚ) = Nat.gcd q.den N :=
  rfl

variable {N}

lemma cuspDenomAux_ratPoint {a c : ℤ} (h : IsCoprime a c) :
    cuspDenomAux N (ratPoint a c) = Int.gcd c N := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Int.gcd]
  · rw [ratPoint_of_ne_zero _ hc, cuspDenomAux_coe]
    have hcop : Nat.Coprime a.natAbs c.natAbs := Int.isCoprime_iff_gcd_eq_one.mp h
    have hden : (((a : ℚ) / (c : ℚ)).den : ℤ) = (c.natAbs : ℤ) := by
      rcases lt_or_gt_of_ne hc with hneg | hpos
      · have : ((a : ℚ) / (c : ℚ)) = (((-a : ℤ) : ℚ) / ((-c : ℤ) : ℚ)) := by
          push_cast; rw [neg_div_neg_eq]
        rw [this, Rat.den_div_eq_of_coprime (by omega) (by simpa using hcop)]
        omega
      · rw [Rat.den_div_eq_of_coprime hpos hcop]
        omega
    have : ((a : ℚ) / (c : ℚ)).den = c.natAbs := by exact_mod_cast hden
    rw [this]
    rfl

lemma _root_.CongruenceSubgroup.Gamma0_mem_iff_dvd {N : ℕ} {γ : SL(2, ℤ)} :
    γ ∈ Gamma0 N ↔ (N : ℤ) ∣ γ 1 0 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma cuspDenomAux_dvd_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (x : OnePoint ℚ) :
    cuspDenomAux N x ∣ cuspDenomAux N (mapGL ℚ γ • x) := by
  obtain ⟨a, c, hac, rfl⟩ := exists_ratPoint_eq x
  have hac' : a ≠ 0 ∨ c ≠ 0 := hac.ne_zero_or_ne_zero
  rw [mapGL_smul_ratPoint γ hac', cuspDenomAux_ratPoint hac,
    cuspDenomAux_ratPoint (isCoprime_smul_pair γ hac)]

  have h1 : (Int.gcd c N : ℤ) ∣ γ 1 0 * a + γ 1 1 * c := by
    refine dvd_add (Dvd.dvd.mul_right ?_ a) (Dvd.dvd.mul_left (Int.gcd_dvd_left ..) _)
    exact (Int.gcd_dvd_right ..).trans (Gamma0_mem_iff_dvd.mp hγ)
  exact Int.dvd_gcd h1 (Int.gcd_dvd_right ..)

lemma cuspDenomAux_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (x : OnePoint ℚ) :
    cuspDenomAux N (mapGL ℚ γ • x) = cuspDenomAux N x := by
  refine Nat.dvd_antisymm ?_ (cuspDenomAux_dvd_smul hγ x)
  have := cuspDenomAux_dvd_smul (inv_mem hγ) (mapGL ℚ γ • x)
  rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at this

variable (N)

def cuspDenom : CuspSpace N → ℕ :=
  Quotient.lift (cuspDenomAux N) (by
    rintro x y ⟨⟨g, γ, hγ, rfl⟩, rfl⟩
    exact cuspDenomAux_smul hγ y)

@[simp] lemma cuspDenom_mk (x : OnePoint ℚ) : cuspDenom N (mk N x) = cuspDenomAux N x := rfl

variable {N}

lemma cuspDenom_mk_ratPoint {a c : ℤ} (h : IsCoprime a c) :
    cuspDenom N (mk N (ratPoint a c)) = Int.gcd c N :=
  cuspDenomAux_ratPoint h

@[simp] lemma cuspDenom_mk_infty : cuspDenom N (mk N ∞) = N := rfl

@[simp] lemma cuspDenom_mk_zero : cuspDenom N (mk N ((0 : ℚ) : OnePoint ℚ)) = 1 := by
  rw [← ratPoint_zero_one, cuspDenom_mk_ratPoint (isCoprime_zero_left.mpr isUnit_one)]
  simp [Int.gcd]

lemma cuspDenom_dvd (x : CuspSpace N) : cuspDenom N x ∣ N := by
  obtain ⟨y, rfl⟩ := mk_surjective N x
  obtain ⟨a, c, hac, rfl⟩ := exists_ratPoint_eq y
  rw [cuspDenom_mk_ratPoint hac]
  simpa using Int.gcd_dvd_natAbs_right c (N : ℤ)

lemma cuspDenom_pos [NeZero N] (x : CuspSpace N) : 0 < cuspDenom N x :=
  Nat.pos_of_dvd_of_pos (cuspDenom_dvd x) (Nat.pos_of_ne_zero (NeZero.ne N))

lemma cuspDenom_mk_ratPoint_one_dvd {e : ℕ} (he : e ∣ N) :
    cuspDenom N (mk N (ratPoint 1 e)) = e := by
  rw [cuspDenom_mk_ratPoint isCoprime_one_left, Int.gcd_natCast_natCast, Nat.gcd_eq_left he]

def NormalFormCriterion (N : ℕ) : Prop :=
  ∀ (a a' : ℤ) (e : ℕ), e ∣ N → IsCoprime a (e : ℤ) → IsCoprime a' (e : ℤ) →
    (mk N (ratPoint a e) = mk N (ratPoint a' e) ↔
      (a : ZMod (Nat.gcd e (N / e))) = (a' : ZMod (Nat.gcd e (N / e))))

def Classification (N : ℕ) : Prop :=
  Nonempty (CuspSpace N ≃ (d : N.divisors) × (ZMod (Nat.gcd d (N / (d : ℕ))))ˣ)

end CuspSpace

end

end ModularCurve

open Matrix Matrix.SpecialLinearGroup OnePoint CongruenceSubgroup

open scoped MatrixGroups

namespace ModularCurve

noncomputable section

theorem gcd_sq_eq_mul_gcd_div {N d : ℕ} (hd : d ∣ N) :
    Nat.gcd (d ^ 2) N = d * Nat.gcd d (N / d) := by
  conv_lhs => rw [pow_two, ← Nat.mul_div_cancel' hd]
  exact Nat.gcd_mul_left d d (N / d)

theorem gcd_sq_gcd_left (c N : ℕ) : Nat.gcd (Nat.gcd c N ^ 2) N = Nat.gcd (c ^ 2) N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.gcd_zero_right]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [Nat.gcd_zero_left, zero_pow two_ne_zero, Nat.gcd_zero_left,
      Nat.gcd_eq_right (dvd_pow_self N two_ne_zero)]

  set g : ℕ := Nat.gcd c N with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left N hc
  have hgc : g ∣ c := Nat.gcd_dvd_left c N
  have hgN : g ∣ N := Nat.gcd_dvd_right c N
  have hcop : Nat.Coprime (c / g) (N / g) := Nat.coprime_div_gcd_div_gcd hg0

  have hL : Nat.gcd (g ^ 2) N = g * Nat.gcd g (N / g) := gcd_sq_eq_mul_gcd_div hgN

  have hR : Nat.gcd (c ^ 2) N = g * Nat.gcd g (N / g) := by
    have h1 : c ^ 2 = g * (c / g * c) := by
      rw [← mul_assoc, Nat.mul_div_cancel' hgc, ← pow_two]
    have h2 : N = g * (N / g) := (Nat.mul_div_cancel' hgN).symm
    rw [h1]
    conv_lhs => rw [h2]
    rw [Nat.gcd_mul_left]
    congr 1
    rw [Nat.Coprime.gcd_mul_left_cancel c hcop]
    conv_lhs => rw [← Nat.div_mul_cancel hgc]
    rw [Nat.Coprime.gcd_mul_left_cancel g hcop]
  rw [hL, hR]

def cuspWidthOfDenom (N d : ℕ) : ℕ := N / Nat.gcd (d ^ 2) N

theorem gcd_mul_cuspWidthOfDenom (N d : ℕ) :
    Nat.gcd (d ^ 2) N * cuspWidthOfDenom N d = N :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

theorem cuspWidthOfDenom_dvd (N d : ℕ) : cuspWidthOfDenom N d ∣ N :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

theorem cuspWidthOfDenom_pos {N : ℕ} (hN : N ≠ 0) (d : ℕ) : 0 < cuspWidthOfDenom N d :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hN))

theorem cuspWidthOfDenom_eq_div_div {N d : ℕ} (hd : d ∣ N) :
    cuspWidthOfDenom N d = N / d / Nat.gcd d (N / d) := by
  unfold cuspWidthOfDenom
  rw [gcd_sq_eq_mul_gcd_div hd, Nat.div_div_eq_div_mul]

theorem cuspWidthOfDenom_gcd (N d : ℕ) :
    cuspWidthOfDenom N (Nat.gcd d N) = cuspWidthOfDenom N d := by
  unfold cuspWidthOfDenom
  rw [gcd_sq_gcd_left]

theorem cuspWidthOfDenom_self {N : ℕ} (hN : N ≠ 0) : cuspWidthOfDenom N N = 1 := by
  unfold cuspWidthOfDenom
  rw [Nat.gcd_eq_right (dvd_pow_self N two_ne_zero), Nat.div_self (Nat.pos_of_ne_zero hN)]

theorem cuspWidthOfDenom_one (N : ℕ) : cuspWidthOfDenom N 1 = N := by
  unfold cuspWidthOfDenom
  rw [one_pow, Nat.gcd_one_left, Nat.div_one]

namespace CuspSpace

variable {N : ℕ}

def cuspWidth (x : CuspSpace N) : ℕ := cuspWidthOfDenom N (cuspDenom N x)

theorem cuspWidth_mk_ratPoint {a c : ℤ} (h : IsCoprime a c) :
    cuspWidth (mk N (ratPoint a c)) = N / Nat.gcd (c.natAbs ^ 2) N := by
  have h1 : cuspDenom N (mk N (ratPoint a c)) = Nat.gcd c.natAbs N := by
    rw [cuspDenom_mk_ratPoint h]
    show Nat.gcd c.natAbs (N : ℤ).natAbs = _
    rw [Int.natAbs_natCast]
  show cuspWidthOfDenom N (cuspDenom N (mk N (ratPoint a c))) = _
  rw [h1]
  show N / Nat.gcd (Nat.gcd c.natAbs N ^ 2) N = _
  rw [gcd_sq_gcd_left]

theorem cuspWidth_mk_infty (hN : N ≠ 0) : cuspWidth (mk N ∞) = 1 := by
  show cuspWidthOfDenom N (cuspDenom N (mk N ∞)) = 1
  rw [cuspDenom_mk_infty]
  exact cuspWidthOfDenom_self hN

theorem cuspWidth_mk_zero : cuspWidth (mk N ((0 : ℚ) : OnePoint ℚ)) = N := by
  show cuspWidthOfDenom N (cuspDenom N (mk N ((0 : ℚ) : OnePoint ℚ))) = N
  rw [cuspDenom_mk_zero]
  exact cuspWidthOfDenom_one N

theorem cuspWidth_dvd (x : CuspSpace N) : cuspWidth x ∣ N := cuspWidthOfDenom_dvd _ _

theorem cuspWidth_pos (hN : N ≠ 0) (x : CuspSpace N) : 0 < cuspWidth x :=
  cuspWidthOfDenom_pos hN _

end CuspSpace

end

end ModularCurve
end

-- P2M/Sol/S_ModularCurve_CuspSpace_exists_normalForm.lean
section
namespace P2MW.S_ModularCurve_CuspSpace_exists_normalForm

set_option autoImplicit false

open Matrix Matrix.SpecialLinearGroup OnePoint CongruenceSubgroup
open scoped MatrixGroups
p2m_open "ModularCurve P2MW.S_ModularCurve_CuspSpace_exists_normalForm.ModularCurve ModularCurve.CuspSpace P2MW.S_ModularCurve_CuspSpace_exists_normalForm.ModularCurve.CuspSpace"

namespace ModularCurve
p2m_export "ModularCurve" "ratPoint exists_ratPoint_eq mapGL_smul_ratPoint isCoprime_smul_pair CuspSpace CuspSpace.mk CuspSpace.cuspDenom"
namespace CuspSpace
p2m_export "ModularCurve.CuspSpace" "mk mk_surjective mk_smul cuspDenom cuspDenom_mk_ratPoint"
p2m_open "ModularCurve.CuspSpace ModularCurve"

variable {N : ℕ}

lemma exists_dvd_sub_and_isCoprime {M : ℤ} (hM : M ≠ 0) {s₀ : ℤ} (hs₀ : IsCoprime s₀ M)
    {e : ℕ} (he : e ≠ 0) : ∃ s : ℤ, M ∣ s - s₀ ∧ IsCoprime s (e : ℤ) := by
  set m : ℕ := M.natAbs with hm
  have hm0 : m ≠ 0 := Int.natAbs_ne_zero.mpr hM
  have : NeZero (m * e) := ⟨by positivity⟩

  have hcop : IsCoprime s₀ ((m : ℕ) : ℤ) := by
    rwa [Int.isCoprime_iff_gcd_eq_one, hm, Int.gcd, Int.natAbs_natCast, ← Int.gcd,
      ← Int.isCoprime_iff_gcd_eq_one]
  have hunit : IsUnit ((s₀ : ZMod m)) :=
    .of_mul_eq_one _ (ZMod.coe_int_mul_inv_eq_one hcop)

  obtain ⟨S, hS⟩ := ZMod.unitsMap_surjective (n := m) (Nat.dvd_mul_right m e) hunit.unit
  refine ⟨((S : ZMod (m * e)).val : ℤ), ?_, ?_⟩
  ·
    have h1 : (((S : ZMod (m * e)).val : ℤ) : ZMod m) = ((s₀ : ZMod m)) := by
      have h2 : ZMod.castHom (Nat.dvd_mul_right m e) (ZMod m) (S : ZMod (m * e))
          = (s₀ : ZMod m) := by
        have := congrArg Units.val hS
        rwa [ZMod.unitsMap_def, Units.coe_map, IsUnit.unit_spec] at this
      rw [Int.cast_natCast, ZMod.natCast_val, ← ZMod.castHom_apply (h := Nat.dvd_mul_right m e)]
      exact h2
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    have h4 : (m : ℤ) ∣ ((S : ZMod (m * e)).val : ℤ) - s₀ := by
      simpa [neg_sub] using dvd_neg.mpr h1
    exact Int.natAbs_dvd.mp h4
  ·
    have h3 : Nat.Coprime (S : ZMod (m * e)).val (m * e) := ZMod.val_coe_unit_coprime S
    exact (Nat.isCoprime_iff_coprime.mpr h3).of_isCoprime_of_dvd_right
      (by exact_mod_cast dvd_mul_left e m)

lemma exists_row_smul_eq_gcd (hN : N ≠ 0) {a c : ℤ} (hac : IsCoprime a c) :
    ∃ r s : ℤ, (N : ℤ) ∣ r ∧ IsCoprime r s ∧ r * a + s * c = Int.gcd c N := by
  rcases eq_or_ne a 0 with rfl | ha
  ·
    have hc : IsUnit c := isCoprime_zero_left.mp hac
    refine ⟨0, c, dvd_zero _, isCoprime_zero_left.mpr hc, ?_⟩
    rcases Int.isUnit_iff.mp hc with rfl | rfl <;> simp

  set d : ℕ := Int.gcd c N with hd
  have hd0 : d ≠ 0 := by
    have : (N : ℤ) ≠ 0 := by exact_mod_cast hN
    exact (Int.gcd_pos_iff.mpr (Or.inr this)).ne'
  obtain ⟨c₁, hc₁⟩ : ((d : ℤ)) ∣ c := Int.gcd_dvd_left ..
  obtain ⟨n₁, hn₁⟩ : ((d : ℤ)) ∣ (N : ℤ) := Int.gcd_dvd_right ..
  have hn₁0 : n₁ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hn₁
    exact hN (by exact_mod_cast hn₁)

  have hcop1 : IsCoprime c₁ n₁ := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h5 : Int.gcd ((d : ℤ) * c₁) ((d : ℤ) * n₁) = d * Int.gcd c₁ n₁ := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    rw [← hc₁, ← hn₁, ← hd] at h5
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) (by rw [mul_one, ← h5])
  have hcop2 : IsCoprime c₁ a :=
    hac.symm.of_isCoprime_of_dvd_left ⟨(d : ℤ), by rw [hc₁]; ring⟩
  obtain ⟨u, v, huv⟩ := hcop1.mul_right hcop2

  have hMne : n₁ * a ≠ 0 := mul_ne_zero hn₁0 ha
  have huM : IsCoprime u (n₁ * a) := ⟨c₁, v, by linear_combination huv⟩
  obtain ⟨s, hsmod, hsd⟩ := exists_dvd_sub_and_isCoprime hMne huM hd0

  obtain ⟨t, ht⟩ : (n₁ * a) ∣ s * c₁ - 1 := by
    have h6 : s * c₁ - 1 = (s - u) * c₁ - v * (n₁ * a) := by linear_combination huv
    rw [h6]
    exact dvd_sub (hsmod.mul_right c₁) (dvd_mul_left _ _)
  have hsum : -((N : ℤ) * t) * a + s * c = (d : ℤ) := by
    have h7 : s * c - (d : ℤ) = (N : ℤ) * a * t := by
      calc s * c - (d : ℤ) = (d : ℤ) * (s * c₁ - 1) := by rw [hc₁]; ring
        _ = (d : ℤ) * (n₁ * a * t) := by rw [ht]
        _ = (N : ℤ) * a * t := by rw [hn₁]; ring
    linear_combination h7
  refine ⟨-((N : ℤ) * t), s, ⟨-t, by ring⟩, ?_, hsum⟩

  obtain ⟨p, q, hpq⟩ := hsd
  exact ⟨q * a, p + q * c, by linear_combination hpq + q * hsum⟩

end ModularCurve.CuspSpace

theorem solution {N : ℕ} (hN : N ≠ 0) (x : ModularCurve.CuspSpace N) :
    ∃ a : ℤ, IsCoprime a (ModularCurve.CuspSpace.cuspDenom N x : ℤ) ∧
      x = ModularCurve.CuspSpace.mk N (ModularCurve.ratPoint a (ModularCurve.CuspSpace.cuspDenom N x)) := by
  obtain ⟨y, rfl⟩ := mk_surjective N x
  obtain ⟨a, c, hac, rfl⟩ := exists_ratPoint_eq y
  obtain ⟨r, s, hNr, hrs, hsum⟩ := exists_row_smul_eq_gcd hN hac
  obtain ⟨γ, hγ10, hγ11⟩ := hrs.exists_SL2_row 1
  have hγmem : γ ∈ Gamma0 N := Gamma0_mem_iff_dvd.mpr (by rw [hγ10]; exact hNr)
  have hkey : mapGL ℚ γ • ratPoint a c
      = ratPoint (γ 0 0 * a + γ 0 1 * c) (Int.gcd c N) := by
    rw [mapGL_smul_ratPoint γ hac.ne_zero_or_ne_zero, hγ10, hγ11, hsum]
  refine ⟨γ 0 0 * a + γ 0 1 * c, ?_, ?_⟩
  · rw [cuspDenom_mk_ratPoint hac]
    have h8 := isCoprime_smul_pair γ hac
    rwa [hγ10, hγ11, hsum] at h8
  · rw [cuspDenom_mk_ratPoint hac, ← hkey, mk_smul hγmem]
end P2MW.S_ModularCurve_CuspSpace_exists_normalForm
end

-- Theorems/Thm_ModularCurve_CuspSpace_exists_normalForm.lean
section
open OnePoint
theorem ModularCurve.CuspSpace.exists_normalForm {N : ℕ} (hN : N ≠ 0) (x : ModularCurve.CuspSpace N) :
    ∃ a : ℤ, IsCoprime a (ModularCurve.CuspSpace.cuspDenom N x : ℤ) ∧
      x = ModularCurve.CuspSpace.mk N (ModularCurve.ratPoint a (ModularCurve.CuspSpace.cuspDenom N x)) := by level50_revert_exact @_root_.P2MW.S_ModularCurve_CuspSpace_exists_normalForm.solution
end

-- P2M/Sol/S_ModularCurve_ratPoint_eq_ratPoint_iff_of_isCoprime.lean
section
namespace P2MW.S_ModularCurve_ratPoint_eq_ratPoint_iff_of_isCoprime

set_option autoImplicit false

open Matrix Matrix.SpecialLinearGroup OnePoint CongruenceSubgroup
open scoped MatrixGroups
open ModularCurve ModularCurve.CuspSpace

theorem solution {a c a' c' : ℤ} (h : IsCoprime a c)
    (h' : IsCoprime a' c') :
    ModularCurve.ratPoint a c = ModularCurve.ratPoint a' c' ↔ (a = a' ∧ c = c') ∨ (a = -a' ∧ c = -c') := by
  constructor
  · intro heq
    rcases eq_or_ne c 0 with rfl | hc
    ·
      have hc' : c' = 0 := by
        rw [ratPoint_zero_right] at heq
        exact ratPoint_eq_infty_iff.mp heq.symm
      subst hc'
      have hu : IsUnit a := isCoprime_zero_right.mp h
      have hu' : IsUnit a' := isCoprime_zero_right.mp h'
      rcases Int.isUnit_iff.mp hu with rfl | rfl <;>
          rcases Int.isUnit_iff.mp hu' with rfl | rfl <;>
        norm_num
    ·
      have hc' : c' ≠ 0 := by
        intro h0
        rw [h0, ratPoint_zero_right, ratPoint_eq_infty_iff] at heq
        exact hc heq
      have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
      have hcQ' : (c' : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc'
      rw [ratPoint_of_ne_zero _ hc, ratPoint_of_ne_zero _ hc', OnePoint.coe_eq_coe,
        div_eq_div_iff hcQ hcQ'] at heq
      have hZ : a * c' = a' * c := by exact_mod_cast heq

      have h1 : c ∣ c' := h.symm.dvd_of_dvd_mul_left ⟨a', by linear_combination hZ⟩
      have h2 : c' ∣ c := h'.symm.dvd_of_dvd_mul_left ⟨a, by linear_combination - hZ⟩
      obtain ⟨u, hu⟩ := h1
      obtain ⟨v, hv⟩ := h2
      have huv : u * v = 1 := by
        have h3 : c * (u * v) = c * 1 := by
          rw [mul_one, ← mul_assoc, ← hu, ← hv]
        exact mul_left_cancel₀ hc h3
      rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one v huv) with hu1 | hu1
      ·
        rw [hu1, mul_one] at hu
        rw [hu] at hZ
        exact Or.inl ⟨mul_right_cancel₀ hc hZ, hu.symm⟩
      ·
        rw [hu1, mul_neg_one] at hu
        have hc2 : c = -c' := by rw [hu]; ring
        have h4 : a * c' = -a' * c' := by
          rw [hc2] at hZ
          linear_combination hZ
        exact Or.inr ⟨mul_right_cancel₀ hc' h4, hc2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact ratPoint_neg_neg a' c'

namespace CuspSpace
end CuspSpace
end P2MW.S_ModularCurve_ratPoint_eq_ratPoint_iff_of_isCoprime
end

-- Theorems/Thm_ModularCurve_ratPoint_eq_ratPoint_iff_of_isCoprime.lean
section
open OnePoint
theorem ModularCurve.ratPoint_eq_ratPoint_iff_of_isCoprime {a c a' c' : ℤ} (h : IsCoprime a c)
    (h' : IsCoprime a' c') :
    ModularCurve.ratPoint a c = ModularCurve.ratPoint a' c' ↔ (a = a' ∧ c = c') ∨ (a = -a' ∧ c = -c') := by level50_revert_exact @_root_.P2MW.S_ModularCurve_ratPoint_eq_ratPoint_iff_of_isCoprime.solution
end

-- P2M/Sol/S_ModularCurve_CuspSpace_normalFormCriterion.lean
section
namespace P2MW.S_ModularCurve_CuspSpace_normalFormCriterion

set_option autoImplicit false

open Matrix Matrix.SpecialLinearGroup OnePoint CongruenceSubgroup
open scoped MatrixGroups
p2m_open "ModularCurve P2MW.S_ModularCurve_CuspSpace_normalFormCriterion.ModularCurve ModularCurve.CuspSpace P2MW.S_ModularCurve_CuspSpace_normalFormCriterion.ModularCurve.CuspSpace"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "ratPoint mapGL_smul_ratPoint isCoprime_smul_pair CuspSpace CuspSpace.NormalFormCriterion ratPoint_eq_ratPoint_iff_of_isCoprime"
namespace CuspSpace
p2m_export "ModularCurve.CuspSpace" "mk mk_eq_mk_iff mk_smul NormalFormCriterion"
p2m_open "ModularCurve.CuspSpace ModularCurve"

variable {N : ℕ}

lemma dvd_sub_of_smul_eq {e : ℕ} (hN : N ≠ 0) (he : e ∣ N) {A A' ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (h0 : γ 0 0 * A + γ 0 1 * (e : ℤ) = ε * A')
    (h1 : γ 1 0 * A + γ 1 1 * (e : ℤ) = ε * (e : ℤ)) :
    ((Nat.gcd e (N / e) : ℕ) : ℤ) ∣ A' - A := by
  have he0 : e ≠ 0 := by rintro rfl; exact hN (Nat.eq_zero_of_zero_dvd he)
  have he0' : (e : ℤ) ≠ 0 := by exact_mod_cast he0
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num

  have hN10 : (N : ℤ) ∣ γ 1 0 := Gamma0_mem_iff_dvd.mp hγ
  obtain ⟨r₁, hr₁⟩ : (e : ℤ) ∣ γ 1 0 := dvd_trans (by exact_mod_cast he) hN10

  have hem : (e : ℤ) * ((N / e : ℕ) : ℤ) = (N : ℤ) := by exact_mod_cast Nat.mul_div_cancel' he
  have hr₂ : ((N / e : ℕ) : ℤ) ∣ r₁ := by
    have h := hN10
    rw [hr₁, ← hem] at h
    exact (mul_dvd_mul_iff_left he0').mp h

  have hs : γ 1 1 = ε - r₁ * A := by
    have h2 : (e : ℤ) * γ 1 1 = (e : ℤ) * (ε - r₁ * A) := by
      have h := h1
      rw [hr₁] at h
      linear_combination h
    exact mul_left_cancel₀ he0' h2

  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.property
    rwa [Matrix.det_fin_two] at h

  obtain ⟨k, hk⟩ : ((Nat.gcd e (N / e) : ℕ) : ℤ) ∣ r₁ :=
    dvd_trans (by exact_mod_cast Nat.gcd_dvd_right e (N / e)) hr₂
  obtain ⟨l, hl⟩ : ((Nat.gcd e (N / e) : ℕ) : ℤ) ∣ (e : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_left e (N / e)
  refine ⟨ε * A' * A * k + ε * γ 0 1 * l, ?_⟩
  linear_combination (A * r₁ - ε) * h0 + A * hdet + A * γ 0 1 * hr₁ - A * γ 0 0 * hs
    - A' * hε2 + ε * A' * A * hk + ε * γ 0 1 * hl

lemma exists_smul_ratPoint_eq {e : ℕ} (he0 : (e : ℤ) ≠ 0) (a a' q r₁ : ℤ)
    (hq : q * (e : ℤ) = a' - a - r₁ * (a * a')) :
    ∃ γ : SL(2, ℤ), γ 1 0 = (e : ℤ) * r₁ ∧
      mapGL ℚ γ • ratPoint a (e : ℤ) = ratPoint a' (e : ℤ) := by
  obtain ⟨γ, h00, h01, h10, h11⟩ :
      ∃ γ : SL(2, ℤ), γ 0 0 = 1 + r₁ * a' ∧ γ 0 1 = q ∧ γ 1 0 = (e : ℤ) * r₁ ∧
        γ 1 1 = 1 - r₁ * a :=
    ⟨⟨!![1 + r₁ * a', q; (e : ℤ) * r₁, 1 - r₁ * a], by
      rw [Matrix.det_fin_two_of]
      linear_combination (-r₁) * hq⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨γ, h10, ?_⟩
  rw [mapGL_smul_ratPoint (a := a) (c := (e : ℤ)) γ (Or.inr he0), h00, h01, h10, h11,
    show (1 + r₁ * a') * a + q * (e : ℤ) = a' by linear_combination hq,
    show (e : ℤ) * r₁ * a + (1 - r₁ * a) * (e : ℤ) = (e : ℤ) by ring]

end ModularCurve.CuspSpace

end

theorem solution {N : ℕ} (hN : N ≠ 0) :
    ModularCurve.CuspSpace.NormalFormCriterion N := by
  intro a a' e he ha ha'
  have he0 : e ≠ 0 := by rintro rfl; exact hN (Nat.eq_zero_of_zero_dvd he)
  have he0' : (e : ℤ) ≠ 0 := by exact_mod_cast he0
  constructor
  ·
    intro h
    rw [mk_eq_mk_iff] at h
    obtain ⟨γ, hγ, hsmul⟩ := h
    rw [mapGL_smul_ratPoint (a := a') (c := (e : ℤ)) γ (Or.inr he0')] at hsmul
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    rcases (ratPoint_eq_ratPoint_iff_of_isCoprime (isCoprime_smul_pair γ ha') ha).mp hsmul with
      ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact dvd_sub_comm.mp (dvd_sub_of_smul_eq (A := a') (A' := a) (ε := 1) hN he
        (Or.inl rfl) hγ (by linear_combination h0) (by linear_combination h1))
    · exact dvd_sub_comm.mp (dvd_sub_of_smul_eq (A := a') (A' := a) (ε := -1) hN he
        (Or.inr rfl) hγ (by linear_combination h0) (by linear_combination h1))
  ·
    intro h
    obtain ⟨w, hw⟩ : ((Nat.gcd e (N / e) : ℕ) : ℤ) ∣ a' - a :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub a a' _).mp h
    obtain ⟨b, c, hbc⟩ := ha.mul_left ha'
    have hgab := Nat.gcd_eq_gcd_ab e (N / e)
    have hem : (e : ℤ) * ((N / e : ℕ) : ℤ) = (N : ℤ) := by exact_mod_cast Nat.mul_div_cancel' he

    have hq : (((Nat.gcd e (N / e) : ℕ) : ℤ) * w * c + Nat.gcdA e (N / e) * w * b * (a * a'))
          * (e : ℤ)
        = a' - a - ((N / e : ℕ) : ℤ) * (Nat.gcdB e (N / e) * w * b) * (a * a') := by
      linear_combination (((Nat.gcd e (N / e) : ℕ) : ℤ) * w) * hbc
        - w * b * (a * a') * hgab - hw
    obtain ⟨γ, hγ10, hγsmul⟩ := exists_smul_ratPoint_eq he0' a a'
      (((Nat.gcd e (N / e) : ℕ) : ℤ) * w * c + Nat.gcdA e (N / e) * w * b * (a * a'))
      (((N / e : ℕ) : ℤ) * (Nat.gcdB e (N / e) * w * b)) hq
    have hγmem : γ ∈ Gamma0 N := by
      refine Gamma0_mem_iff_dvd.mpr ?_
      rw [hγ10]
      exact ⟨Nat.gcdB e (N / e) * w * b, by rw [← hem]; ring⟩
    calc mk N (ratPoint a (e : ℤ))
        = mk N (mapGL ℚ γ • ratPoint a (e : ℤ)) := (mk_smul hγmem _).symm
      _ = mk N (ratPoint a' (e : ℤ)) := by rw [hγsmul]
end P2MW.S_ModularCurve_CuspSpace_normalFormCriterion
end

-- Theorems/Thm_ModularCurve_CuspSpace_normalFormCriterion.lean
section
open OnePoint
theorem ModularCurve.CuspSpace.normalFormCriterion {N : ℕ} (hN : N ≠ 0) :
    ModularCurve.CuspSpace.NormalFormCriterion N := by level50_revert_exact @_root_.P2MW.S_ModularCurve_CuspSpace_normalFormCriterion.solution
end

-- P2M/Sol/S_ModularCurve_CuspSpace_classification.lean
section
namespace P2MW.S_ModularCurve_CuspSpace_classification

set_option autoImplicit false

open Matrix Matrix.SpecialLinearGroup OnePoint CongruenceSubgroup
open scoped MatrixGroups
p2m_open "ModularCurve P2MW.S_ModularCurve_CuspSpace_classification.ModularCurve ModularCurve.CuspSpace P2MW.S_ModularCurve_CuspSpace_classification.ModularCurve.CuspSpace"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "ratPoint CuspSpace CuspSpace.Classification CuspSpace.exists_normalForm CuspSpace.normalFormCriterion"
namespace CuspSpace
p2m_export "ModularCurve.CuspSpace" "mk cuspDenom cuspDenom_mk_ratPoint cuspDenom_dvd NormalFormCriterion Classification exists_normalForm normalFormCriterion"
p2m_open "ModularCurve.CuspSpace ModularCurve"

variable {N : ℕ}

lemma exists_dvd_sub_and_isCoprime {M : ℤ} (hM : M ≠ 0) {s₀ : ℤ} (hs₀ : IsCoprime s₀ M)
    {e : ℕ} (he : e ≠ 0) : ∃ s : ℤ, M ∣ s - s₀ ∧ IsCoprime s (e : ℤ) := by
  set m : ℕ := M.natAbs with hm
  have hm0 : m ≠ 0 := Int.natAbs_ne_zero.mpr hM
  have : NeZero (m * e) := ⟨by positivity⟩

  have hcop : IsCoprime s₀ ((m : ℕ) : ℤ) := by
    rwa [Int.isCoprime_iff_gcd_eq_one, hm, Int.gcd, Int.natAbs_natCast, ← Int.gcd,
      ← Int.isCoprime_iff_gcd_eq_one]
  have hunit : IsUnit ((s₀ : ZMod m)) :=
    .of_mul_eq_one _ (ZMod.coe_int_mul_inv_eq_one hcop)

  obtain ⟨S, hS⟩ := ZMod.unitsMap_surjective (n := m) (Nat.dvd_mul_right m e) hunit.unit
  refine ⟨((S : ZMod (m * e)).val : ℤ), ?_, ?_⟩
  ·
    have h1 : (((S : ZMod (m * e)).val : ℤ) : ZMod m) = ((s₀ : ZMod m)) := by
      have h2 : ZMod.castHom (Nat.dvd_mul_right m e) (ZMod m) (S : ZMod (m * e))
          = (s₀ : ZMod m) := by
        have := congrArg Units.val hS
        rwa [ZMod.unitsMap_def, Units.coe_map, IsUnit.unit_spec] at this
      rw [Int.cast_natCast, ZMod.natCast_val, ← ZMod.castHom_apply (h := Nat.dvd_mul_right m e)]
      exact h2
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    have h4 : (m : ℤ) ∣ ((S : ZMod (m * e)).val : ℤ) - s₀ := by
      simpa [neg_sub] using dvd_neg.mpr h1
    exact Int.natAbs_dvd.mp h4
  ·
    have h3 : Nat.Coprime (S : ZMod (m * e)).val (m * e) := ZMod.val_coe_unit_coprime S
    exact (Nat.isCoprime_iff_coprime.mpr h3).of_isCoprime_of_dvd_right
      (by exact_mod_cast dvd_mul_left e m)

noncomputable def normalNumerator (hN : N ≠ 0) (x : CuspSpace N) : ℤ :=
  (ModularCurve.CuspSpace.exists_normalForm hN x).choose

lemma isCoprime_normalNumerator (hN : N ≠ 0) (x : CuspSpace N) :
    IsCoprime (normalNumerator hN x) (cuspDenom N x : ℤ) :=
  (ModularCurve.CuspSpace.exists_normalForm hN x).choose_spec.1

lemma mk_ratPoint_normalNumerator (hN : N ≠ 0) (x : CuspSpace N) :
    x = mk N (ratPoint (normalNumerator hN x) (cuspDenom N x)) :=
  (ModularCurve.CuspSpace.exists_normalForm hN x).choose_spec.2

lemma isUnit_intCast_of_isCoprime {d : ℕ} {a : ℤ} (ha : IsCoprime a (d : ℤ)) :
    IsUnit ((a : ZMod (Nat.gcd d (N / d)))) := by
  have hga : IsCoprime a ((Nat.gcd d (N / d) : ℕ) : ℤ) :=
    ha.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left d (N / d)))
  exact .of_mul_eq_one _ (ZMod.coe_int_mul_inv_eq_one hga)

lemma exists_intCast_eq_unit {d : ℕ} (hd0 : d ≠ 0)
    (u : (ZMod (Nat.gcd d (N / d)))ˣ) :
    ∃ s : ℤ, IsCoprime s (d : ℤ) ∧
      ((s : ZMod (Nat.gcd d (N / d)))) = (u : ZMod (Nat.gcd d (N / d))) := by
  have hg0 : Nat.gcd d (N / d) ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hd0)).ne'
  have : NeZero (Nat.gcd d (N / d)) := ⟨hg0⟩

  have hval : Nat.Coprime ((u : ZMod (Nat.gcd d (N / d)))).val (Nat.gcd d (N / d)) :=
    ZMod.val_coe_unit_coprime u
  have hvalZ : IsCoprime (((u : ZMod (Nat.gcd d (N / d)))).val : ℤ)
      ((Nat.gcd d (N / d) : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hval

  obtain ⟨s, hs_mod, hs_cop⟩ :=
    exists_dvd_sub_and_isCoprime (M := ((Nat.gcd d (N / d) : ℕ) : ℤ))
      (by exact_mod_cast hg0) hvalZ hd0
  refine ⟨s, hs_cop, ?_⟩

  have h1 : ((((u : ZMod (Nat.gcd d (N / d)))).val : ℤ) : ZMod (Nat.gcd d (N / d)))
      = (s : ZMod (Nat.gcd d (N / d))) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hs_mod
  rw [← h1]
  push_cast
  simp [ZMod.natCast_val, ZMod.cast_id]

noncomputable def fiberToUnits (hN : N ≠ 0) {d : ℕ}
    (x : {x : CuspSpace N // cuspDenom N x = d}) : (ZMod (Nat.gcd d (N / d)))ˣ :=
  (isUnit_intCast_of_isCoprime (x.2 ▸ isCoprime_normalNumerator hN x.1)).unit

@[scoped simp] lemma val_fiberToUnits (hN : N ≠ 0) {d : ℕ}
    (x : {x : CuspSpace N // cuspDenom N x = d}) :
    (fiberToUnits hN x : ZMod (Nat.gcd d (N / d)))
      = ((normalNumerator hN x.1 : ℤ) : ZMod (Nat.gcd d (N / d))) :=
  IsUnit.unit_spec _

lemma eq_mk_ratPoint_normalNumerator (hN : N ≠ 0) {d : ℕ}
    (x : {x : CuspSpace N // cuspDenom N x = d}) :
    x.1 = mk N (ratPoint (normalNumerator hN x.1) d) := by
  conv_lhs => rw [mk_ratPoint_normalNumerator hN x.1]
  rw [x.2]

lemma fiberToUnits_injective (hN : N ≠ 0) (hcrit : NormalFormCriterion N) {d : ℕ}
    (hd : d ∣ N) : Function.Injective (fiberToUnits (N := N) hN (d := d)) := by
  intro x y hxy
  have hx := x.2 ▸ isCoprime_normalNumerator hN x.1
  have hy := y.2 ▸ isCoprime_normalNumerator hN y.1
  have hval : ((normalNumerator hN x.1 : ℤ) : ZMod (Nat.gcd d (N / d)))
      = ((normalNumerator hN y.1 : ℤ) : ZMod (Nat.gcd d (N / d))) := by
    rw [← val_fiberToUnits hN x, ← val_fiberToUnits hN y, hxy]
  refine Subtype.ext ?_
  rw [eq_mk_ratPoint_normalNumerator hN x, eq_mk_ratPoint_normalNumerator hN y]
  exact (hcrit _ _ d hd hx hy).mpr hval

lemma fiberToUnits_surjective (hN : N ≠ 0) (hcrit : NormalFormCriterion N) {d : ℕ}
    (hd : d ∣ N) : Function.Surjective (fiberToUnits (N := N) hN (d := d)) := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hN (Nat.eq_zero_of_zero_dvd hd)
  intro u
  obtain ⟨s, hs_cop, hs_val⟩ := exists_intCast_eq_unit hd0 u

  have hyd : cuspDenom N (mk N (ratPoint s d)) = d := by
    rw [cuspDenom_mk_ratPoint hs_cop, Int.gcd_natCast_natCast, Nat.gcd_eq_left hd]
  refine ⟨⟨mk N (ratPoint s d), hyd⟩, ?_⟩

  refine Units.ext ?_
  rw [val_fiberToUnits]
  have ha : IsCoprime (normalNumerator hN (mk N (ratPoint s d))) ((d : ℕ) : ℤ) := by
    have h := isCoprime_normalNumerator hN (mk N (ratPoint s d))
    rwa [hyd] at h
  have hya : mk N (ratPoint (normalNumerator hN (mk N (ratPoint s d))) d)
      = mk N (ratPoint s d) :=
    (eq_mk_ratPoint_normalNumerator hN (⟨mk N (ratPoint s d), hyd⟩ :
      {x : CuspSpace N // cuspDenom N x = d})).symm
  rw [(hcrit _ _ d hd ha hs_cop).mp hya, hs_val]

noncomputable def fiberEquivUnits (hN : N ≠ 0) (hcrit : NormalFormCriterion N) {d : ℕ}
    (hd : d ∣ N) : {x : CuspSpace N // cuspDenom N x = d} ≃ (ZMod (Nat.gcd d (N / d)))ˣ :=
  Equiv.ofBijective _
    ⟨fiberToUnits_injective hN hcrit hd, fiberToUnits_surjective hN hcrit hd⟩

variable (N) in

noncomputable def cuspDenomDvd (hN : N ≠ 0) (x : CuspSpace N) : N.divisors :=
  ⟨cuspDenom N x, Nat.mem_divisors.mpr ⟨cuspDenom_dvd x, hN⟩⟩

@[scoped simp] lemma cuspDenomDvd_coe (hN : N ≠ 0) (x : CuspSpace N) :
    (cuspDenomDvd N hN x : ℕ) = cuspDenom N x := rfl

theorem classification_of_normalFormCriterion (hN : N ≠ 0)
    (hcrit : NormalFormCriterion N) : Classification N := by
  refine ⟨(Equiv.sigmaFiberEquiv (cuspDenomDvd N hN)).symm.trans
    (Equiv.sigmaCongrRight fun d => ?_)⟩
  refine (Equiv.subtypeEquivRight fun x => ?_).trans
    (fiberEquivUnits hN hcrit (Nat.mem_divisors.mp d.2).1)
  rw [Subtype.ext_iff, cuspDenomDvd_coe]

end ModularCurve.CuspSpace
p2m_reactivate "P2MW.S_ModularCurve_CuspSpace_classification.ModularCurve P2MW.S_ModularCurve_CuspSpace_classification.ModularCurve.CuspSpace"
p2m_reactivate "P2MW.S_ModularCurve_CuspSpace_classification.ModularCurve"

end
p2m_reactivate "P2MW.S_ModularCurve_CuspSpace_classification.ModularCurve P2MW.S_ModularCurve_CuspSpace_classification.ModularCurve.CuspSpace"

theorem solution {N : ℕ} (hN : N ≠ 0) :
    ModularCurve.CuspSpace.Classification N :=
  ModularCurve.CuspSpace.classification_of_normalFormCriterion hN (ModularCurve.CuspSpace.normalFormCriterion hN)
end P2MW.S_ModularCurve_CuspSpace_classification
end

-- Theorems/Thm_ModularCurve_CuspSpace_classification.lean
section
open OnePoint
theorem ModularCurve.CuspSpace.classification {N : ℕ} (hN : N ≠ 0) :
    ModularCurve.CuspSpace.Classification N := by level50_revert_exact @_root_.P2MW.S_ModularCurve_CuspSpace_classification.solution
end

-- P2M/Sol/S_ModularCurve_CuspSpace_card_cuspSpace_eq_cuspCount.lean
section
namespace P2MW.S_ModularCurve_CuspSpace_card_cuspSpace_eq_cuspCount

set_option autoImplicit false

open Matrix Matrix.SpecialLinearGroup OnePoint CongruenceSubgroup
open scoped MatrixGroups
p2m_open "ModularCurve P2MW.S_ModularCurve_CuspSpace_card_cuspSpace_eq_cuspCount.ModularCurve ModularCurve.CuspSpace P2MW.S_ModularCurve_CuspSpace_card_cuspSpace_eq_cuspCount.ModularCurve.CuspSpace"

namespace ModularCurve
p2m_export "ModularCurve" "CuspSpace cuspCount CuspSpace.classification"
namespace CuspSpace
p2m_export "ModularCurve.CuspSpace" "Classification classification"
p2m_open "ModularCurve.CuspSpace ModularCurve"

open Finset

variable {N : ℕ}

theorem card_sigma_units :
    Nat.card ((d : N.divisors) × (ZMod (Nat.gcd d (N / (d : ℕ))))ˣ) = cuspCount N := by
  have hgcd : ∀ d : N.divisors, NeZero (Nat.gcd (d : ℕ) (N / (d : ℕ))) := by
    rintro ⟨d, hd⟩
    rw [Nat.mem_divisors] at hd
    exact ⟨(Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero
      (fun h => hd.2 (Nat.eq_zero_of_zero_dvd (h ▸ hd.1))))).ne'⟩
  rw [Nat.card_sigma]
  simp only [cuspCount]
  rw [← Finset.sum_attach N.divisors fun d => Nat.totient (Nat.gcd d (N / d)),
    ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun d _ => ?_
  have := hgcd d
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

theorem card_eq_cuspCount_of_classification (hcl : Classification N) :
    Nat.card (CuspSpace N) = cuspCount N := by
  obtain ⟨e⟩ := hcl
  rw [Nat.card_congr e, card_sigma_units]

end ModularCurve.CuspSpace

theorem solution {N : ℕ} (hN : N ≠ 0) :
    Nat.card (ModularCurve.CuspSpace N) = ModularCurve.cuspCount N :=
  ModularCurve.CuspSpace.card_eq_cuspCount_of_classification (ModularCurve.CuspSpace.classification hN)
end P2MW.S_ModularCurve_CuspSpace_card_cuspSpace_eq_cuspCount
end

-- Theorems/Thm_ModularCurve_CuspSpace_card_cuspSpace_eq_cuspCount.lean
section
open OnePoint
theorem ModularCurve.CuspSpace.card_cuspSpace_eq_cuspCount {N : ℕ} (hN : N ≠ 0) :
    Nat.card (ModularCurve.CuspSpace N) = ModularCurve.cuspCount N := by level50_revert_exact @_root_.P2MW.S_ModularCurve_CuspSpace_card_cuspSpace_eq_cuspCount.solution
end

-- P2M/Sol/S_ModularCurve_natCard_orbitRelQuotient_zpowers_T_gamma0_eq_cuspCount.lean
section
namespace P2MW.S_ModularCurve_natCard_orbitRelQuotient_zpowers_T_gamma0_eq_cuspCount

set_option autoImplicit false

open OnePoint
open scoped MatrixGroups

namespace BassSerreCuspCount

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularCurve ModularCurve.CuspSpace MulAction

theorem eq_T_zpow_or_neg (δ : SL(2, ℤ)) (h : δ 1 0 = 0) :
    ∃ n : ℤ, δ = ModularGroup.T ^ n ∨ δ = -(ModularGroup.T ^ n) := by
  have hdet : δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0 = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe δ
    rwa [Matrix.det_fin_two] at this
  rw [h, mul_zero, sub_zero] at hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · refine ⟨δ 0 1, Or.inl ?_⟩
    ext i j
    rw [ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [ha, hd, h]
  · refine ⟨-(δ 0 1), Or.inr ?_⟩
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [ha, hd, h]

theorem mapGL_T_zpow_smul_infty (n : ℤ) :
    mapGL ℚ (ModularGroup.T ^ n) • (∞ : OnePoint ℚ) = ∞ := by
  rw [mapGL_smul_infty, ratPoint_eq_infty_iff]
  show (↑(ModularGroup.T ^ n) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
  rw [ModularGroup.coe_T_zpow]
  simp

variable (N : ℕ)

theorem neg_one_mem_Gamma0 : (-1 : SL(2, ℤ)) ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp

theorem fromCoset_T_zpow_smul (n : ℤ) (x : SL(2, ℤ) ⧸ Gamma0 N) :
    fromCoset N (ModularGroup.T ^ n • x) = fromCoset N x := by
  induction x using QuotientGroup.induction_on with | H g =>
  show fromCoset N ((ModularGroup.T ^ n * g : SL(2, ℤ)) : SL(2, ℤ) ⧸ Gamma0 N) = _
  rw [fromCoset_mk, fromCoset_mk, _root_.mul_inv_rev, map_mul, mul_smul, ← _root_.zpow_neg,
    mapGL_T_zpow_smul_infty]

noncomputable def toCuspSpace :
    orbitRel.Quotient (Subgroup.zpowers ModularGroup.T) (SL(2, ℤ) ⧸ Gamma0 N) → CuspSpace N :=
  Quotient.lift (fromCoset N) fun x y hxy => by
    obtain ⟨⟨_, n, rfl⟩, rfl⟩ := hxy
    exact fromCoset_T_zpow_smul N n y

theorem toCuspSpace_mk (x : SL(2, ℤ) ⧸ Gamma0 N) :
    toCuspSpace N (Quotient.mk _ x) = fromCoset N x := rfl

theorem toCuspSpace_surjective : Function.Surjective (toCuspSpace N) := by
  intro c
  obtain ⟨x, rfl⟩ := fromCoset_surjective N c
  exact ⟨Quotient.mk _ x, rfl⟩

theorem toCuspSpace_injective : Function.Injective (toCuspSpace N) := by
  intro c c' h
  induction c using Quotient.inductionOn with | h x =>
  induction c' using Quotient.inductionOn with | h y =>
  induction x using QuotientGroup.induction_on with | H g =>
  induction y using QuotientGroup.induction_on with | H g' =>
  change fromCoset N (g : SL(2, ℤ) ⧸ Gamma0 N) = fromCoset N (g' : SL(2, ℤ) ⧸ Gamma0 N) at h
  rw [fromCoset_mk, fromCoset_mk, mk_eq_mk_iff] at h
  obtain ⟨γ, hγ, hγeq⟩ := h

  have hfix : mapGL ℚ (g * γ * g'⁻¹) • (∞ : OnePoint ℚ) = ∞ := by
    rw [map_mul, map_mul, mul_smul, mul_smul, hγeq, ← mul_smul, ← map_mul, mul_inv_cancel,
      map_one, one_smul]
  have h10 : (g * γ * g'⁻¹) 1 0 = 0 := by
    rw [mapGL_smul_infty, ratPoint_eq_infty_iff] at hfix
    exact hfix
  obtain ⟨n, hn⟩ := eq_T_zpow_or_neg (g * γ * g'⁻¹) h10
  apply Quotient.sound
  refine ⟨⟨ModularGroup.T ^ n, n, rfl⟩, ?_⟩
  show ((ModularGroup.T ^ n * g' : SL(2, ℤ)) : SL(2, ℤ) ⧸ Gamma0 N) = (g : SL(2, ℤ) ⧸ Gamma0 N)
  have hg : (g : SL(2, ℤ) ⧸ Gamma0 N) = ((g * γ : SL(2, ℤ)) : SL(2, ℤ) ⧸ Gamma0 N) := by
    rw [QuotientGroup.eq, inv_mul_cancel_left]
    exact hγ
  rw [hg, QuotientGroup.eq]
  rcases hn with hn | hn
  · have : g * γ = ModularGroup.T ^ n * g' := by rw [← hn, inv_mul_cancel_right]
    rw [this, inv_mul_cancel]
    exact one_mem _
  · have : g * γ = -(ModularGroup.T ^ n) * g' := by rw [← hn, inv_mul_cancel_right]
    rw [this, neg_mul, mul_neg, inv_mul_cancel]
    exact neg_one_mem_Gamma0 N

noncomputable def orbitEquivCuspSpace :
    orbitRel.Quotient (Subgroup.zpowers ModularGroup.T) (SL(2, ℤ) ⧸ Gamma0 N) ≃ CuspSpace N :=
  Equiv.ofBijective (toCuspSpace N) ⟨toCuspSpace_injective N, toCuspSpace_surjective N⟩

end BassSerreCuspCount

theorem solution (N : ℕ) [NeZero N] :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers ModularGroup.T)
        (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ CongruenceSubgroup.Gamma0 N))
      = ModularCurve.cuspCount N := by
  rw [Nat.card_congr (BassSerreCuspCount.orbitEquivCuspSpace N)]
  exact ModularCurve.CuspSpace.card_cuspSpace_eq_cuspCount (NeZero.ne N)

#print axioms solution
end P2MW.S_ModularCurve_natCard_orbitRelQuotient_zpowers_T_gamma0_eq_cuspCount
end

-- Theorems/Thm_ModularCurve_natCard_orbitRelQuotient_zpowers_T_gamma0_eq_cuspCount.lean
section
set_option autoImplicit false
theorem ModularCurve.natCard_orbitRelQuotient_zpowers_T_gamma0_eq_cuspCount (N : ℕ) [NeZero N] :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers ModularGroup.T)
        (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ CongruenceSubgroup.Gamma0 N))
      = ModularCurve.cuspCount N := by level50_revert_exact @_root_.P2MW.S_ModularCurve_natCard_orbitRelQuotient_zpowers_T_gamma0_eq_cuspCount.solution
end

#print axioms ModularCurve.natCard_orbitRelQuotient_zpowers_T_gamma0_eq_cuspCount
