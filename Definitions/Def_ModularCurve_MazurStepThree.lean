import Definitions.Def_EllipticCurve_ZeroComponentAt
import Definitions.Def_FLTPrelim_Ramification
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

set_option autoImplicit false

open WeierstrassCurve WeierstrassCurve.Affine in

def MazurStepThree (p : ℕ) : Prop :=
  p.Prime → p ∉ ({2, 3, 5, 7, 13} : Finset ℕ) →
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ W.Δ → ¬ (q : ℤ) ∣ W.c₄) →
    ∀ (Q : ((W.map (Int.castRingHom ℚ))⁄(AlgebraicClosure ℚ)).Point),
      (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ • Q = Q) →
      addOrderOf Q = p →
      (2 : ℤ) ∣ W.Δ →
      (∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime 2 →
        ¬ W.InZeroComponentAt A Q) →
      (3 : ℤ) ∣ W.Δ →
      (∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime 3 →
        ¬ W.InZeroComponentAt A Q) →
      ∀ (ℓ : ℕ), ℓ.Prime → ℓ ≠ 2 → ℓ ≠ 3 → ℓ ≠ p → (ℓ : ℤ) ∣ W.Δ →
        ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
          ¬ W.InZeroComponentAt A Q
