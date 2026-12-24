# Lean Modular Curves

A standalone source distribution of Lean 4 infrastructure for the modular
curve \(X_0(N)\), its Jacobian \(J_0(N)\), Hecke correspondences and operators,
cusp-form periods, and integral and rational Tate modules.

Version `v0.1.0` selects a self-contained closure of 1,429 modules around eight
exported interface theorems.

## Status and Provenance

This repository is a repackaging and API-extraction release, not an original
upstream formalization or a claim of mathematical priority. The selected proof
corpus is derived in substantial part from the publicly available Anthropic
FLT project
[`anthropics/fermats-last-theorem`](https://github.com/anthropics/fermats-last-theorem)
at commit `6e837e75355538c7f80bab5b956861e86c4eacc2`, together with other
upstream material identified in [`NOTICE`](NOTICE) and
[`Definitions/ATTRIBUTION.md`](Definitions/ATTRIBUTION.md).

The release-specific work consists of selecting the dependency closure,
organizing the public import surface, preparing source manifests and axiom
checks, and writing the accompanying documentation. It does not assert that
the underlying mathematical proofs were first produced here or remain
unpublished elsewhere.

## Highlights

- Function-field models of \(X_0(N)\) and its degeneracy maps.
- Divisor groups, degree-zero divisor classes, and `ModularCurve.JZero N`.
- Prime-to-\(N\) and level-dividing Hecke correspondences, together with
  commutativity and the induced module structure on \(J_0(N)\).
- Period maps and period lattices associated with weight-two cusp forms.
- Complex uniformization through cusp-form duals modulo periods.
- Integral \(p\)-adic Tate modules and rational Tate modules of \(J_0(N)\).
- Hecke-equivariant rank-two rational Tate-module models.
- The Eichler--Shimura dimension relation for parabolic homomorphisms.
- Construction of adic Galois representations from Hecke characters with
  prescribed Frobenius characteristic polynomials and unramifiedness away
  from \(Np\).

## Exported API

The stable entry point is [`ModularCurvesAPI.lean`](ModularCurvesAPI.lean).

| Theorem | Role |
|---|---|
| `ModularCurve.heckeInputsAll` | Complete Hecke inputs over \(\overline{\mathbb Q}\) |
| `ModularCurve.heckeOperatorsCommuteBar` | Commutativity of the Hecke operators on \(J_0(N)\) |
| `ModularCurve.moduleFinite_padicInt_tateModule_jZero` | Finiteness of the integral \(p\)-adic Tate module |
| `ModularCurve.exists_heckeEquivariant_linearEquiv_rationalTateModule_jZero_fun_two` | Rank-two Hecke-equivariant rational Tate-module model |
| `ModularCurve.exists_heckeEquivariant_addEquiv_pic0_complex_quotient_periodLattice` | Hecke-equivariant complex uniformization |
| `ModularCurve.periodMap_injective` | Injectivity of the period map |
| `ModularCurve.eichlerShimura_dim_parabolic` | Parabolic-hom dimension equals twice the cusp-form dimension |
| `ModularCurve.exists_galoisRepAdic_charpoly_frobenius_of_heckeChar` | Adic Galois representations attached to Hecke characters |

Detailed statements are collected in [`docs/API.md`](docs/API.md).

## Quick Start

Add the package as a Lake dependency, then import the public API:

```lean
import ModularCurvesAPI

#check ModularCurve.heckeInputsAll
#check ModularCurve.heckeOperatorsCommuteBar
#check ModularCurve.moduleFinite_padicInt_tateModule_jZero
```

The core objects use the `ModularCurve` namespace. Examples include:

```lean
ModularCurve.JZero N
ModularCurve.heckeOperatorBar N ℓ
ModularCurve.periodLattice N
ModularCurve.RationalTateModule p (ModularCurve.JZero N)
```

## Repository Layout

- [`ModularCurvesAPI.lean`](ModularCurvesAPI.lean): public theorem interface
  and axiom checks.
- `PortModularCurve/`: 1,226 modules implementing the main modular-curve
  development.
- `Definitions/`: 172 supporting definitions and 31 root-level compatibility
  and utility modules.
- [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md): mathematical and software
  architecture.
- [`docs/API.md`](docs/API.md): exported theorem statements and core names.
- [`docs/VERIFICATION.md`](docs/VERIFICATION.md): build and audit procedure.
- [`SCOPE.md`](SCOPE.md): scope, limitations, and provenance.
- [`audit/`](audit/): source hashes and the dependency manifest.

## Formalization Size

| Item | Value |
|---|---:|
| Lean version | 4.33.1 |
| Mathlib revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Proof-corpus modules | 1,429 |
| Public API wrapper modules | 1 |
| Source lines | 640,463 |
| Source size | 42,761,231 bytes |
| Modules under `PortModularCurve/` | 1,226 |
| Supporting definition modules | 172 |
| Root-level supporting modules | 31 |
| Exported interface theorems | 8 |

## Verification

With the pinned toolchain and Mathlib cache:

```sh
lake exe cache get
lake build
python3 verify.py
```

`verify.py` checks all proof-corpus source hashes in
[`audit/dependency-manifest.json`](audit/dependency-manifest.json), compiles
the public API with `-DwarningAsError=true`, and verifies that every exported
theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.

For an offline Apple-silicon toolchain/cache depot and an existing dependency
build:

```sh
python3 verify.py \
  --offline /path/to/lean-mathlib-depot \
  --olean /path/to/compiled-proof-build
```

## Scope

The library provides a function-field and divisor-class formulation of the
modular curve and its Jacobian. It is an infrastructure library; it does not
claim the full scheme-theoretic moduli construction, exact conductor formulas,
strong modularity for all rational elliptic curves, or an algebraic modular
parametrization. See [`SCOPE.md`](SCOPE.md).

## License and Attribution

The repository is distributed under the Apache License 2.0. See
[`LICENSE`](LICENSE), [`NOTICE`](NOTICE), and
[`Definitions/ATTRIBUTION.md`](Definitions/ATTRIBUTION.md).

