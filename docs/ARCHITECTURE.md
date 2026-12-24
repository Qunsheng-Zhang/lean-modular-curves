# Architecture

This document describes the structure of the extracted source distribution.
It is not a priority or authorship statement: the mathematical corpus includes
adapted public upstream material documented in `NOTICE` and
`Definitions/ATTRIBUTION.md`.

## Mathematical Model

The library uses function fields and Laurent-series models
\(q\)-expanded at cusps. Its principal objects are:

1. `modularFunctionFieldFull N`: the function field model of \(X_0(N)\);
2. scalar extensions and degeneracy maps between levels \(N\) and \(N\ell\);
3. divisors and degree-zero divisor classes on that model;
4. `JZero N`, the degree-zero Picard group used as the rational Jacobian
   object;
5. correspondences and Hecke operators on divisors and Picard groups;
6. weight-two cusp forms, their period functionals, and the period lattice;
7. Tate modules associated with `JZero N` and their Galois and Hecke actions.

This formulation is chosen to keep the main modular-curve and Jacobian
constructions inside algebraic curves described by function fields, while
exposing cusp-form and cohomological objects as ordinary Lean types.

## Layer 1: Modular Curve and Function Fields

The definitions under `Definitions/Def_ModularCurve_X0ModL.lean` and related
modules construct the model from modular \(j\)-expansions and Laurent-series
subfields. Degeneracy maps between levels are implemented through the
\(\alpha\) (identity) and \(\beta\) (\(q \mapsto q^\ell\)) directions.

The library also provides arithmetic places, reductions, modular units,
cusp compactifications, and the associated algebraic-curve interfaces.

## Layer 2: Divisors, Picard Groups, and \(J_0(N)\)

The divisor layer defines principal divisors, degree-zero divisors, and
Picard groups. `ModularCurve.JZero N` is the rational Picard group of the full
level-\(N\) model. Pullbacks and pushforwards along degeneracy maps turn
divisor correspondences into Hecke operators on `JZero N`.

## Layer 3: Hecke Algebra and Operators

`ModularCurve.heckeOperatorBar N ℓ` is the integral Hecke operator on
`JZero N`. Pairwise commutativity gives a `HeckeAlg`-module structure through
`ModularCurve.heckeModuleBar`.

The API result `heckeInputsAll` packages the correspondence data for every
prime, and `heckeOperatorsCommuteBar` proves the commutativity condition used
throughout the later theory.

## Layer 4: Cusp Forms, Periods, and Complex Uniformization

Cusp forms of weight two and level \(N\) produce period functionals along
paths in the upper half-plane. Their integral span is
`ModularCurve.periodLattice N`. The complex theory proves injectivity of the
period map, identifies the parabolic hom space, and constructs a
Hecke-equivariant additive equivalence between the complex Picard group and
the quotient of the cusp-form dual by the period lattice.

## Layer 5: Tate Modules and Galois Representations

For a prime \(p\), `TateModule p (JZero N)` is the inverse system of
\(p^r\)-torsion points. The library proves:

- \(\mathbb Z_p\)-finiteness of the integral Tate module;
- existence of a rank-two free rational Tate-module model compatible with the
  Hecke action;
- existence of \(p\)-adic Galois representations attached to Hecke
  characters, with Frobenius characteristic polynomials at good primes.

## Module Groups

The exported closure consists of:

- 1,226 modules in `PortModularCurve/`;
- 172 supporting modules in `Definitions/`;
- 31 root-level supporting modules used by the imported dependency chains.

The exported public surface intentionally consists of eight theorem families.
The remaining 1,421 modules form their transitive proof and definition
closure.

## Dependency Design

`ModularCurvesAPI.lean` imports only the eight API roots. Lean and the pinned
Mathlib revision are the sole external dependencies. All project-local
dependencies are included in the repository, and
`audit/dependency-manifest.json` records every module, source hash, local
import edge, and line count.

