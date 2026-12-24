# Scope and Provenance

## What This Library Provides

This release packages a standalone Lean 4 development of modular curves,
degree-zero Picard groups, Hecke correspondences, cusp-form periods, Tate
modules, and attached Galois representations.

The eight exported roots cover:

- complete Hecke inputs;
- commutativity of Hecke operators on `JZero N`;
- finiteness of the integral Tate module;
- a rank-two rational Tate-module model;
- Hecke-equivariant complex uniformization;
- injectivity of the period map;
- the Eichler--Shimura dimension relation;
- adic Galois representations attached to Hecke characters.

## Representation Choice

The central modular curve and Jacobian objects are represented through
intermediate fields of Laurent series, divisors, and degree-zero Picard
groups. The library does not replace this representation with a categorical
fine-moduli scheme construction.

## Non-Claims

This release does not claim:

- a complete scheme-theoretic construction of all moduli problems;
- exact arithmetic conductor formulas for elliptic curves;
- unconditional modularity for all rational elliptic curves;
- an algebraic modular parametrization \(X_0(N)\to E\);
- a database of Fourier coefficients or modular forms;
- independent peer review of every source module.

## Provenance and Attribution

Parts of the supporting definitions and infrastructure are adapted from
upstream formalization projects. The Apache 2.0 license and the notices in
`LICENSE`, `NOTICE`, `Definitions/LICENSE`, `Definitions/NOTICE`, and
`Definitions/ATTRIBUTION.md` are retained with the distributed source.

The package-facing API, module selection, dependency manifest, documentation,
and verification driver form the `v0.1.0` release.

