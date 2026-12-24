# Scope and Provenance

## What This Library Provides

This release packages a standalone Lean 4 source distribution covering
modular curves, degree-zero Picard groups, Hecke correspondences, cusp-form
periods, Tate modules, and attached Galois representations.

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

The mathematical corpus includes adapted material from
[`anthropics/fermats-last-theorem`](https://github.com/anthropics/fermats-last-theorem)
at commit `6e837e75355538c7f80bab5b956861e86c4eacc2` and from other upstream
formalization projects identified in the retained notices and attribution
tables. The Apache 2.0 license and the notices in `LICENSE`, `NOTICE`,
`Definitions/LICENSE`, `Definitions/NOTICE`, and `Definitions/ATTRIBUTION.md`
accompany the distributed source.

The release-specific packaging contributions are the module selection, public
API surface, dependency manifest, documentation, and verification driver. No
exclusive-priority claim is made for the underlying mathematical developments.

