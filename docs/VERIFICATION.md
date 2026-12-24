# Verification

## Pinned Environment

- Lean: `4.33.1`
- Mathlib commit: `0df444a360eaa60ab8c11dca51a86af692955474`
- Strict flag: `-DwarningAsError=true`
- Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`

## Source Audit

`audit/dependency-manifest.json` records the 1,429-module proof corpus:

- 1,429 Lean modules;
- 640,463 lines;
- 42,761,231 source bytes;
- SHA-256 hashes and local import edges for every module.

`audit/source-sha256.txt` contains a conventional checksum listing that can be
checked with `shasum -a 256 -c`.

## Public API Check

`ModularCurvesAPI.lean` imports the eight exported theorem roots, prints their
types with `#check`, and requests axiom dependencies with `#print axioms`.

Run:

```sh
lake exe cache get
lake build
python3 verify.py
```

`verify.py`:

1. reads `audit/dependency-manifest.json`;
2. verifies the SHA-256 hash of every source file;
3. checks for missing or extra Lean modules;
4. compiles `ModularCurvesAPI.lean` with `-DwarningAsError=true`;
5. checks all eight theorem names in the axiom output;
6. rejects `sorryAx` and any axiom outside the standard three;
7. records the output in `verification.log`.

## Existing Compiled Backend

The source closure was exported from a full strict build in which all 1,429
modules had compiled object files. The local offline verification command
used a compiled dependency backend to check the exported API:

```sh
python3 verify.py \
  --offline /path/to/lean-mathlib-depot \
  --olean /path/to/compiled-proof-build
```

On a fresh machine, use the Lake workflow above to rebuild the closure from
source.

