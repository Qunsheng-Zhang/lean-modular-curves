#!/usr/bin/env python3
"""Verify source hashes and the exported Lean API."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = [
    "ModularCurve.heckeInputsAll",
    "ModularCurve.heckeOperatorsCommuteBar",
    "ModularCurve.moduleFinite_padicInt_tateModule_jZero",
    "ModularCurve.exists_heckeEquivariant_linearEquiv_rationalTateModule_jZero_fun_two",
    "ModularCurve.exists_heckeEquivariant_addEquiv_pic0_complex_quotient_periodLattice",
    "ModularCurve.periodMap_injective",
    "ModularCurve.eichlerShimura_dim_parabolic",
    "ModularCurve.exists_galoisRepAdic_charpoly_frobenius_of_heckeChar",
]


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Verify the source manifest and ModularCurvesAPI.lean."
    )
    parser.add_argument(
        "--offline",
        type=Path,
        help="directory containing Lean 4.33.1 and a cached Mathlib build",
    )
    parser.add_argument(
        "--olean",
        type=Path,
        action="append",
        default=[],
        help="additional directory of compiled project .olean files",
    )
    parser.add_argument(
        "--skip-olean",
        action="append",
        default=[],
        help="skip an extra compiled dependency directory supplied for the build",
    )
    return parser.parse_args()


def check_manifest() -> int:
    manifest_path = ROOT / "audit" / "dependency-manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    modules = manifest["modules"]
    recorded = {module["path"]: module for module in modules}
    actual = {
        str(path.relative_to(ROOT))
        for path in ROOT.rglob("*.lean")
        if ".lake" not in path.parts
    }
    missing = sorted(set(recorded) - actual)
    extra = sorted(actual - set(recorded) - {"ModularCurvesAPI.lean"})
    if missing or extra:
        raise SystemExit(
            f"manifest mismatch: missing={missing[:5]}, extra={extra[:5]}"
        )

    for path, module in recorded.items():
        data = (ROOT / path).read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        if digest != module["sha256"]:
            raise SystemExit(f"SHA-256 mismatch for {path}")
        lines = data.count(b"\n") + (not data.endswith(b"\n"))
        if lines != module["lines"]:
            raise SystemExit(f"line-count mismatch for {path}")
    print(f"Verified source manifest: {len(recorded)} Lean modules.")
    return len(recorded)


def run_api(args: argparse.Namespace) -> subprocess.CompletedProcess[str]:
    target = ROOT / "ModularCurvesAPI.lean"
    env = os.environ.copy()
    env.pop("LEAN_SYSROOT", None)
    env["LEAN_NUM_THREADS"] = "1"

    if args.offline:
        offline = args.offline.expanduser().resolve()
        lean = offline / "leanprover--lean4---v4.33.1" / "bin" / "lean"
        if not lean.is_file():
            raise SystemExit(f"Lean 4.33.1 not found at {lean}")
        mathlib_paths = sorted(
            path
            for path in offline.glob(".lake/packages/*/.lake/build/lib/lean")
            if path.is_dir()
        )
        if not mathlib_paths:
            raise SystemExit(f"no cached Mathlib builds found below {offline}")
        skipped = {str(path.expanduser().resolve()) for path in args.skip_olean}
        extra = [
            str(path.expanduser().resolve())
            for path in args.olean
            if str(path.expanduser().resolve()) not in skipped
        ]
        env["LEAN_PATH"] = os.pathsep.join(
            extra + [str(path) for path in mathlib_paths]
        )
        command = [
            str(lean),
            "-j1",
            "-DwarningAsError=true",
            str(target),
        ]
        executable = str(lean)
    else:
        lake = shutil.which("lake")
        if not lake:
            raise SystemExit(
                "lake was not found; install Lean 4.33.1 or pass --offline"
            )
        command = [
            lake,
            "env",
            "lean",
            "-j1",
            "-DwarningAsError=true",
            str(target),
        ]
        executable = lake

    version_command = [executable]
    if not args.offline:
        version_command = [executable, "env", "lean"]
    version = subprocess.check_output(
        [*version_command, "--version"], cwd=ROOT, env=env, text=True
    ).strip()
    if "4.33.1" not in version:
        raise SystemExit(f"unexpected Lean version: {version}")

    return subprocess.run(
        command,
        cwd=ROOT,
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )


def main() -> int:
    args = parse_args()
    module_count = check_manifest()
    result = run_api(args)
    log = ROOT / "verification.log"
    log.write_text(result.stdout, encoding="utf-8")

    print(result.stdout, end="")
    if result.returncode != 0:
        print(f"Lean failed; output saved to {log}", file=sys.stderr)
        return result.returncode
    if "sorryAx" in result.stdout:
        print("Found forbidden sorryAx", file=sys.stderr)
        return 1

    found: dict[str, set[str]] = {}
    pattern = re.compile(
        r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", re.MULTILINE
    )
    for name, axioms in pattern.findall(result.stdout):
        found[name] = {
            item.strip()
            for block in axioms.split(",")
            for item in [block.strip()]
            if item
        }

    missing = [name for name in EXPECTED if name not in found]
    if missing:
        print(f"Missing axiom checks: {missing}", file=sys.stderr)
        return 1

    for name in EXPECTED:
        unexpected = found[name] - ALLOWED
        if unexpected:
            print(
                f"Unexpected axioms for {name}: {sorted(unexpected)}",
                file=sys.stderr,
            )
            return 1

    print(f"Verified {module_count} modules and {len(EXPECTED)} exported APIs.")
    print("All axiom dependencies are within the standard three axioms.")
    print(f"Log: {log}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

