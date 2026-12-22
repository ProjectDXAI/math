#!/usr/bin/env python3
"""Unified runner for the ProjectDXAI/math verification suite.

Replays all five deterministic Python certificate verifiers and (unless --python-only
is passed) all 21 standalone zero-import Lean 4.37.1 modules under bare `lean`.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

VERIFIER_DIR = Path(__file__).resolve().parent
REPO_ROOT = VERIFIER_DIR.parent

PYTHON_VERIFIERS = [
    "verify_flagship_certificates.py",
    "verify_plucker_channels_and_lcp.py",
    "verify_coalescence_fibring_and_tomography.py",
    "verify_nodal_cuspidal_lhalf_audit.py",
    "verify_g18_hgm_kirillov.py",
]

LEAN_PATTERNS = [
    "lean_bundle/*.lean",
    "lean_bundle/companions/*.lean",
    "lean_bundle/plucker_channels/*.lean",
    "lean_bundle/coalescence_tomography/*.lean",
    "lean_bundle/elliptic_hgm_kirillov/*.lean",
]


def find_lean_binary() -> str | None:
    env_bin = os.environ.get("LEAN")
    if env_bin and Path(env_bin).exists():
        return env_bin
    which_bin = shutil.which("lean")
    if which_bin:
        return which_bin
    elan_bin = Path.home() / ".elan" / "bin" / "lean"
    if elan_bin.exists():
        return str(elan_bin)
    return None


def main() -> int:
    parser = argparse.ArgumentParser(description="Run ProjectDXAI/math verifiers.")
    parser.add_argument("--python-only", action="store_true", help="Run only the 5 Python certificate scripts.")
    parser.add_argument("--lean-only", action="store_true", help="Run only the 21 zero-import Lean 4 modules.")
    args = parser.parse_args()

    t_start = time.perf_counter()

    if not args.python_only:
        lean_bin = find_lean_binary()
        if not lean_bin:
            raise RuntimeError("Could not find `lean` binary (set LEAN=/path/to/lean or pass --python-only).")
        lean_files: list[Path] = []
        for pat in LEAN_PATTERNS:
            lean_files.extend(sorted(REPO_ROOT.glob(pat)))
        if len(lean_files) != 21:
            raise RuntimeError(f"Expected 21 Lean modules, found {len(lean_files)}.")
        print(f"=== Replaying {len(lean_files)} standalone zero-import Lean 4 modules ({lean_bin}) ===")
        for idx, lf in enumerate(lean_files, 1):
            rel = lf.relative_to(REPO_ROOT)
            t0 = time.perf_counter()
            subprocess.run([lean_bin, str(lf)], cwd=REPO_ROOT, check=True)
            dt = time.perf_counter() - t0
            print(f"  [{idx:02d}/{len(lean_files)}] PASS {rel} ({dt:.2f}s)")

    if not args.lean_only:
        print(f"=== Running {len(PYTHON_VERIFIERS)} deterministic Python certificate verifiers ===")
        for idx, script_name in enumerate(PYTHON_VERIFIERS, 1):
            script_path = VERIFIER_DIR / script_name
            t0 = time.perf_counter()
            subprocess.run([sys.executable, "-O", str(script_path)], cwd=REPO_ROOT, check=True, stdout=subprocess.DEVNULL)
            dt = time.perf_counter() - t0
            print(f"  [{idx:02d}/{len(PYTHON_VERIFIERS)}] PASS verifiers/{script_name} ({dt:.2f}s)")

    total_dt = time.perf_counter() - t_start
    print(f"ALL VERIFICATION SUITES PASSED in {total_dt:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
