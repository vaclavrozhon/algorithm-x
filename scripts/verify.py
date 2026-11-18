#!/usr/bin/env python3
"""Build the pinned Lean project and audit its final theorem dependencies."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_THEOREMS = {
    "AlgorithmX.algorithm_x_theta",
    "AlgorithmX.matrix_algorithm_x_theta",
    "AlgorithmX.covers_bound",
    "AlgorithmX.covers_equality_iff",
    "AlgorithmX.unsatisfiable_family",
    "AlgorithmX.SearchTree.nodes_le_constant_potential",

    "AlgorithmX.knuth_algorithm_x",
    "AlgorithmX.sharp_exponential_base",
    "AlgorithmX.matrix_sharp_bounds",
    "AlgorithmX.universal_root_bound",
    "AlgorithmX.rootCapacity_regular_le",
    "AlgorithmX.sharp_lower_bound",
    "AlgorithmX.SearchTree.nodes_le_polynomial_allow_empty",
}


def lean_code(text: str) -> str:
    """Blank comments and strings, including nested Lean block comments."""
    result = []
    i = 0
    depth = 0
    string = False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                result.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif string:
            if text[i] == "\\":
                i += 2
            elif text[i] == '"':
                string = False
                i += 1
            else:
                result.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            result.append(" ")
            depth = 1
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
            result.append(" ")
        elif text[i] == '"':
            result.append(" ")
            string = True
            i += 1
        else:
            result.append(text[i])
            i += 1
    return "".join(result)


def source_scan() -> dict:
    files = sorted((LEAN / "AlgorithmX").rglob("*.lean"))
    files += [LEAN / "AlgorithmX.lean", LEAN / "Audit.lean"]
    hashes = {}
    for path in files:
        content = path.read_text()
        code = lean_code(content)
        match = re.search(r"\b(sorry|admit|native_decide|unsafe|axiom)\b", code)
        if match:
            line = code.count("\n", 0, match.start()) + 1
            raise RuntimeError(f"Prohibited token {match[0]} in {path}:{line}")
        hashes[str(path.relative_to(ROOT))] = hashlib.sha256(path.read_bytes()).hexdigest()
    return {"source_files": len(files), "sha256": hashes}


def audit_axioms(text: str) -> dict:
    found = {}
    for name, dependencies in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        axioms = {word.strip() for word in dependencies.split(",") if word.strip()}
        unexpected = axioms - ALLOWED_AXIOMS
        if unexpected:
            raise RuntimeError(f"Unexpected axioms for {name}: {sorted(unexpected)}")
        found[name] = sorted(axioms)
    missing = EXPECTED_THEOREMS - found.keys()
    if missing:
        raise RuntimeError(f"Missing theorem audits: {sorted(missing)}")
    return found


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="Fetch the pinned Mathlib cache first")
    parser.add_argument("--scan-only", action="store_true", help="Only scan local Lean sources")
    parser.add_argument("--output", type=Path, default=ROOT / ".verification" / "current")
    args = parser.parse_args()
    report = source_scan()
    print(f"Source scan passed: {report['source_files']} Lean files.", flush=True)
    if args.scan_only:
        return
    args.output.mkdir(parents=True, exist_ok=True)
    report.update(started_at=datetime.now(timezone.utc).isoformat(), status="running")
    report["git_commit"] = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
    ).strip()
    report["lean_toolchain"] = (LEAN / "lean-toolchain").read_text().strip()
    report["manifest_sha256"] = hashlib.sha256((LEAN / "lake-manifest.json").read_bytes()).hexdigest()
    status_path = args.output / "summary.json"
    status_path.write_text(json.dumps(report, indent=2) + "\n")
    lake = os.environ.get("LAKE", "lake")

    def run(name: str, *arguments: str) -> str:
        print(f"Running: {lake} {' '.join(arguments)}", flush=True)
        with (args.output / f"{name}.log").open("w") as log:
            completed = subprocess.run([lake, *arguments], cwd=LEAN, stdout=log, stderr=subprocess.STDOUT)
        report[f"{name}_returncode"] = completed.returncode
        if completed.returncode:
            raise RuntimeError(f"{name} failed; see {args.output / (name + '.log')}")
        return (args.output / f"{name}.log").read_text()

    try:
        if args.cache:
            run("cache", "exe", "cache", "get")
        run("build", "build")
        report["axioms"] = audit_axioms(run("axioms", "env", "lean", "Audit.lean"))
        if report["sha256"] != source_scan()["sha256"]:
            raise RuntimeError("Lean sources changed during verification; rerun the audit")
        if report["manifest_sha256"] != hashlib.sha256((LEAN / "lake-manifest.json").read_bytes()).hexdigest():
            raise RuntimeError("Dependency manifest changed during verification")
        report["status"] = "passed"
        print("Build and final theorem axiom audit passed.", flush=True)
    except Exception as error:
        report.update(status="failed", error=str(error))
        raise
    finally:
        report["finished_at"] = datetime.now(timezone.utc).isoformat()
        status_path.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
