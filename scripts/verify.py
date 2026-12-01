"""Build the release, replay its kernels, and check each independent theorem audit."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_LINE = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
AXIOM_FREE = re.compile(r"'([^']+)' does not depend on any axioms")
TARGET = re.compile(r"^\s*#print\s+axioms\s+([a-zA-Z_][a-zA-Z0-9_'.]*)\s*$", re.MULTILINE)


def run(*command: str) -> str:
    print("$", " ".join(command), flush=True)
    process = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(process.stdout, end="")
    print(f"[exit {process.returncode}]", flush=True)
    if process.returncode:
        sys.exit(process.returncode)
    return process.stdout


def main() -> None:
    os.environ["NO_COLOR"] = "1"
    run("lean", "--version")
    run("lake", "--version")
    run("lake", "build")
    modules = sorted((ROOT / "LeanMathResearch").rglob("*.lean"))
    for file in modules:
        source = file.relative_to(ROOT)
        run("lake", "env", "lean", "-DwarningAsError=true", str(source))
        run("lake", "env", "leanchecker", "--verbose", ".".join(source.with_suffix("").parts))
    proof_counts = {}
    for audit in sorted((ROOT / "verification").glob("*.lean")):
        names = set(TARGET.findall(audit.read_text(encoding="utf-8")))
        if not names:
            raise SystemExit(f"No explicit axiom targets in {audit.name}")
        result = run("lake", "env", "lean", "-DwarningAsError=true", str(audit.relative_to(ROOT)))
        found = {}
        for name, axioms in AXIOM_LINE.findall(result):
            found[name] = {a.strip() for a in axioms.split(",") if a.strip()}
        for name in AXIOM_FREE.findall(result):
            found[name] = set()
        if names != found.keys():
            raise SystemExit(f"Axiom target mismatch in {audit.name}: {sorted(names ^ found.keys())}")
        for name, axs in found.items():
            if not axs <= ALLOWED:
                raise SystemExit(f"Unexpected axioms for {name}: {sorted(axs - ALLOWED)}")
        proof_counts[audit.stem] = len(names)
    if not proof_counts:
        raise SystemExit("No target audits found")
    print("Audited principal targets:", json.dumps(proof_counts, sort_keys=True))


if __name__ == "__main__":
    main()
