"""Offline local verification helper (NOT in CI's Trusted Computing Base).

Verifies that:
1. `lean/comparator.json` restricts `permitted_axioms` strictly to the hardcoded
   standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` and lists all 14 Table-A theorems.
2. Every theorem in `lean/comparator.json` has the exact same kernel type and universe
   parameters in `Statement` and `Solution`.
3. `#print axioms` on `Solution` (`PadicEquiangular/VerifyAxioms.lean`) reports strictly
   standard axioms for all 14 Table-A theorems.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

HARDCODED_STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_THEOREM_COUNT = 14


def check_statement_solution_type_equality(lean_dir: Path, theorems: list[str]) -> int:
    """Load Statement and Solution environments in Lean and assert exact kernel type equality."""
    names_lit = ", ".join(json.dumps(t) for t in theorems)
    script = f"""import Lean

open Lean

def parseName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc seg => Name.str acc seg) Name.anonymous

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let envStmt ← importModules #[{{ module := `Statement }}] {{}}
  let envSol ← importModules #[{{ module := `Solution }}] {{}}
  let targets : List String := [{names_lit}]
  for s in targets do
    let n := parseName s
    let some c1 := envStmt.find? n
      | throw <| IO.userError s!"Missing in Statement: {{s}}"
    let some c2 := envSol.find? n
      | throw <| IO.userError s!"Missing in Solution: {{s}}"
    if c1.levelParams != c2.levelParams then
      throw <| IO.userError s!"Universe parameter mismatch for {{s}}: {{c1.levelParams}} vs {{c2.levelParams}}"
    if c1.type != c2.type then
      throw <| IO.userError s!"Kernel type mismatch between Statement and Solution for {{s}}"
  IO.println s!"STATEMENT-SOLUTION KERNEL TYPE CHECK PASSED: all {{targets.length}} theorems match identically."

#eval main
"""
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=script,
        cwd=lean_dir,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        return proc.returncode
    print(proc.stdout.strip())
    return 0


def main() -> int:
    repo_root = Path(__file__).resolve().parent.parent
    lean_dir = repo_root / "lean"
    comp = json.loads((lean_dir / "comparator.json").read_text(encoding="utf-8"))
    expected_theorems: list[str] = comp["theorem_names"]
    config_axioms: set[str] = set(comp["permitted_axioms"])

    if len(expected_theorems) != EXPECTED_THEOREM_COUNT:
        print(
            f"ERROR: expected {EXPECTED_THEOREM_COUNT} theorems in comparator.json, found {len(expected_theorems)}",
            file=sys.stderr,
        )
        return 1

    extra_config_axioms = config_axioms - HARDCODED_STANDARD_AXIOMS
    if extra_config_axioms:
        print(
            f"ERROR: comparator.json permits non-standard axioms: {sorted(extra_config_axioms)}",
            file=sys.stderr,
        )
        return 1

    rc = check_statement_solution_type_equality(lean_dir, expected_theorems)
    if rc != 0:
        return rc

    proc = subprocess.run(
        ["lake", "env", "lean", "PadicEquiangular/VerifyAxioms.lean"],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        return proc.returncode

    output = proc.stdout + "\n" + proc.stderr
    pattern = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.MULTILINE | re.DOTALL)
    no_axiom_pattern = re.compile(r"'([^']+)' does not depend on any axioms")
    found: dict[str, set[str]] = {}
    for match in pattern.finditer(output):
        name = match.group(1).strip()
        axioms = {a.strip() for a in match.group(2).split(",") if a.strip()}
        found[name] = axioms
    for match in no_axiom_pattern.finditer(output):
        found[match.group(1).strip()] = set()

    missing = [t for t in expected_theorems if t not in found]
    if missing:
        print(f"ERROR: missing #print axioms output for: {missing}", file=sys.stderr)
        return 1

    bad = {}
    for name, axioms in found.items():
        extra = axioms - HARDCODED_STANDARD_AXIOMS
        if extra:
            bad[name] = sorted(extra)

    if bad:
        print(f"ERROR: disallowed axioms detected: {bad}", file=sys.stderr)
        return 1

    print(
        f"AXIOM AUDIT PASSED: all {len(expected_theorems)} comparator theorems "
        f"(and all {len(found)} declarations in VerifyAxioms.lean) use only "
        f"{sorted(HARDCODED_STANDARD_AXIOMS)}."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
