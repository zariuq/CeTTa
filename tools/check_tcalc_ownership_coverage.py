"""Check the active tcalc ownership coverage against regenerated artifacts."""

import hashlib
import json
from pathlib import Path
import re
import sys


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def require(condition, detail):
    if not condition:
        raise SystemExit(f"tcalc ownership coverage: {detail}")


coverage_path, plan_path, export_path, cesta_source_path = map(Path, sys.argv[1:])
coverage = json.loads(coverage_path.read_text())
cesta_source = json.loads(cesta_source_path.read_text())
plan = plan_path.read_text()

require(coverage["format"] == "CestaTcalcOwnershipCoverageV1", "unknown receipt format")
version = json.dumps(coverage["ownership_plan_version"])
require(plan.startswith(f"(Ownership {version}\n"), "ownership plan version differs")
plan_digest = digest(plan_path)
require(coverage["plan_sha256"] == plan_digest,
        f"stale plan receipt (expected {coverage['plan_sha256']}, regenerated {plan_digest})")
require(coverage["ordinary_c_sha256"] == digest(export_path), "exported C digest differs")
require(coverage["cesta_source_sha256"] == cesta_source["source_sha256"], "Cesta source digest differs")
require(coverage["functions"] == len(re.findall(r"\n \(function ", plan)), "function count differs")
require(coverage["foreign_obligations"] == len(re.findall(r"\n \(foreign ", plan)),
        "foreign obligation count differs")
require(coverage["unchecked_functions"] == 0 and not re.search(r"\n \(unchecked ", plan),
        "the plan contains unchecked functions")
require(coverage["module_admitted"] is True, "whole-module admission is missing")
require(coverage["altered_plans_refused"] > coverage["functions"], "insufficient altered-plan controls")
require(coverage["lean_is_a_development_dependency_only"] is True, "unexpected Lean runtime dependency")

print("PASS tcalc ownership coverage: "
      f"{coverage['functions']}/{coverage['functions']} functions, "
      f"{coverage['altered_plans_refused']} altered plans refused, no unchecked functions")
