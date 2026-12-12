"""Check that Cesta's ownership plan for the tcalc core leaves no function unchecked.

Usage: check_tcalc_ownership_coverage.py PLAN

PLAN is the plan Cesta writes while checking native/tcalc/tcalc_core.cesta.
Cesta refuses an ownership violation before the plan is written; this check
adds that every function in the plan was checked, and names how many foreign
obligations the checked code relies on.
"""

import re
import sys
from pathlib import Path


def require(condition, detail):
    if not condition:
        raise SystemExit(f"tcalc ownership coverage: {detail}")


plan = Path(sys.argv[1]).read_text()
require(plan.startswith("(Ownership "), "not a Cesta ownership plan")
functions = len(re.findall(r"\n \(function ", plan))
foreign = len(re.findall(r"\n \(foreign ", plan))
unchecked = re.findall(r"\n \(unchecked ([^\s)]+)", plan)
require(functions > 0, "the plan names no function")
require(not unchecked, f"unchecked functions: {', '.join(unchecked)}")
print(f"PASS tcalc ownership coverage: {functions}/{functions} functions checked, "
      f"{foreign} foreign obligations named")
