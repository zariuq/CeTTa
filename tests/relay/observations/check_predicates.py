"""Cross-language checks for an explicitly shared positive fragment."""
import re
from normal_check import parse
from runner import EX, run, exact

# The native scope is applied to terms; it is not a data encoding of a binder.
tc = (EX / "predicates.tcalc").read_text()
# A refused question lists no evidence: only the steps of an answer are listed.
trace = run(tc, 33, language="tcalc")
judgments = [line for line in trace if line.startswith("(queried ")]
if judgments != (["(queried seen answered)"] * 4 + [
        "(queried separates refused)", "(queried separates answered)"] +
        ["(queried seen answered)"] * 2):
    raise ValueError(judgments)
seen = [re.fullmatch(r"\(answer seen \(arguments (yes|no) (yes|no)\) \(evidence \d+\)\)", line).groups()
        for line in trace if line.startswith("(answer seen ")]
if seen != [("no", "no"), ("no", "yes"), ("yes", "no"), ("yes", "yes"),
            ("no", "yes"), ("yes", "yes")]:
    raise ValueError(seen)

he = (EX / "positive.he.metta").read_text()
result, states, test, bad = run(he, 4, language="he")
rows = parse(states[1:-1])
if result != "[complete]" or len(rows) != 4 or set(rows) != set(seen):
    raise ValueError((states, seen))
if test != "[(Experiments (then-act))]" or bad != "[((then ask act))]":
    raise ValueError((test, bad))
partial, _, incomplete, _ = run(he.replace("  4)", "  1)"), 4, language="he")
if partial != "[fuel-exhausted]" or incomplete != "[(Experiments ())]":
    raise ValueError(partial)
world = """!(import! &self clauses (eq))
!(import-as! &self observed-types obs)
!(import! &self observed-types (is?))
""" + (EX / "plan_world.metta").read_text()
plans = ["done", "ask", "act", "(both act ask)", "(then ask act)", "(both ask act)"]
bits = {"yes": "True", "no": "False"}
exact("native, extended HE and Relay", world + "".join(f"!(obs:look (plans) Base {t})\n" for t in plans),
      [f"[(Sees {bits[n]} {bits[a]})]" for n, a in seen])
