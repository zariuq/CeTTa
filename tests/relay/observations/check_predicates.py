"""Cross-language checks for an explicitly shared positive fragment."""
from normal_check import parse
from runner import EX, run, exact

# The native scope is applied to terms; it is not a data encoding of a binder.
tc = (EX / "predicates.tcalc").read_text()
def answers(program):
    _, outcome, summary = run(program, 3, language="tcalc")
    assert parse(summary)[-2:] == (("finished", "true"), ("cycle", "false"))
    tag, *records = parse(outcome)
    assert tag == "outcome"
    return sorted(r for r in records if r[0] not in ("Needs", "Or"))


trace = answers(tc)
assert trace == sorted([
    ("next", "finished"), ("not-separated", "5", "no", "no"),
    ("separates", "6", ("serial", "done", "act"), ("serial", "ask", "act")),
    ("seen", "1", "no", "no", "done"), ("seen", "2", "no", "yes", "ask"),
    ("seen", "3", "yes", "no", "act"), ("seen", "4", "yes", "yes", ("parallel", "act", "ask")),
    ("seen", "7", "no", "yes", ("serial", "ask", "act")),
    ("seen", "8", "yes", "yes", ("parallel", "ask", "act")),
]), trace
seen = [r[2:4] for r in trace if r[0] == "seen"]

# A constant context must not acquire the distinction of a context
# containing the hole. An unfinished child gives neither verdict.
constant = answers(tc.replace("(p. (then p act))", "(p. (then done act))"))
assert ("not-separated", "6", "yes", "yes") in constant
assert all(r[0] != "separates" for r in constant)
open_request = answers(tc.replace("(experiment 6 (p. (then p act)) done ask",
                                  "(experiment 6 (p. (then p act)) done unknown"))
assert not any(r[0] in ("separates", "not-separated") and r[1] == "6" for r in open_request)
assert any(r[:2] == ("look", "unknown") for r in open_request)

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
