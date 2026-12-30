"""Cross-check proof streams against independent one-shot questions, fork and ownership laws."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from check_together import check, run


ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from gslt2parse_schema_v1 import Symbol, parse_sexprs


DIAMOND = """(step one)
(result-sort A T)
(result-sort B T)
(result-sort C T)
(result-sort D T)
(rewrite ab (at T (A) ~> (B)))
(rewrite bc (at T (B) ~> (C)))
(rewrite ad (at T (A) ~> (D)))
(rewrite dc (at T (D) ~> (C)))
"""
HO = """(step one)
(native-binder lam)
(result-sort A T)
(result-sort B T)
(result-sort Box T)
(congruence Box 0 (Arrow T T) (body T))
(rewrite Abstraction (at T (A) ~> (Box (x. x))))
(rewrite Opening (at T (Box (x. x)) ~> (B)))
"""
LOOP = """(step one)
(result-sort A T)
(rewrite repeat (at T (A) ~> (A)))
(derivations T (A) ~>* (A))"""


def read(row):
    if not row.startswith("[") or not row.endswith("]"):
        raise AssertionError(row)
    result, = parse_sexprs(row[1:-1])
    return result


def compare(binary, program, budget, chunk, size):
    src = json.dumps(program)
    once, *rows = run(binary, f"""
!(transform:outcomes {src} "budget={budget}")
!(bind! &stream (transform:frontier {src} {budget}))
""" + f"!(take &stream {size} {chunk})\n!(work:view &stream)\n" * 24)
    *claims, (tag, verdict, (_, cost)) = read(once)
    if tag != Symbol("derivations") or verdict.text not in ("complete", "unfinished"):
        raise AssertionError(once)
    expected = [claim for edge, claim in claims]
    terminal = Symbol("complete" if verdict.text == "complete" else "incomplete")
    prior = None
    actual = []
    for page, info in zip(rows[::2], rows[1::2], strict=True):
        kind, data, status = read(page)
        view = read(info)
        _, count, ticks, spent, left, available = view
        actual.extend(data)
        if (kind != Symbol("Page") or view[0] != Symbol("ProofFrontier") or
                len(data) > size or count != len(actual) or left + spent != budget or
                ticks > (prior[2] if prior else 0) + chunk):
            raise AssertionError((program, budget, prior, page, info))
        if prior and prior[-1] != Symbol("more") and (data or prior != view):
            raise AssertionError((prior, page, info))
        if status != available and not (status == Symbol("paused") and available == Symbol("more")):
            raise AssertionError((page, info))
        prior = view
    if actual != expected or prior[-1] != terminal or prior[3] != cost:
        raise AssertionError((program, budget, once, actual, prior))


def ownership(binary):
    q = json.dumps(DIAMOND + "(derivations T (A) ~>* (C))")
    rows = run(binary, f"""
!(bind! &s (transform:frontier {q} 500))
!(work:view &s)
!(take &s 1 0)
!(take &s 0 1)
!(work:view &s)
!(take &s 1 1)
!(bind! &t (work:fork &s))
!(work:view &t)
!(bind! &first (take &s 1))
!(work:view &t)
!(bind! &last (take &s 2))
!(work:view &s)
!(bind! &u (work:transfer &t))
!(take &t 1)
!(work:cancel &t)
!(let* (((Page $xs more) &first) ((Page $ys complete) &last)
        ((Page $both complete) (take &u 3)))
    (Same (== $both (union-atom $xs $ys)) (size-atom $both)))
!(work:view &u)
!(work:freeze &u)
!(work:cancel &s)
!(work:view &s)
!(take &u 1)
!(work:cancel &u)
""")
    if (len(rows) != 17 or rows[0] != rows[3] or rows[5] != rows[6] or rows[7] != rows[11]
            or rows[1:3] != ["[(Page () paused)]", "[(Page () more)]"]
            or rows[4] != "[(Page () paused)]" or rows[8:11] != ["[moved]", "[moved]", "[(Same True 2)]"]
            or rows[12:] != ["[protected]", "[cancelled]", "[cancelled]", "[(Page () complete)]", "[cancelled]"]):
        raise AssertionError(rows)
    for code, expected in [
            ('!(take (quote (NativeHandle "relay-proof-work" 1)) 1)', "ExpectedWorkOwner"),
            ('!(collapse (take &s 1))', "ReadOnlyCollection"),
            ('!(take &s 1 -1)', "ExpectedWorkBudget")]:
        result = run(binary, f"!(bind! &s (transform:frontier {q} 500))\n" + code)
        if len(result) != 1 or expected not in result[0]:
            raise AssertionError((code, result))
    check(binary, f"""
!(bind! &s (transform:frontier {json.dumps(LOOP)} 1000))
!(let* (((Page $a more) (take &s 2 4))
        ((Page $b more) (take &s 1 4)))
   (map-atom (union-atom $a $b) $q (- (size-atom (index-atom $q 5)) 1)))
!(work:cancel &s)
""", "(0 1 2)", "cancelled")


def outcomes(binary):
    # A report is an observation of all terminals, including two distinct
    # branches that later meet. No partial prefix may give a verdict.
    split = """(step one)
(A)
(transform left (take (A)) (make (B)))
(transform right (take (A)) (make (C)))
(transform last (take (B)) (make (D)))"""
    circle = "(step one) (A) (transform again (take (A)) (make (A)))"
    scoped = """(step one)
(native-binder lam)
(A (x. (x x)))
(transform move (take (A $body)) (make (B $body)))"""
    count = 0
    for program in (split, split + "\n(transform join (take (C)) (make (D)))",
                    circle, scoped, "(step one) (A) (A)"):
        text = json.dumps(program)
        for budget in (1, 2, 4, 256):
            for chunk in (1, 3):
                rows = run(binary, f"""
!(transform:outcomes {text} "budget={budget},binders=indices")
!(bind! &front (transform:frontier {text} {budget} Outcomes))
!(work:view &front)
!(take &front 1 0)
!(take &front 0 1)
!(work:view &front)
""" + f"!(take &front 1 {chunk})\n!(work:view &front)\n" * 6)
                reference = read(rows[0])
                end = reference[-1]
                if end[0] != Symbol("explored"):
                    raise AssertionError((program, rows))
                complete = end[3] == (Symbol("finished"), Symbol("true"))
                finished = Symbol("complete" if complete else "incomplete")
                view = read(rows[1])
                if (rows[1] != rows[4] or rows[2:4] != ["[(Page () paused)]", "[(Page () more)]"]
                        or view[0] != Symbol("OutcomeFrontier") or view[2] != 0):
                    raise AssertionError(rows)
                reports = []
                for i in range(5, len(rows), 2):
                    tag, items, status = read(rows[i])
                    prev = view
                    view = read(rows[i + 1])
                    label, terminals, steps, spent, left, reached, state = view
                    if (tag != Symbol("Page") or label != Symbol("OutcomeFrontier") or
                            not prev[2] <= steps <= prev[2] + chunk or spent + left != budget or
                            terminals < prev[1] or reached < prev[5] or spent < prev[3]):
                        raise AssertionError((program, prev, view))
                    if state == Symbol("more"):
                        if items or status != Symbol("paused"):
                            raise AssertionError(("early", program, rows[i]))
                    elif (status != finished or state != finished or reached != end[1][1] or
                          spent != end[2][1] or (prev[-1] == finished and view != prev)):
                        raise AssertionError((program, reference, view))
                    reports.extend(items)
                if reports != [reference]:
                    raise AssertionError((program, reference, reports))
                count += 1
    for text in ("(A)", "(step one) (observe run) (A)", LOOP):
        result, = run(binary, f"!(transform:frontier {json.dumps(text)} 100 Outcomes)")
        if not result.startswith("[(Refused "):
            raise AssertionError(result)
    check(binary, (ROOT / "tests/relay/outcome_visits.metta").read_text(),
          "(Trace 2 True True)", "(Pending 1 1 true)", "(OutcomeFrontier 0 1 1 99 1 complete)",
          "(Page () complete)", "(Page () paused)", "(OutcomeFrontier 1 2 2 98 3 more)",
          "(Report ((accepted) (answer b)) (Unproved 0) (Withheld 0) (Waiting 0))",
          "(Pending 3 2 false)", "(OutcomeFrontier 1 3 2 0 3 incomplete)",
          "(Page () incomplete)", "(Pending budget)", "(Outside budget)",
          "(Outside advances)", "(Page () complete)",
          "(Reading (OutcomeFrontier 1 2 2 98 3 more) ((answer 1) (answer 2)) "
          "(OutcomeFrontier 2 3 3 97 3 complete))",
          *(f"(Reading (OutcomeFrontier 0 2 2 98 4 more) ((answer 2) (answer {n})) "
            "(OutcomeFrontier 2 4 4 96 4 complete))" for n in (4, 5)))
    print(f"PASS: {count} outcome streams with exact charges, budgets, cycles and scoped terms")


def probes(binary):
    # A rejected pair costs real cursor work. In the state observer
    # every n by n attempt still lies within one logical expansion.
    example = ROOT / "benchmarks/relay/join_visits.metta"
    for n in (0, 1, 4, 17, 64):
        steps = 2 * n * n + 3 * n + 3
        # Include the boundaries of packed runs, allowance zero, and
        # both sides of the actual graph publication.
        for at in (0, 1, 8, 511, 512, 513, steps - 1, steps, steps + 1):
            job = subprocess.run([binary, "--quiet", "--lang", "relay", example, str(n), str(at)],
                                 cwd=ROOT, timeout=30, text=True, capture_output=True)
            if job.returncode or job.stderr:
                raise AssertionError((n, at, job.returncode, job.stderr[:180]))
            [row] = job.stdout.splitlines()
            name, cut, end, same, _ = read(row)
            assert name == Symbol("Visits") and same == (Symbol("Same"), Symbol("True")), row
            assert end == (Symbol("ProbeFrontier"), 1, steps, 1, 999999, 1,
                           n + n * n, 0, Symbol("complete")), row
            if at >= steps:
                assert cut == end, row
            else:
                assert cut[:4] == (Symbol("ProbeFrontier"), 0, at, int(at > 0)), row
                assert cut[3] + cut[4] == 1000000 and cut[5] == 1 and cut[-1] == Symbol("more"), row
                assert 0 <= cut[6] <= min(at, n + n*n) and not cut[7], row
    for text in ("(step bag) (A)", "(step one) (observe run) (A)", LOOP):
        result, = run(binary, f"!(transform:frontier {json.dumps(text)} 100 Probes)")
        if not result.startswith("[(Refused "):
            raise AssertionError(result)
    print("PASS: 45 pauses, resumptions and complete postings across rejected joins")


def watched(binary):
    grant = """!(bind! &world (world:recorded (quote ((Active)))))
!(bind! &grant (world:grant &world (quote (Rule (read (Active)) (,)))))
!(bind! &ticket (propose &grant))
"""
    send = "(step one) (A) (transform send (take (A)) (make (B)))"
    for mode, program in (("", LOOP), (" Outcomes", send), (" Probes", send)):
        rows = run(binary, grant + f"""
!(bind! &job (transform:frontier {json.dumps(program)} 2000{mode}))
!(bind! &other (work:fork &job))
!(work:view &job)
!(work:watch &job &grant &ticket)
!(work:watch &job &grant &ticket)
!(work:fork &job)
!(bind! &new (work:transfer &job))
!(take &job 1)
!(work:view &new)
!(take &other 1)
!(world:revoke &world &grant)
!(work:revalidate &new)
!(work:view &new)
!(work:fork &new)
!(work:transfer &new)
!(take &new 3)
!(work:cancel &new)
!(work:cancel &other)
""")
        if (len(rows) != 15 or rows[0] != rows[5] or
                rows[1:5] != ["[watching]", "[protected]", "[protected]", "[moved]"] or
                not read(rows[6])[1] or rows[7:] != ["[revoked]", *(["[(interrupted revoked)]"] * 4),
                    "[(Page () (interrupted revoked))]", "[cancelled]", "[cancelled]"]):
            raise AssertionError(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    ownership(binary)
    outcomes(binary)
    probes(binary)
    watched(binary)
    queries = [
        DIAMOND + "(derivations T (A) ~>* (C))",
        DIAMOND + "(derivations T (A) ~>* (C) (proofs 1))",
        DIAMOND + "(derivations T (A) ~> (C))",
        DIAMOND + "(derivations T (A))",
        HO + "(derivations T (A) ~>* (B))",
        HO + "(derivations T (A) ~> (Box (z. z)))",
        DIAMOND.replace("rewrite", "equation").replace("~>", "=") +
        "(derivations T (A) = (C))",
    ]
    n = 0
    for program in queries:
        for budget in (6, 57, 78, 89, 90, 6000):
            for chunk, size in [(1, 1), (2, 3)]:
                compare(binary, program, budget, chunk, size)
                n += 1
    print(f"PASS: {n} proof streams, split allowances, transfer, fork, cancellation and repeated proofs")


if __name__ == "__main__":
    main()
