"""Cost of checking the same dependent application in three source forms.

The compact spelling uses solved variables from a Relay query. The expanded
spelling comes from type:elaborate. Every spelling has to pass
the normal public checker and fail at the wrong type. Production includes
reading the query, inference and printing a closed term. The other rows
include reading and checking the recorded terms. Subtracting a run with one
operation removes the fixed prelude. With --region also compare asking
for an indexed transport, publishing it and checking the saved theorem.
With --core include generated proof terms, discovery and article replay.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
import subprocess

from normalize import measure


ROOT = Path(__file__).resolve().parents[2]
PROGRAM = ROOT / "examples/relay/implicit_arguments.metta"
CASES = (
    ("identity", "Clock", "(Ref id tick)", "(Ref id $A tick)", "(Ref id $A tick)"),
    ("nested", "Clock", "(Ref keep (Ref id tick) (Ref id zero))",
     "(Ref keep $A $B (Ref id tick) (Ref id zero))",
     "(Ref keep $A $B (Ref id $A tick) (Ref id $B zero))"),
    ("step", "(Sort 0)", "(Ref can (Ref turns) (Ref is-tock) tick)",
     "(Ref can $S (Ref turns) (Ref is-tock) tick)", "(Ref can $S (Ref turns) (Ref is-tock) tick)"),
)


def run(binary, source):
    result = subprocess.run([str(binary), "--lang", "relay", "-e", source],
                            capture_output=True, text=True, timeout=60, check=True)
    if result.stderr:
        raise ValueError(result.stderr[:160])
    return result.stdout


def spellings(binary, prelude, output, short, query, template):
    def extract(code):
        reply = run(binary, prelude + code)
        line = reply.removeprefix(output)
        if not (line.startswith("[(") and line.endswith(")]\n") and line.count("\n") == 1):
            raise ValueError(f"unreadable elaboration: {line[:160]}")
        return line[1:-2]

    def expand(term):
        return extract(f"!(let (Elaborated $T $term) (type:elaborate {term}) $term)")

    emit = f"!(let (Typed $T) (type:infer {query}) (quote {template}))\n"
    solved = extract(emit)
    expanded = expand(short)
    if "$" in solved or expand(solved) != expanded:
        raise ValueError("the two elaborations differ")
    return emit, {"inferred": short, "solved": solved, "expanded": expanded}


def compare(binary, args, name, prelude, output, workloads, *, include_startup=False):
    for label, body, answer, size in workloads:
        samples = []
        for rep in range(args.repeat):
            pair = {}
            for n in (1, args.checks)[::1 if rep % 2 == 0 else -1]:
                pair[n] = measure(binary, prelude + body * n, output + answer * n)
            work, peak = pair[args.checks]
            sample = ((work - pair[1][0]) / (args.checks - 1), peak)
            samples.append(sample + (pair[1][0],) if include_startup else sample)
        print(name, label, size, *(round(median(xs)) for xs in zip(*samples)), flush=True)


def region_cost(binary, args):
    # The proof is saved as a complete program with both binders and its
    # intended goal. Rechecking it needs the declarations, not a local law.
    clock = PROGRAM.with_name("clock_region.metta").read_text()
    # Keep the actual declarations, openings and dependent question.
    # Leave unrelated normalizations and demonstrations out of startup.
    start = clock.index("(= (carry-tick")
    prelude = clock[:clock.index("(= (reading")] + clock[start:clock.index("!(carry-tick &plain)")]
    declarations = prelude.split("!(bind! &clock", 1)[0].replace(
        "!(import! &self region)",
        "!(import! &self identity (sym))\n!(import! &self set-laws (transport))")
    if "region" in declarations or "&time" in declarations:
        raise ValueError("the receiving program should have only the core declarations")
    output = run(binary, prelude)
    ask = "!(let (Derived $result $p) (carry-tick &time) (car-atom $result))\n"
    emit = ("!(let (Derived (Checked $t) $p) (carry-tick &time) "
            "(source:write metta (quote (Source (Ask (car-atom (type:check $p $t)))))))\n")
    reply = run(binary, prelude + emit).removeprefix(output)
    [saved] = json.loads(reply)
    wrong = saved.replace("(Ref back (idx 0))", "(Refl (idx 0))")
    checked = "[Checked]\n"
    fresh = run(binary, declarations)
    if run(binary, declarations + saved + wrong) != fresh + checked + "[Rejected]\n":
        raise ValueError("the clock proof and its altered neighbour must separate without Time")
    if run(binary, prelude + "!(carry-tick &plain)") != output + "[(Outside different-forms)]\n":
        raise ValueError("expected different index forms in Plain")
    print("case operation request_bytes user_instructions_per_extra_operation batch_peak_KiB "
          "user_instructions_first_including_startup")
    compare(binary, args, "transport", prelude, output, [
        ("derive", ask, checked, len(ask.encode())),
        ("publish", emit, reply, len(emit.encode())),
    ], include_startup=True)
    compare(binary, args, "transport", declarations, fresh,
            [("check", saved, checked, len(saved.encode()))], include_startup=True)
    print("case import user_instructions_including_startup peak_KiB")
    for name in ("identity (cong sym trans)", "set-laws (transport)", "region"):
        source = f"!(import! &self {name})"
        samples = [measure(binary, source, "[()]\n") for _ in range(args.repeat)]
        print("cold", name.split()[0], *(round(median(xs)) for xs in zip(*samples)), flush=True)


def core_cost(binary, args):
    """Use one elaboration and pin each service to the same full claim."""
    example = PROGRAM.with_name("observations") / "core_proofs.metta"
    author = example.read_text().split("!(bind! &answer", 1)[0]
    receiver = "!(import! &self theory)\n"
    applied = "(Ref id zero)"
    take = f"!(let (Elaborated $a $x) (type:elaborate {applied}) (quote (has $x $a)))\n"

    def result(prelude, op):
        reply = run(binary, prelude + op).removeprefix(run(binary, prelude))
        if not (reply.startswith("[(") and reply.endswith(")]\n") and reply.count("\n") == 1):
            raise ValueError(f"expected a single result: {reply[:160]}")
        return reply[1:-2]

    original = result(author, take)
    produce = f"!(let (Certified DependentProofs $full) (prove (quote {applied})) $full)\n"
    supplied = result(author, produce)
    if not original.startswith("(has (App (App ") or not supplied.endswith(original.removeprefix("(has")):
        raise ValueError("the certified term or type changed")
    question = f"!(bind! &q (quote {original}))\n"
    article = result(receiver + question, "!(theory:article (theory:derive Dependent &q 60000))\n")
    compact = result(receiver + question, "!(let (Evidence $n $q $p $v) (theory:shared Dependent &q 60000) $p)\n")
    wrong = supplied.replace("(proof:Initial Here)", "(proof:FalseIntro Here)")
    if wrong == supplied or result(receiver, f"!(theory:check DependentProofs (quote {wrong}) 60000)") != (
            "(NotDerived DependentProofs)"):
        raise ValueError("changing the last argument proof must fail")
    print("case operation bytes user_instructions_per_extra_operation batch_peak_KiB "
          "user_instructions_first_including_startup")
    compare(binary, args, "core", author, run(binary, author), [
        ("export", produce, f"[{supplied}]\n", len(supplied.encode())),
    ], include_startup=True)
    # The receiver reads each saved question once before the timed repetitions.
    for label, saved, op, name in (
            ("discover", "", "theory:check Dependent &q", "Dependent"),
            ("article", article, "theory:replay Dependent &q &proof", "Dependent"),
            ("shared", compact, "theory:replay Dependent &q &proof", "Dependent"),
            ("term", supplied, "theory:check DependentProofs &proof", "DependentProofs")):
        prelude = receiver + ("" if label == "term" else question)
        if saved:
            prelude += f"!(bind! &proof (quote {saved}))\n"
        size = len(saved.encode()) + (0 if label == "term" else len(original.encode()))
        compare(binary, args, "core", prelude, run(binary, prelude), [
            (label, f"!({op} 60000)\n", f"[(Checked {name})]\n", size),
        ], include_startup=True)
        if label in ("article", "shared"):
            prelude += "!(import! &self article)\n"
            convert = "!(let (Certified DependentProofs $x) (article:export Dependent &q &proof 60000) $x)\n"
            compare(binary, args, "core", prelude, run(binary, prelude), [
                (f"from-{label}", convert, f"[{supplied}]\n", size),
            ], include_startup=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--checks", type=int, default=64)
    parser.add_argument("--region", action="store_true", help="include dependent clock transport")
    parser.add_argument("--core", action="store_true", help="include generated proof terms")
    args = parser.parse_args()
    if args.repeat < 1 or args.checks < 2:
        parser.error("use positive repeats and at least two checks")
    binary = args.binary.resolve(strict=True)
    prelude = PROGRAM.read_text() + "\n"
    output = run(binary, prelude)
    print(binary.name, sha256(binary.read_bytes()).hexdigest()[:16], args.repeat, args.checks)
    print("case operation bytes user_instructions_per_extra_operation batch_peak_KiB")
    for name, target, short, query, template in CASES:
        emit, forms = spellings(binary, prelude, output, short, query, template)
        workloads = [("produce", emit, f"[{forms['solved']}]\n", len(emit.encode()))]
        for label, term in forms.items():
            body = f"!(type:check {term} {target})\n"
            answer = f"[(Checked {target})]\n"
            if run(binary, prelude + body + f"!(car-atom (type:check {term} Bool))") != (
                    output + answer + "[Rejected]\n"):
                raise ValueError(f"{name} {label}: incorrect positive or negative judgment")
            workloads.append((label, body, answer, len(term.encode())))
        compare(binary, args, name, prelude, output, workloads)
    if args.region:
        region_cost(binary, args)
    if args.core:
        core_cost(binary, args)


if __name__ == "__main__":
    main()
