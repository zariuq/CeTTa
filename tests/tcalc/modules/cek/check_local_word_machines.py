"""Compare emitted Transform beta histories to independent big-step reductions."""

import json
import os
from pathlib import Path
import subprocess
import sys


def app(f, arg):
    return ("App", f, arg)


def lam(body):
    return ("Lam", body)


def shift(term, amount, depth=0):
    if isinstance(term, int):
        return term + amount if term >= depth else term
    if isinstance(term, str):
        return term
    if term[0] == "Lam":
        return lam(shift(term[1], amount, depth + 1))
    return app(shift(term[1], amount, depth), shift(term[2], amount, depth))


def substitute(body, arg, depth=0):
    if isinstance(body, int):
        if body == depth:
            return shift(arg, depth)
        return body - 1 if body > depth else body
    if isinstance(body, str):
        return body
    if body[0] == "Lam":
        return lam(substitute(body[1], arg, depth + 1))
    return app(substitute(body[1], arg, depth), substitute(body[2], arg, depth))


def is_lam(t):
    return isinstance(t, tuple) and t[0] == "Lam"


def evaluate(mode, term, history, budget):
    if not isinstance(term, tuple):
        return term
    if is_lam(term):
        if mode in ("ByName", "ByValue"):
            return term
        return lam(evaluate(mode, term[1], history, budget))

    subsidiary = {
        "Normal": "ByName",
        "HybridNormal": "HeadSpine",
        "HybridApplicative": "ByValue",
    }.get(mode)
    f = evaluate(subsidiary or mode, term[1], history, budget)
    if is_lam(f):
        arg = term[2]
        if mode in ("ByValue", "Applicative", "HybridApplicative"):
            arg = evaluate(mode, arg, history, budget)
        redex = app(f, arg)
        if len(history) == budget:
            raise Pending(redex)
        history.append(redex)
        return evaluate(mode, substitute(f[1], arg), history, budget)

    if subsidiary:
        f = evaluate(mode, f, history, budget)
    arg = term[2]
    if mode not in ("ByName", "HeadSpine"):
        arg = evaluate(mode, arg, history, budget)
    return app(f, arg)


class Pending(Exception):
    pass


def representation(term, swapped):
    if not isinstance(term, tuple):
        return term
    if is_lam(term):
        return lam(representation(term[1], swapped))
    f, a = (representation(t, swapped) for t in term[1:])
    return app(a, f) if swapped else app(f, a)


def source(t):
    if isinstance(t, int):
        return f"#{t}"
    if isinstance(t, str):
        return t
    if is_lam(t):
        return '"Lam"(^. ' + source(t[1]) + ')'
    return '"App"(' + source(t[1]) + ',' + source(t[2]) + ')'


def wire(t):
    if isinstance(t, int):
        return "(bv " + "(s " * t + "z" + ")" * t + ")"
    if isinstance(t, str):
        return "(fv " + json.dumps(t) + ")"
    if is_lam(t):
        return '(ap "Lam" (cell (lam none ' + wire(t[1]) + ') nil))'
    return '(ap "App" (cell ' + wire(t[1]) + ' (cell ' + wire(t[2]) + ' nil)))'


def expected(mode, term, budget, swapped):
    history = []
    try:
        v = evaluate(mode, term, history, budget)
        tag = "tcalc:word-answer"
    except Pending as waiting:
        v = waiting.args[0]
        tag = "tcalc:word-pending"
    events = "LNil"
    for r in reversed(history):
        events = "(LCons " + wire(representation(r, swapped)) + " " + events + ")"
    return "(" + tag + " " + wire(representation(v, swapped)) + " " + events + ")"


def check_shared_beta_requests(binary, root, work, lib, doc, layout, swapped):
    # The second request is a redex under an outer binder. Substitution must
    # lift its argument through the inner lambda. Both requests share one store.
    def encode(term):
        return wire(representation(term, swapped))

    first = encode(app(lam(0), "a"))
    deep = encode(app(lam(lam(1)), 0))
    neutral = encode(app("f", "b"))
    malformed = '(ap "App" nil)'
    named = first.replace("(lam none ", '(lam (some "display") ', 1)
    # A symbolic free-variable payload can be copied by the untyped helper.
    # This request must get its own malformed answer without contaminating
    # either requested source redex.
    bad_value = "(fv nil)"
    bad_subject = encode(app(lam("bad-name"), "a")).replace(encode("bad-name"), bad_value)
    seeds = " ".join(f"(demand w-guest {t})" for t in (first, deep, first, neutral, malformed, named, bad_subject))
    expect_one = f"(answer w-guest {first} {encode('a')})"
    expect_two = f"(answer w-guest {deep} {encode(lam(1))})"
    bad_own = f"(answer w-guest {bad_subject} {bad_value})"
    bad_other = f"(answer w-guest {first} {bad_value})"

    # These probes exercise the physical scope rules on forms outside the
    # lambda guest. They share the same store as the guest's own beta calls.
    def scoped_body(index):
        return f'(mlam (s (s z)) (cell "x" (cell "y" nil)) (ap "Pair" (cell {wire(0)} (cell {wire(index)} nil))))'

    arg = wire("v")
    explicit = f"(sub {wire(1)} {wire(0)})"
    def bag(first, second):
        return f'(coll bag (cell {first} (cell {second} nil)) (some "tail"))'

    scope = [
        ("lift", f"(, z (s z) {scoped_body(2)})", scoped_body(3), scoped_body(2)),
        ("instantiate", f"(, z {arg} {explicit})", f"(sub {arg} {arg})", explicit),
        ("instantiate", f"(, z {arg} {bag(wire(0), wire(2))})",
         bag(arg, wire(1)), bag(arg, wire(2))),
    ]
    seeds += " " + " ".join(f"(demand {rel} {subject})" for rel, subject, _, _ in scope)
    scope_probes = " ".join(
        f"(gslt:member (answer {rel} {subject} {output}) $atoms)"
        for rel, subject, yes, no in scope for output in (yes, no))
    body = f'(format-args "((store set) (step every) {{}} {{}})" ({json.dumps(seeds)} $code))'
    job = (f'!(import! &self {json.dumps(str(lib))})\n'
           f'!(case (tcalc:word-generate {json.dumps(str(doc))} "calculus.Lambda" LNil (strategy "ByName") "Term") '
           '(((tcalc:word-generated $lang $key $sort $code) '
           f'(let* (($text {body}) ($forms (parse $text)) ($result (tcalc:outcomes $forms ""))) '
           '(case (gslt:obs-ran (gslt:tuple-list $result)) '
           '(((Ran $atoms $finished $halt) (let $answers (gslt:obs-answers-of w-guest $atoms) '
           f'(shared $finished (gslt:length $answers) (gslt:member {expect_one} $answers) '
           f'(gslt:member {expect_two} $answers) (gslt:member {bad_own} $answers) '
           f'(gslt:member {bad_other} $answers) {scope_probes}))))))) ($why $why)))\n')
    path = work / f"word-shared-beta-{layout}.metta"
    path.write_text(job)
    result = subprocess.run([binary, path.resolve()], cwd=root, text=True, capture_output=True)
    if result.returncode or result.stdout != "true\n(shared true 3 true true true false true false true false true false)\n":
        raise SystemExit(f"{layout}: shared beta requests: {result.stdout} {result.stderr}")


def check_nested_resume(binary, root, work, lib, doc, layout, swapped):
    # The subsidiary uses ByValue. Its two beta steps consume two units
    # and contract identical redexes at distinct times under nested frames.
    def encode(term):
        return wire(representation(term, swapped))

    def cells(*items):
        tail = "nil"
        for item in reversed(items):
            tail = f"(cell {item} {tail})"
        return tail

    mode = '"HybridApplicative"'
    identity = lam(0)
    inner = app(identity, identity)
    child = app(identity, inner)
    parent = app(child, "a")
    restored = app(identity, "a")
    hole_args = (encode("a"), "hole") if swapped else ("hole", encode("a"))
    hole = f'(ap "App" {cells(*hole_args)})'
    visit = f'(visit {mode} "function")'
    guard = f'(w-guard "unless" "function" "Lam" {visit})'
    suffix = cells(guard, f'(visit {mode} "argument")', "root")
    saved = f'(w-frame {mode} "function" {hole} {suffix} halt)'
    full = "(s (s (s z)))"
    remaining = "(s z)"
    log = cells(encode(inner), encode(inner))
    seed = f'(w-eval {mode} {encode(parent)} halt {full} nil)'
    entry = f'(w-eval "ByValue" {encode(child)} {saved} {full} nil)'
    returned = f'(w-ret {encode(identity)} {saved} {remaining} {log})'
    resumed = f'(w-run {mode} {encode(restored)} {suffix} halt {remaining} {log})'
    done = f'(w-done {encode("a")} {cells(encode(restored), encode(inner), encode(inner))})'
    checks = [
        (entry, True), (returned, True), (resumed, True), (done, True),
        (resumed.replace(f"(w-run {mode}", '(w-run "ByValue"', 1), False),
        (resumed.replace(encode(restored), encode(parent), 1), False),
        (resumed.replace(f"halt {remaining} {log}", f"halt {full} {log}"), False),
        (resumed.replace(f"halt {remaining} {log}", f"halt {remaining} nil"), False),
        (done.replace(cells(encode(restored), encode(inner), encode(inner)), cells(encode(restored), encode(inner))), False),
    ]
    probes = " ".join(f"(gslt:member {atom} $atoms)" for atom, _ in checks)
    def observe(initial, limit, expression):
        installed = f'(format-args "((store set) (step every) {{}} {{}})" ({json.dumps(initial)} $code))'
        return (f'!(case (tcalc:word-generate {json.dumps(str(doc))} "calculus.Lambda" LNil (strategy {mode}) "Term") '
                '(((tcalc:word-generated $lang $key $sort $code) '
                f'(let* (($text {installed}) ($forms (parse $text)) ($result (tcalc:outcomes $forms {json.dumps(limit)}))) '
                f'(case (gslt:obs-ran (gslt:tuple-list $result)) (((Ran $atoms $finished $halt) {expression}))))) '
                '($bad $bad)))\n')

    short_seed = f'(w-eval {mode} {encode(parent)} halt (s (s z)) nil)'
    pending = f'(w-pending {encode(restored)} {log})'
    counts = '(counts (gslt:length (gslt:obs-atoms-of w-done $atoms)) (gslt:length (gslt:obs-atoms-of w-pending $atoms)))'
    job = (f'!(import! &self {json.dumps(str(lib))})\n'
           + observe(seed, "", f'(resume $finished {probes} {counts})')
           + observe(short_seed, "", f'(guest-cut $finished {counts} (gslt:member {pending} $atoms))')
           + observe(seed, "budget=1", f'(work-limit $finished {counts} (word:read-run $atoms $finished))'))
    path = work / f"word-nested-resume-{layout}.metta"
    path.write_text(job)
    result = subprocess.run([binary, path.resolve()], cwd=root, text=True, capture_output=True)
    desired = ("true\n(resume true " + " ".join(str(value).lower() for _, value in checks)
               + " (counts 1 0))\n(guest-cut true (counts 0 1) true)\n(work-limit false (counts 0 0) (tcalc:word-pending native))\n")
    if result.returncode or result.stdout != desired:
        raise SystemExit(f"{layout}: nested resume: expected {desired!r}; got {result.stdout!r} {result.stderr}")

def main():
    binary, work = map(Path, sys.argv[1:])
    binary = binary.resolve()
    root = Path(__file__).resolve().parents[4]
    modes = ["ByName", "ByValue", "HeadSpine", "Applicative", "Normal",
             "HybridNormal", "HybridApplicative"]
    identity = lam(0)
    ra, rb = app(identity, "a"), app(identity, "b")
    delta = lam(app(0, 0))
    grower = lam(app(app(0, 0), 0))
    cases = [
        ("open", "a", 0), ("identity", identity, 0), ("beta", ra, 3),
        ("body", lam(ra), 4), ("neutral", app("f", ra), 4),
        ("hybrid order", app(app("f", lam(ra)), rb), 5),
        ("abstraction order", app(lam(ra), rb), 5),
        ("under binder", app(lam(lam(1)), "a"), 4),
        ("resume", app(app(identity, identity), rb), 6),
        ("avoid capture", lam(app(lam(lam(1)), 0)), 4),
        ("bounded omega", app(lam("a"), app(delta, delta)), 2),
        ("growing application spine", app(grower, grower), 3),
    ]
    original = root / "tests/tcalc/modules/cek/LocalEvaluationWords.module"
    lib = root / "lib/tcalc_gslt_local_words.metta"
    new_source = original.read_text()
    # The declaration text is identical in both layouts. Only the imported
    # presentation moves the function field to the second physical slot.
    for path in ["../control/CallByValue.module", "../control/ShortCircuit.module", "RelocatedCaptures.module"]:
        actual = "ReorderedApplication.module" if path.endswith("CallByValue.module") else path
        new_source = new_source.replace(json.dumps(path), json.dumps(os.path.relpath((original.parent / actual).resolve(), work.resolve())))
    reversed_doc = (work / "ReorderedLocalEvaluationWords.module").resolve()
    reversed_doc.write_text(new_source)
    for layout, doc, swapped in [("original", original, False), ("reordered", reversed_doc, True)]:
        check_shared_beta_requests(binary, root, work, lib, doc, layout, swapped)
        check_nested_resume(binary, root, work, lib, doc, layout, swapped)
        for mode in modes:
            requests = [f'(tcalc:word-run $plan {json.dumps(source(representation(term, swapped)))} {budget})'
                        for _, term, budget in cases]
            # Evaluate the plan once. Each query starts a fresh native Transform store.
            program = (f'!(import! &self {json.dumps(str(lib))})\n'
                       f'!(let $plan (tcalc:word-generate {json.dumps(str(doc))} "calculus.Lambda" LNil '
                       f'(strategy "{mode}") "Term") (case $plan '
                       '(((tcalc:word-generated $lang $key $sort $code) (observations ' +
                       " ".join(requests) + ')) ($bad $bad))))\n')
            path = work / f"word-machine-{layout}-{mode}.metta"
            path.write_text(program)
            result = subprocess.run([binary, path.resolve()], cwd=root, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            answers = [expected(mode, term, budget, swapped) for _, term, budget in cases]
            wanted = "true\n(observations " + " ".join(answers) + ")\n"
            if result.returncode or result.stdout != wanted:
                (work / f"word-machine-{layout}-{mode}.out").write_text(result.stdout + result.stderr)
                offset = len("true\n(observations ")
                for (name, _, _), answer in zip(cases, answers):
                    if not result.stdout.startswith(answer, offset):
                        raise SystemExit(f"{layout} / {mode} / {name}: expected {answer[:220]}, "
                                         f"got {result.stdout[offset:offset+225]} {result.stderr[:120]}")
                    offset += len(answer) + 1
                raise SystemExit(f"{layout} / {mode}: unexpected process status or trailing output")
    print("PASS: nested returns, parent mode, guest budget, repeated redexes and independent native work limit in both layouts")
    print("PASS: mixed well-typed and malformed beta replies, multi-binder lifting, explicit substitution and open bags in both layouts")
    print(f"PASS: {2 * len(modes) * len(cases)} native values, ordered beta histories and budget outcomes")


if __name__ == "__main__":
    main()
