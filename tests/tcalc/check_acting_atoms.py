"""Exercise active atoms through both stores and all three MeTTa callers."""
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

from guest_derivations import forms


BREW = "(await (take (water)) (make (tea)))"
BREWER = "(whenever (take (water)) (make (tea)))"
CANCEL = f"(await (take {BREW}) (make (cancelled)))"
START = f"(whenever (take (go)) (make {BREW}))"
ORDER = ("(whenever (a. (k. (clauses (take (order a k)) "
         "(make (await (x. (clauses (take (water a x)) (make (serve a (@apply k x)))))))))))")
REQUEST = "(order rose (v. (tea v))) (water rose hot)"
FRESH = "(whenever (x. (y. (clauses (take (req x)) (make (tag x y))))))"
GUARD = "(await (x. (clauses (take (p x)) (absent (stop x)) (make (q x)))))"
REJECTED = "(await (take (water)) (check (< 2 1)) (make (tea)))"
MALFORMED = "(await (take (water)) (bogus (token)) (make (tea)))"
GATHER = "(await (take (go)) (collect (x. (a x)) $all) (make (list $all)))"
PICK = "(await (x. (r. (clauses (take (box (bag x (@rest r)))) (make (picked x (bag (@rest r))))))))"
MOVE = "(transform advance (take (a $x)) (make (b $x)))"
EXIT = "(transform exit (take (@scope $s (x. (@exit $k)))) (make (* $k)))"
OUTER = '(@scope "T" (z. (@scope "U" (w. (a z)))))'
SHADOW = '(@scope "T" (z. (@scope "U" (z. (a z)))))'
ESCAPE = '(@scope "T" (z. (@exit (@ (wrong z)))))'
SELECT = '''(native-binder lam)
(result-sort "Right" "T")
(congruence "Right" 0 "T")
(result-sort "Left" "T")
(congruence "Left" 0 "T")
(object-signature)
(transform "Select"
 (ports (0 1) (in "T") (out))
 (take (goal (read ("Right" $x)) $k))
 (make (* $k)))'''


def request(value, operation="read"):
    return f'(@scope "T" (z. (goal ({operation} {value}) (@ (ok z)))))'


TAGGED = SELECT.replace('(goal (read ', '(goal ((read "T") ')
LOCAL_STEP = MOVE + " (transform finish (take (b $x)) (make (c $x)))"


def tagged(operation):
    return request('("Right" z)', operation)


OFFERS = [
    # Equal binder trees retain the spelling of their own occurrences.
    (f"{MOVE} (a (u. u)) (a (v. v))", ["(b (u. u)) (b (v. v))"]),
    # Each step changes the live rule while its position can stay fixed.
    ("(await (take (go)) (make (await (take (tok)) (make (ok))))) (go) (tok)", ["(ok)"]),
    ("(await (take (set)) (make (await (take (go)) (absent (stop)) (make (ok))))) "
     "(go) (set) (stop)", ["(await (take (go)) (absent (stop)) (make (ok))) (go) (stop)"]),
    (f'{LOCAL_STEP} (@scope "T" (z. (a z)))', ['(@scope "T" (z. (c z)))']),
    (f'{LOCAL_STEP} (transform late (take (b $x)) (make (d $x))) '
     '(@scope "U" (w. (a w))) (@scope "T" (z. (a z)))',
     [f'(@scope "T" (z. ({x} z))) (@scope "U" (w. ({y} w)))' for x in "cd" for y in "cd"]),
    (f'{MOVE} (transform seal (take (b $x)) (make (@exit (@ (sealed))))) {EXIT} '
     '(@scope "T" (z. (a z))) (await (take (sealed)) (make (shipped)))', ["(shipped)"]),
    (f"{MOVE} {OUTER}", [OUTER.replace("(a z)", "(b z)")]),
    (f"{MOVE} {SHADOW}", [SHADOW.replace("(a z)", "(b z)")]),
    (f'{EXIT} (@scope "T" (z. (@scope "U" (w. (@exit (@ (b z)))))))',
     ['(@scope "T" (z. (b z)))']),
    (f'{EXIT} (@scope "T" (z. (@exit (@ (b good)))))', ["(b good)"]),
    (f"{EXIT} {ESCAPE}", [ESCAPE]),
    # A literal mismatch can be ruled out before lifting the rule.
    # The head of an application is known only after substitution.
    # A mismatch leaves the request at its beta-normal spelling.
    *[(f"{SELECT} {request(t)}", ['(@scope "T" (z. (ok z)))' if good else request('("Left" z)')])
      for t, good in (('("Right" z)', True), ('("Left" z)', False),
                      ('(@apply (x. ("Right" x)) z)', True), ('(@apply (x. ("Left" x)) z)', False))],
    *[(f"{TAGGED} {tagged(op)}", ['(@scope "T" (z. (ok z)))' if good else tagged('(read "U")')])
      for op, good in (('(read "T")', True), ('(read "U")', False),
                       ('(@apply (x. (read "T")) z)', True), ('(@apply (x. (read "U")) z)', False))],
    ("(transform use (take (fire $v $v)) (make (wrong))) (fire (@ (x a)) (@ (x b)))",
     ["(fire (@ (x a)) (@ (x b)))"]),
    ("(transform use (take (fire (w X) $k)) (make (* $k))) (fire (w $a) (@ (x $a)))",
     ["(x X)"]),
    ("(transform use (take (fire (w $v) $k)) (make (pair $v (* $k)))) "
     "(fire (w $a) (@ (x $a))) (mark $a) (transform decide (take (mark X)) (make (decided)))",
     ["(decided) (pair X (x X))"]),
    (f"{GATHER} (go) (a 1) (a 1) (a 3) (b 2)", ["(list (bag 1 1 3)) (a 1) (a 1) (a 3) (b 2)"]),
    (f"{GATHER} (go) (b 2)", ["(list (bag)) (b 2)"]),
    ("(await (take (go)) (collect (x. (a x x)) $rows) (make (collected $rows))) "
     "(go) (a 1 1) (a 2 3)", ["(collected (bag 1)) (a 1 1) (a 2 3)"]),
    ("(await (take (go $k)) (collect (x. (a $k x)) $rows) (make (collected $rows))) "
     "(go 4) (a 4 2) (a 5 3)", ["(collected (bag 2)) (a 4 2) (a 5 3)"]),
    ("(await (take (go)) (count 2 (x. (a x))) (make (done))) (go) (a 2) (a 2)",
     ["(done) (a 2) (a 2)"]),
    (f"{PICK} (box (bag a b c))", ["(picked a (bag b c))", "(picked b (bag a c))", "(picked c (bag a b))"]),
    (f"{PICK} (box (bag a))", ["(picked a (bag))"]),
    (f"{PICK} (box (bag))", [f"{PICK} (box (bag))"]),
    ("(transform pick (take (box (bag $x $x (@rest $r)))) (make (picked $x $r))) (box (bag a b a))",
     ["(picked a (bag b))"]),
    (f"{BREWER} (water) (water)", [f"{BREWER} (tea) (tea)"]),
    (f"{BREW} (water) (water)", ["(tea) (water)"]),
    (f"{BREW} {BREW} (water)", [f"{BREW} (tea)"]),
    (f"{BREW} {BREW} (water) (water)", ["(tea) (tea)"]),
    (f"{START} (go) (water)", [f"{START} (tea)"]),
    (f"{START} (water)", [f"{START} (water)"]),
    (f"{BREW} {CANCEL} (water)", [f"{CANCEL} (tea)", "(cancelled) (water)"]),
    (f"{ORDER} {REQUEST}", [f"{ORDER} (serve rose (tea hot))"]),
    (f"{ORDER} {REQUEST} {REQUEST}", [f"{ORDER} (serve rose (tea hot)) (serve rose (tea hot))"]),
    (f"{FRESH} (req a) (req b)", None),
    ("(whenever (take (req $x)) (make (tag $x $y))) (req a) (req b)", None),
    ("(await (take (go)) (absent (stop $x)) (make (done))) (go) (other)",
     ["(done) (other)"]),
    ("(await (take (go)) (absent (stop $x)) (make (done))) (go) (stop red)",
     ["(await (x. (clauses (take (go)) (absent (stop x)) (make (done))))) (go) (stop red)"]),
    ("(await (take (a $x)) (make (await (take (b $y)) (make (c $x $y))))) (a 1) (b 2)",
     ["(c 1 2)"]),
    ("(await (take (a $x)) (make (await (take (b $x)) (make (c $x))))) (a 1) (b 2)",
     ["(await (take (b 1)) (make (c 1))) (b 2)"]),
    ("(await (x. (clauses (take (go x)) (make (received $u x))))) (go blue) "
     "(pin $u) (transform decide (take (pin $v)) (tell (= $v one)) (make (confirmed)))",
     ["(confirmed) (received one blue)"]),
    ("(transform install (take (go $x)) (make (await (take (b $x $y)) (make (pair $x $y))))) "
     "(go 1) (b 1 4)", ["(pair 1 4)"]),
    ("(transform install (make (await (take (b $x $y)) (make (pair $x $y)))) (take (go $x))) "
     "(go 1) (b 1 4)", ["(pair 1 4)"]),
    ("(await (take (go $x)) (make (f (z. (app $x z))))) (go true)",
     ["(f (z. (app true z)))"]),
    ("(await (take (go $x)) (make (f x $x))) (go true)", ["(f x true)"]),
    (f"{GUARD} (p green) (p red) (stop red)", ["(p red) (q green) (stop red)"]),
    (f"{REJECTED} (water)", [f"{REJECTED} (water)"]),
    (f"{MALFORMED} (water)", [f"{MALFORMED} (water)"]),
    (f"(transform start (take (ready)) (make {BREW})) (ready) (water)", ["(tea)"]),
    (f"(transform chill (take (water)) (make (ice))) {BREW} (water)", ["(tea)", f"{BREW} (ice)"]),
    ("(await (read (gate)) (take (water)) (make (tea))) (gate) (water)", ["(gate) (tea)"]),
    ("(await (count 2 (water)) (take (water)) (make (tea))) (water) (water)", ["(tea) (water)"]),
]


def observe(binary, program, lane, profile=""):
    args = [binary, "--quiet", "--lang"]
    if isinstance(lane, tuple):
        args.extend(["tcalc", *lane, "--profile", profile, "/dev/stdin"])
    else:
        op = "transform" if lane == "relay" else "tcalc"
        prefix = "" if lane == "relay" else "!(import! &self tcalc)\n"
        args.extend([lane, "-e", prefix + f'!({op}:outcomes {json.dumps(program)} "{profile}")'])
    proc = subprocess.run(args, input=program, text=True, capture_output=True, timeout=15)
    if proc.returncode or proc.stderr:
        raise AssertionError((lane, program, proc.stderr[:240]))
    if isinstance(lane, tuple):
        trace = forms(proc.stdout)
    else:
        [trace] = forms(proc.stdout.splitlines()[-1].strip("[]"))
    if (trace[0][0] != "interpretation" or trace[-1][0] != "explored" or
            ("cycle", "false") not in trace[-1]):
        raise AssertionError((lane, program, trace))
    return trace


def run(binary, program, lane, profile=""):
    trace = observe(binary, program, lane, profile)
    if ("finished", "true") not in trace[-1]:
        raise AssertionError((lane, program, trace))
    return trace[1:-1]


def canonical(rows):
    return Counter(tuple(sorted(row, key=repr)) for row in rows)


def verify(binary, lane):
    for source, expected in OFFERS:
        trace = run(binary, "(step one) " + source, lane)
        if any(row[0] != "outcome" for row in trace):
            raise AssertionError((lane, source, trace))
        if expected is not None:
            if canonical(row[1:] for row in trace) != canonical(forms(row) for row in expected):
                raise AssertionError((lane, source, trace))
        else:
            [row] = trace
            tags = {t[1]: t[2] for t in row[1:] if t[0] == "tag"}
            if (len(row) != 4 or forms(FRESH)[0] not in row or set(tags) != {"a", "b"} or
                    len(set(tags.values())) != 2 or not all(v.startswith(("?", "$")) for v in tags.values())):
                raise AssertionError((lane, source, trace))

    for source, index in ((OUTER, 1), (SHADOW, 0)):
        [row] = run(binary, f"(step one) {MOVE} {source}", lane, "binders=indices")
        if row != forms(f'(outcome (@scope "T" (lam (@scope "U" (lam (b ^{index}))))))')[0]:
            raise AssertionError((lane, source, row))
    # Receiver variables add implicit binders. A written index skips
    # these binders, and the next sibling sees only the written scope.
    # Check the scan and the name index, including growth within a receiver.
    for depth in (1, 16, 33):
        last = f"x{depth - 1}"
        source = (f"(pair (await (take (k $x0)) (make (q x0 ^{depth-1} {last} ^0 $x0))) "
                  f"x0 ^{depth-1} {last} ^0)")
        expected = (f"(pair (await (lam (clauses (take (k ^0)) (make (q ^{depth} ^{depth} ^1 ^1 ^0))))) "
                    f"^{depth-1} ^{depth-1} ^0 ^0)")
        for i in reversed(range(depth)):
            source = f"(x{i}. {source})"
            expected = f"(lam {expected})"
        [row] = run(binary, f"(step one) (bundle {source})", lane, "binders=indices")
        if row != forms(f"(outcome (bundle {expected}))")[0]:
            raise AssertionError((lane, depth, row))
    [row] = run(binary, f"(step unique) {MOVE} {OUTER} {OUTER}", lane)
    if row[:2] != ("ambiguous", ("matches", "2")):
        raise AssertionError((lane, row))

    # One live rule becomes many. Their local sorts differ. Growing
    # the rule directory must preserve every occurrence exactly once.
    scopes = " ".join(f'(@scope "S{i}" (z. (a z)))' for i in range(33))
    spawn = f"(await (take (start)) (make {scopes}))"
    [row] = run(binary, f"(step unique) {MOVE} {spawn} (start)", lane)
    if row[:2] != ("ambiguous", ("matches", "33")) or Counter(row[2:]) != Counter(forms(scopes)):
        raise AssertionError((lane, row))

    # Admission and publication normalize the same product. Reuse
    # preserves every cut and each firing still has its own new name.
    repeated = ("(step one) (transform advance (take (a $x)) "
                "(make (b (w. (@apply $x w))) (c $fresh))) (a (u. u)) (a (v. v))")
    # Two beta-normal publications and exhaustion take five work units.
    # A limit of four reaches the last state before checking exhaustion.
    for limit in range(1, 17):
        trace = observe(binary, repeated, lane, f"budget={limit}")
        report = dict(trace[-1][1:])
        if (report["work"] != str(min(limit, 5)) or report["finished"] != str(limit >= 5).lower()
                or (limit >= 4 and report["states"] != "3")):
            raise AssertionError((lane, limit, trace))
        if limit < 5:
            if trace[1:-1]:
                raise AssertionError((lane, limit, trace))
            continue
        [(_, *items)] = trace[1:-1]
        fresh = {x[1] for x in items if x[0] == "c"}
        if (len(items) != 4 or items.count(("b", ("w.", "w"))) != 2 or len(fresh) != 2 or
                not all(x.startswith(("?", "$")) for x in fresh)):
            raise AssertionError((lane, limit, trace))

    # A loose row can unify with the complete receiver. Only the
    # complete row can act. Trying an input must not close the other one.
    closed = "(await (x. (clauses (take (go x)) (make (record x blue)))))"
    loose = closed.replace("blue", "$u")
    trace = run(binary, f"(step one) {closed} {loose} (go 1) (go 2)", lane)
    # Each outcome closes over its own unknown. Printers need not
    # number it the same way across independent alternatives.
    def rename_unknown(term):
        if isinstance(term, tuple):
            return tuple(map(rename_unknown, term))
        return "$u" if term.startswith(("?", "$")) else term

    if canonical(map(rename_unknown, trace)) != canonical(
            forms(f"outcome {loose} (go {i}) (record {3-i} blue)") for i in (1, 2)):
        raise AssertionError((lane, trace))

    # A possible row is neither an empty answer nor a definite member.
    unresolved = "(await (rows. (clauses (take (go)) (collect (x. (a x x)) rows) (make (collected rows)))))"
    original = f"{unresolved} (go) (a 1 $u) (a 2 3)"
    trace = run(binary, f"(step one) {original}", lane)
    if canonical(map(rename_unknown, trace)) != canonical([forms(f"outcome {original}")]):
        raise AssertionError((lane, trace))

    # Replaying a joint step must keep the actual choice of a member.
    for step in ("bag", "round", "maximal", "synchronous"):
        trace = run(binary, f"(step {step}) {PICK} (box (bag a b))", lane)
        if canonical(trace) != canonical([forms(f"outcome (picked {x} (bag {y}))")
                                         for x, y in (("a", "b"), ("b", "a"))]):
            raise AssertionError((lane, step, trace))
    [row] = run(binary, f"(step unique) {PICK} (box (bag a a))", lane)
    if row[:2] != ("ambiguous", ("matches", "2")):
        raise AssertionError((lane, row))

    # An ambiguous one-shot must not consume the receiver twice in
    # a joint firing. A persistent receiver is a shared read.
    water = "(water) (water)"
    for step in ("bag", "round", "maximal", "synchronous"):
        [row] = run(binary, f"(step {step}) {BREW} {water}", lane)
        if row != ("outcome", ("tea",), ("water",)):
            raise AssertionError((lane, step, row))
    [row] = run(binary, f"(step every) {BREW} {water}", lane)
    if row != ("outcome", *forms(f"{BREW} {water}")):
        raise AssertionError((lane, row))
    [row] = run(binary, f"(step every) {BREWER} {water}", lane)
    if row != ("outcome", *forms(f"(tea) (tea) {BREWER}")):
        raise AssertionError((lane, row))
    [row] = run(binary, f"(step unique) {BREW} {water}", lane)
    if row != ("ambiguous", ("matches", "2"), *forms(f"{BREW} {water}")):
        raise AssertionError((lane, row))


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    lanes = ((), ("--space-engine", "native"), ("--space-engine", "native-candidate-exact"),
             ("--num-threads", "2"), "he", "petta", "relay")
    for lane in lanes:
        verify(binary, lane)
    print(f"PASS: {len(OFFERS) + 18} receiver cases, 3 mixed scopes and 16 budgets at each of {len(lanes)} entries")


if __name__ == "__main__":
    main()
