"""Check operand assignments when an authored binary operation becomes a collection."""

from itertools import product
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from guest_derivations import display, execute, forms


def term(name, *args):
    return f'("{name}"' + "".join(" " + x for x in args) + ")"


A, B, UNIT, DONE = (term(x) for x in ("A", "B", "Unit", "Done"))


def pair(x, y):
    return term("Pair", x, y)


def join(parts):
    if not parts:
        return UNIT
    return parts[0] if len(parts) == 1 else pair(parts[0], join(parts[1:]))


def box(x):
    return term("Box", f"(v. {x})")


def address(kind, left, right):
    """Expand from the two operand lists, independently of target replay."""
    if kind == "vec":
        return ([len(left)] if left or right else []) + ([len(right)] if right else [])
    if kind == "bag":
        owners = [(x, 1) for x in left] + [(x, 0) for x in right]
        return [i for _, i in sorted(owners, key=lambda row: row[0])] + [1] * len(right)
    # A member occurring on both sides must be retained for the right.
    return [(2 if x in right else 1) if x in left else 0
            for x in sorted(set(left + right))] + [1] * len(set(right))


def digits(claim):
    words = re.findall(r"\(choose ([0-9 ]+)\)", claim)
    assert len(words) <= 1, claim
    return list(map(int, words[0].split())) if words else []


def examples(kind):
    for size in range(4):
        for values in product([A, B], repeat=size):
            for cut in range(size + 1):
                left, right = values[:cut], values[cut:]
                obj = pair(join(left), join(right))
                expected = address(kind, left, right)
                result = term("View", join(left), join(right))
                step = f'(step "T" ("Return" {obj}) {obj} (witness (rewrite "Give" (at) {obj})))'
                width = len(set(values)) if kind == "set" else len(values)
                # The second premise matches an already assembled value.
                # Its order is the receiving order on both sides.
                repeated = [0] * (width - (kind == "bag")) if width > 1 and kind != "vec" else []
                for head, label, end, extra, word in (
                    ("Use", "Forget", DONE, "", expected),
                    ("Expose", "Observe", result, "", expected),
                    ("Call", "Ask", DONE, f" (premises {step})", expected),
                    ("Same", "Twice", DONE, f" (premises {step} {step})", repeated),
                ):
                    yield (f'(prove "T" ("{head}" {obj}) ~> {end} '
                           f'(witness (rewrite "{label}" (at) {end}{extra})))'), word

    for a, b, c in product([A, B, UNIT], repeat=3):
        x, y, z = (() if v == UNIT else (v,) for v in (a, b, c))
        obj = term("Nested", pair(pair(a, b), c))
        yield (f'(prove "T" {obj} ~> {DONE} (witness (rewrite "Outer" (at) {DONE})))',
               address(kind, x + y, z) + address(kind, x, y))

    tagged = term("Tag", "v")
    for x, y in ((B, tagged), (tagged, B), (tagged, tagged), (UNIT, tagged)):
        obj = box(term("Use", pair(x, y)))
        yield (f'(prove "T" {obj} ~> {box(DONE)} (witness (rewrite "Forget" (at 0 0) {box(DONE)})))',
               address(kind, () if x == UNIT else (x,), (y,)))


def check_frames(binary, work, source, opening, programs, profile):
    """Promoting a context to a rule introduces a new step premise."""
    inner = pair(B, A)
    third = term("Tag", B)
    left, right = pair(inner, third), pair(third, inner)
    left_result, right_result = pair(DONE, third), pair(third, DONE)
    scoped = box(pair(pair(term("Tag", "v"), A), B))
    nested = pair(left, UNIT)
    # The inner occurrence uses the outer variable across two new
    # premises. The second premise must reopen both domains in order.
    outer_var = term("Tag", "v")
    def twice(value):
        return box(pair(term("Box", f"(w. {pair(value, B)})"), A))
    examples = [
        (left, left_result, "0", ["OnLeft", "Root"]),
        (right, right_result, "1", ["OnRight", "Root"]),
        (nested, pair(left_result, UNIT), "0 0", ["OnLeft", "OnLeft", "Root"]),
        (scoped, box(pair(DONE, B)), "0 0 0", ["OnLeft", "Root"]),
        (twice(pair(outer_var, A)), twice(DONE), "0 0 0 0 0 0", ["OnLeft", "OnLeft", "Root"]),
    ]
    paths = [f'(prove "T" {x} ~> {y} (witness (rewrite "Root" (at {at}) {y})))'
             for x, y, at, _ in examples]

    def inference(mode, fields, site, parents=""):
        return (f'(inference (sequent {mode} (arguments {fields}) arguments (context)) {site} '
                f'(fresh 0 0) (parents{parents}) (reads) (members))')

    # The proof of ok(B + Unit) uses B and Unit in that order. Its
    # parent and the computation using the tuple need the value B.
    obj = pair(B, UNIT)
    start = term("Tag", pair(obj, A))
    rows = [inference(0, B, 1), inference(0, UNIT, 2), inference(0, obj, 3, " 1 2"),
            inference(0, A, 0), inference(1, f"{obj} {A}", 4, " 3 4")]
    goal = f'(prove "T" {start} ~> {DONE}'
    step = f'{goal} (witness (rewrite "UsingBoth" (at) {DONE} (premises (judgment 1)))))'
    rows.append(f'(computed (sequent 2 (arguments "T" {start} ~> {DONE}) arguments (context)) 5 '
                f'{step} (parents 5))')
    typed = f'{goal} (derivation {" ".join(rows)}))'
    driver = work / "frames.metta"
    for dest, action in [("Flat", "Pack"), ("Wrapped", "Wrap")]:
        claims = paths + ([typed] if dest == "Flat" else [])
        driver.write_text(opening + f'''(= (from-stage) (stage {json.dumps(str(source))} "Frames"))
(= (to-stage) (stage {json.dumps(str(source))} "{dest}"))
''' + "".join(f'!(ind:carry path (from-stage) (LCons (to (to-stage) (extend "{action}")) LNil) '
               f'{claim} LNil "budget={profile}")\n' for claim in claims))
        loaded, *answers = run(binary, driver).splitlines()
        assert loaded == "true" and len(answers) == len(claims), answers
        for i, line in enumerate(answers):
            [row] = forms(line)
            assert row[0] == "Arrived", line
            proof = display(row[-1])
            if i == len(paths):
                receipt = display(row[-1][-1])
                assert '(parents 1 2)' in receipt and '(parents 3 4)' in receipt
                assert digits(receipt) == [0, 1, 1], receipt
                explicit = receipt.replace(" 3 (fresh", f' (instance 3 ("x" {B}) ("y" {UNIT})) (fresh', 1)
                assert explicit != receipt
                wrong = explicit.replace(f'("x" {B})', f'("x" {A})', 1)
                for expected, value in [("checked", receipt), ("checked", explicit), ("invalid", wrong),
                                        ("invalid", receipt.replace("(parents 1 2)", "(parents 2 1)")),
                                        ("invalid", receipt.replace("(parents 3 4)", "(parents 4 3)"))]:
                    [status] = execute(binary, programs[dest], f"(read-judgment {value})", profile)
                    assert status.startswith(f"(judgment-proof {expected}"), (status, value)
                continue
            assert re.findall(r'\(rewrite "([^"]+)"', proof) == examples[i][3], proof
            if i == 0:
                choices = re.findall(r"\(choose ([0-9 ]+)\)", proof)
                assert choices == (["1 1 0 1", "0 1 1"] if dest == "Flat" else ["0", "1"]), proof
            if i == 3:
                assert '(scope (sorts "T") (lam (step "T"' in proof and '^0' in proof, proof
            if i == 4:
                assert '(scope (sorts "T" "T") (lam (lam (step "T"' in proof and '^1' in proof, proof
                wrong_scope = proof.replace('(sorts "T" "T")', '(sorts "T")', 1)
                [bad] = execute(binary, programs[dest], f"(check-proof {wrong_scope})", profile)
                assert bad.startswith("(proof invalid-witness "), (bad, wrong_scope)
            for expected, value in [("checked", proof),
                                    ("invalid-witness", proof.replace('"Root"', '"Observe"'))]:
                [status] = execute(binary, programs[dest], f"(check-proof {value})", profile)
                assert status.startswith(f"(proof {expected} "), (status, value)


def check_packing(binary, directory):
    work = directory / "partitions"
    work.mkdir(exist_ok=True)
    source = Path(__file__).with_name("argument_partitions.module")
    location = json.dumps(str(source))
    library = source.parents[2] / "lib/tcalc_gslt_ind.metta"
    opening = f'!(import! &self {json.dumps(str(library))})\n'
    stages = ("Ordered", "VectorEntry", "Commutative", "BagEntry", "Idempotent", "SetEntry",
              "Claims", "NewClaims", "Renamed", "Frames", "Flat", "Wrapped")
    driver = work / "stages.metta"
    driver.write_text(opening + "".join(compile_theory(source, stage, work / f"{stage}.tcalc") + "\n"
                                          for stage in stages))
    loaded, *lines = run(binary, driver).splitlines()
    assert loaded == "true" and len(lines) == len(stages), lines
    assert all(line.startswith(f'(compiled "{name}" ') for name, line in zip(stages, lines, strict=True)), lines
    programs = {s: (work / f"{s}.tcalc").read_text() for s in stages}
    profile = 500000
    check_frames(binary, work, source, opening, programs, profile)

    def replay(stage, proof, status="checked"):
        [answer] = execute(binary, programs[stage], f"(check-proof {proof})", profile)
        assert answer.startswith(f"(proof {status} "), (stage, proof, answer)

    count = 0
    for kind, first, last, name in (("bag", "Commutative", "BagEntry", "Multiset"),
                                     ("vec", "Ordered", "VectorEntry", "Sequence"),
                                     ("set", "Idempotent", "SetEntry", "Distinct")):
        prelude = opening + f'''(= (start) (stage {location} "{first}"))
(= (finish) (stage {location} "{last}"))
(= (send $cs)
   (case (ind:receipt-action (start) (finish) (extend "{name}") LNil "budget={profile}")
     (((Action $act $src $dst)
       (map-atom $cs $c (collapse (ind:proof-image path $act $src $dst $c "budget={profile}"))))
      ($bad $bad))))
'''
        cases = list(examples(kind))
        for i in range(0, len(cases), 45):
            batch = cases[i:i + 45]
            driver = work / f"{kind}-{i}.metta"
            driver.write_text(prelude + f'!(send ({" ".join(c for c, _ in batch)}))\n')
            loaded, answers = run(binary, driver).splitlines()
            [rows] = forms(answers)
            assert loaded == "true"
            for (claim, expected), [image] in zip(batch, rows, strict=True):
                assert image[0] == "Transported", (kind, claim, image)
                proof = display(image[-1])
                assert digits(proof) == expected, (kind, claim, expected, proof)
                replay(last, proof)
                count += 1
        # The same endpoint admits many addresses. All must appear
        # once, but exactly one is the partition of the given pair.
        for n in range(4):
            items = [term(x) for x in ("A", "B", "Done")[:n]]
            obj = term("Use", term("Items", *items))
            *steps, stop = execute(binary, programs[last], f'(derivations "T" {obj})', profile)
            assert stop.startswith("(derivations complete "), stop
            total = {"bag": 2 ** n, "set": 3 ** n, "vec": n + 1}[kind]
            paths = [tuple(digits(step)) for step in steps]
            assert len(paths) == len(set(paths)) == total, (kind, n, paths)

    # Reordering at a later stage changes the rank of the first operand.
    start = f'(prove "T" ("Use" {pair(B, A)}) ~> {DONE} (witness (rewrite "Forget" (at) {DONE})))'
    [reading, checked] = execute(binary, programs["Commutative"],
        f'(read-proof {start} (citations (selections "Pair")))', profile)
    assert '(ordered 0 ("Pair" ("B") ("A")) (group (0 1)) (group (1 1)))' in reading, reading
    assert checked.startswith("(proof checked "), checked
    query = f'(derive derived ("Use" {pair(B, A)}) {DONE})'
    [receipt] = [row for row in execute(binary, programs["Claims"], query, profile)
                 if row.startswith("(derivation ")]
    driver = work / "carry.metta"
    driver.write_text(opening + f'''(= (first) (stage {location} "Commutative"))
(= (middle) (stage {location} "BagEntry"))
(= (last) (stage {location} "Renamed"))
!(ind:carry path (first) (LCons (to (middle) (extend "Multiset"))
    (LCons (to (last) (extend "Reordered")) LNil)) {start} LNil "budget={profile}")
!(let $stage (gslt:compile-inference-route {location} "Claims" "PackClaims" LNil)
   (gslt:transport-transform-proof $stage {receipt} "budget={profile}"))
''')
    loaded, arrived, derivation = run(binary, driver).splitlines()
    [later], [given] = forms(arrived), forms(derivation)
    assert loaded == "true" and later[0] == "Arrived" and digits(arrived) == [1, 0, 1], arrived
    replay("Renamed", display(later[-1]))
    assert given[0] == "Transported" and digits(derivation) == [0, 1, 1], derivation
    [checked] = execute(binary, programs["NewClaims"], f"(read-judgment {display(given[-1])})", profile)
    assert checked.startswith("(judgment-proof checked "), checked
    # The wrong partition also justifies Done. A rule that exposes
    # the operands distinguishes the two allocations.
    for index in ("0 1 1", "1 0 1"):
        where = f'(at (choose {index}))'
        obj = term("Items", A, B)
        replay("BagEntry", f'(prove "T" ("Use" {obj}) ~> {DONE} (witness (rewrite "Forget" {where} {DONE})))')
        target = term("View", B, A)
        replay("BagEntry", f'(prove "T" ("Expose" {obj}) ~> {target} (witness (rewrite "Observe" {where} {target})))',
               "checked" if index == "0 1 1" else "invalid-witness")
    print(f"Carried {count} ordered matches, nested frames, typed premises and a two-stage route.")
