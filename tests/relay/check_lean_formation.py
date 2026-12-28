#!/usr/bin/env python3
"""Replay real Relay declarations, independently varying shapes and typing."""
import argparse
from collections import Counter
from pathlib import Path

from cetta import Engine, Symbol
from cetta.conversion import Formation
from check_lean_induction import ROOT, alterations, articles, pair_projection, panel


def packet(rows, *clients, budget=128):
    return Symbol("Formation"), budget, (Symbol("Declarations"), *rows), *clients


def family_tests():
    for article in articles():
        _, name, (tag, p, k, (ctors, *entries)) = article
        if name == Symbol("Nat"):
            continue  # Nat, zero and succ are the fixed base of this service.
        raw = (Symbol(":"), name, (tag, p, k, (ctors, *(r[:2] for r in entries))))
        yield "bare", packet([raw]), "Formed"
        yield "reported", packet([(Symbol("WithPaths"), raw, article)]), "Formed"
        yield "no-fuel", packet([raw], budget=0), "Unresolved"
        for change, changed, _ in alterations(article):
            if change == "escape":
                continue  # the engine checks the scope before invoking a host
            expected = "BadShape" if change.startswith("path") else "Conflict"
            yield change, packet([(Symbol("WithPaths"), raw, changed)]), expected


def material(article, budget=128):
    _, name, (decl, params, kind, (ctors, *entries)) = article
    bare = (Symbol(":"), name, (decl, params, kind, (ctors, *(r[:2] for r in entries))))
    return (Symbol("MaterialFamily"), budget, (Symbol("WithPaths"), bare, article))


def joint_tests():
    for article in [*articles(), panel()]:
        if article[1] == Symbol("Nat"):
            # The signature receiver already supplies Nat.
            yield "duplicate-base", material(article), "Conflict"
            continue
        yield "joint", material(article), "MaterialFamily"
        yield "joint-no-fuel", material(article, 0), "Unresolved"
        if article[1] == Symbol("Level"):
            changed = pair_projection(article)
            yield "wrong-projection", material(changed), "Unresolved"
            head, n, (tag, row, _) = material(article)
            yield "other-source", (head, n, (tag, row, changed)), "Conflict"
        if article[1] == Symbol("stream::Stream"):
            op, key, (d, n, (pi, small, _), cs) = article
            yield "lowered-sort", material((op, key, (d, n, (pi, small, small), cs))), "TooLarge"


def declarations():
    # Keep path plans unchanged while moving a universe or an index.
    yield "store", "(: Small (Inductive 0 (Sort 0) (Constructors (box (Pi X (Sort 0) Small)))))", "TooLarge"
    yield "function", "(: F (Inductive 0 (Sort 0) (Constructors (f (Pi a (Pi n Nat (Sort 0)) F)))))", "TooLarge"
    yield "pair", "(: D (Inductive 0 (Sort 0) (Constructors (d (Pi p (Sigma A (Sort 0) A) D)))))", "TooLarge"
    yield "index", "(: Counted (Inductive 0 (Pi n Nat (Sort 0)) (Constructors (item (Counted Nat)))))", "Unresolved"
    yield "unknown", "(: Ghost (Inductive 0 (Sort 0) (Constructors (vanish (Pi x Mystery Ghost)))))", "UnknownName"
    yield "negative", "(: X (Inductive 0 (Sort 0) (Constructors (f (Pi a (Pi y X Nat) X)))))", "BadShape"
    yield "nonuniform", "(: X (Inductive 1 (Pi A (Sort 0) (Sort 0)) (Constructors (f (Pi A (Sort 0) (X Nat))))))", "BadShape"
    yield "duplicate", "(: X (Inductive 0 (Sort 0) (Constructors (c X) (c X))))", "Conflict"
    yield "sibling", "(: X (Inductive 0 (Sort 0) (Constructors (c X) (d (Pi t (Id X c c) X)))))", "UnknownName"
    yield "stamp", "(: Nat (Inductive 0 (Sort 0) (Constructors)))", "Conflict"
    yield "self", "(: liar (Opaque Nat (Ref liar)))", "UnknownName"
    yield "domain", "(: d (Definition (Pi x Nat Nat) (fn x (Sort 0) x)))", "Unresolved"
    yield "opaque", "(: wrong (Opaque (Id Nat zero (succ zero)) (Refl zero)))", "Unresolved"
    yield "hidden", "(: hide (Opaque (Pi x Nat Nat) (fn x Nat x)))", "Formed"
    yield "missing-proof", "(: postulate (Opaque Nat))", "Outside"
    for i in range(4):
        for j in range(4):
            goal = f"(: Stored (Inductive 0 (Sort {j}) (Constructors (wrap (Pi T (Sort {i}) Stored)))))"
            yield f"size{i}/{j}", goal, "Formed" if i < j else "TooLarge"
            param = f"(: Arg (Inductive 1 (Pi A (Sort {i}) (Sort {j})) " \
                    f"(Constructors (emptyArg (Pi A (Sort {i}) (Arg A))))))"
            yield f"parameter{i}/{j}", param, "Formed"


def quote(e, code):
    value, = e.eval(f"(quote {code})").to_python()
    return value


def mixed_tests(e):
    _, *rows = e.eval("&whole").to_python()[0]
    good = quote(e, "(Has (Ref latest zero) (Series gauge (succ zero)))")
    use = quote(e, "(Has (Ref retains zero) "
                   "(Id (Series gauge (succ zero)) (Ref latest zero) (Ref latest zero)))")
    wrong = quote(e, "(Has (record gauge zero (ticks zero) (start gauge)) (Series gauge (succ zero)))")
    other = quote(e, "(Has (Ref latest zero) (Series clock (succ zero)))")
    yield "mixed", packet(rows), "Formed"
    yield "mixed-clients", packet(rows, good, use, good), "Checked"
    for i in range(3):
        queries = [good, use]
        queries.insert(i, wrong)
        yield "bad-client", packet(rows, *queries), "Unresolved"
    yield "changed-result", packet(rows, other), "Unresolved"
    yield "removed", packet(rows[:-1], use), "UnknownName"
    yield "reordered", packet(rows[::-1]), "UnknownName"
    yield "unsaturated", packet(rows, quote(e, "(Has depth (Pi n Nat (Reading gauge)))")), "BadShape"
    yield "ref-constructor", packet(rows, quote(e, "(Has (Ref start gauge) (Series gauge zero))")), "BadShape"
    yield "bare-definition", packet(rows, quote(e, "(Has (latest zero) (Series gauge (succ zero)))")), "BadShape"
    # A directly typed constructor must work without the two helpers.
    for n in range(6):
        indices = ["zero"]
        for _ in range(n):
            indices.append(f"(succ {indices[-1]})")
        term = "(start gauge)"
        for i in indices[:-1]:
            term = f"(record gauge {i} (depth {i}) {term})"
        T = f"(Series gauge {indices[-1]})"
        if e.eval(f"(type:check {term} {T})").to_python()[0][0] != Symbol("Checked"):
            raise AssertionError((term, T))
        yield "client", packet(rows[:3], quote(e, f"(Has {term} {T})")), "Checked"
        yield "false-length", packet(rows[:3], quote(e, f"(Has {term} (Series gauge (succ {indices[-1]})))")), "Unresolved"
    # Replace the proof without changing the label, users or declared type.
    tag, label, (opaque, claim, _) = rows[-1]
    stale = (tag, label, (opaque, claim, quote(e, "(fn n Nat (Refl (start gauge)))")))
    yield "new-proof", packet([*rows[:-1], stale], use), "Unresolved"


def program_tests(e):
    e.eval("(import! &self effects (AskFor Program Return))")
    _, row = e.eval("(formation:paths (formation:source (quote (Program))))").to_python()[0]
    # The answer is itself evidence. Pass it on instead of discarding it.
    params = "Nat (fn q Nat (Id Nat q q)) (Id Nat zero zero)"
    for annotation, expected, native in [
            ("(Id Nat zero zero)", "Checked", "Checked"),
            ("(Id Nat (succ zero) (succ zero))", "Unresolved", "Rejected")]:
        term = f"(AskFor {params} zero (fn p {annotation} (Return {params} p)))"
        ty = f"(Program {params})"
        result, = e.eval(f"(type:check {term} {ty})").to_python()
        if result[0] != Symbol(native):
            raise AssertionError((annotation, result))
        yield "continuation", packet([row], quote(e, f"(Has {term} {ty})")), expected


def comparisons(e):
    def compare(bindings, left, right, ty="Nat", *, frozen=(), allowance=256):
        prefix = (Symbol("Declarations"), *(quote(e, src) for src in frozen))
        defs = (Symbol("Declarations"), *(quote(e, src) for src in bindings))
        return (Symbol("CompareDefinitions"), 128, allowance, prefix, defs,
                quote(e, left), quote(e, right), quote(e, ty))

    public = "(: answer (Definition Nat zero))"
    opaque = "(: answer (Opaque Nat zero))"
    another = "(: answer (Opaque Nat (succ zero)))"
    alias = "(: result (Definition Nat (succ (Ref answer))))"
    for first in [public, opaque, another]:
        chain = [first, alias]
        yield "linked", compare(chain, "(Ref result)", "(succ (Ref answer))"), "Agrees"
        yield "visibility", compare(chain, "(Ref result)", "(succ zero)"), (
            "Agrees" if first == public else "Unresolved")
        yield "kept", compare([alias], "(Ref result)", "(succ zero)", frozen=[first]), "Unresolved"
    yield "ill-typed-proof", compare(["(: answer (Opaque Nat Nat))", alias],
                                      "(Ref result)", "(Ref result)"), "Unresolved"
    yield "missing", compare([alias], "(Ref result)", "(Ref result)"), "UnknownName"
    yield "wrong-side", compare([public], "(Ref answer)", "(succ zero)"), "Unresolved"
    # Beta reduction would erase the ill-typed input.
    ignore = "(: ignore (Definition (Pi x Nat Nat) (fn x Nat zero)))"
    yield "ignore", compare([ignore], "(Ref ignore (succ zero))", "zero"), "Agrees"
    yield "erased-bad-argument", compare([ignore], "(Ref ignore Nat)", "zero"), "Unresolved"
    # answer's transparent body costs one; so does each of the
    # two clients and the type. This tests the exact threshold.
    for price in (3, 4):
        yield "boundary", compare([public], "(Ref answer)", "zero", allowance=price), (
            "Agrees" if price == 4 else "ExpansionLimit")
    # Sharing a reference in the input need not make expansion cheap.
    chain = ["(: f0 (Definition (Pi x Nat Nat) (fn x Nat (succ x))))"]
    for i in range(1, 41):
        chain.append(f"(: f{i} (Definition (Pi x Nat Nat) "
                     f"(fn x Nat (Ref f{i-1} (Ref f{i-1} x)))))")
    yield "exponential", compare(chain, "(Ref f40 zero)", "zero"), "ExpansionLimit"


def revision_tests(e):
    # All requests are submitted together, after every live edit.
    # A previous reading is still about its old declaration.
    source = "(formation:source (quote (measurement)))"
    old = None
    for kind, body, expected in [
            ("Definition", "zero", "Agrees"),
            ("Definition", "(succ zero)", "Unresolved"),
            ("Opaque", "zero", "Unresolved"),
            ("Opaque", "(succ zero)", "Unresolved"),
            ("Definition", "zero", "Agrees")]:
        if old is not None:
            e.eval(f"(remove-atom &self (quote {old}))")
            missing, = e.eval(source).to_python()
            if missing != (Symbol("NotSelected"), (Symbol("measurement"),), ()):
                raise AssertionError(missing)
        old = f"(: measurement ({kind} Nat {body}))"
        e.eval(f"(add-atom &self (quote {old}))")
        live, = e.eval("(type:equal Nat (Ref measurement) zero)").to_python()
        want = (Symbol("Equal"), Symbol("Nat")) if expected == "Agrees" else (
            Symbol("Rejected"), Symbol("not-convertible"))
        if live[:2] != want:
            raise AssertionError((old, live))
        defs, = e.eval(source).to_python()
        if defs != (Symbol("Declarations"), quote(e, old)):
            raise AssertionError((old, defs))
        article = (Symbol("CompareDefinitions"), 128, 64, (Symbol("Declarations"),), defs,
                   quote(e, "(Ref measurement)"), Symbol("zero"), Symbol("Nat"))
        yield "revision", article, expected


def computed_fields():
    with Engine(language="relay") as e:
        e.import_("formation")
        e.eval("(import! &self depth)")
        e.eval("(import! &self depth (Depth Halvings half halve halves small-one small-zero))")
        ds, = e.eval("(formation:paths (formation:source (quote (halves half Depth Halvings))))").to_python()
        _, pair, pick, depth, pending = ds
        yield "applied reference", packet(ds[1:], budget=512), "Formed"
        yield "computed index", packet([pair, pick, depth[1], pending[1]], budget=512), "Formed"

        def change(t, fn):
            if t == quote(e, "(Ref half)"):
                return fn
            return tuple(change(x, fn) for x in t) if isinstance(t, tuple) else t

        for fn in (quote(e, "half"), quote(e, "(Ref halves)")):
            report = change(depth[2], fn)
            if report == depth[2]:
                raise AssertionError("index reference not found")
            wrong = depth[:2] + (report,)
            yield "different reference", packet([pair, pick, wrong], budget=512), "Conflict"

        def using(body=pick, row=depth, allowance=1000):
            return Symbol("Using"), allowance, (ds[0], pair, body, row)

        def family(rows):
            return Symbol("MaterialFamily"), 512, rows

        def member(rows, proof, target, visits=100):
            return (Symbol("MaterialMember"), 512, rows, visits, (Symbol("Has"), proof, target))

        # One family, two different transparent index maps.
        opaque = pick[:2] + ((Symbol("Opaque"), *pick[2][1:]),)
        def select(body):
            return pick[:2] + ((pick[2][0], pick[2][1], quote(e, body)),)

        up = select("(fn n (Snd (Ref halves n)))")
        invalid = select("(fn n (Ref halves n))")
        yield "open projection", family(using()), "MaterialFamily"
        yield "other projection", family(using(up)), "MaterialFamily"
        yield "hidden projection", family(using(opaque)), "Outside"
        yield "incorrect projection", family(using(invalid)), "Unresolved"
        yield "no expansion", family(using(allowance=0)), "ExpansionLimit"
        yield "missing expansion bound", family(ds[:4]), "Outside"

        short = quote(e, "(halve (succ zero) zero small-one)")
        long = quote(e, "(halve (succ zero) (succ zero) (halve zero zero small-one))")
        bad = quote(e, "(halve (succ zero) zero small-zero)")
        a = quote(e, "(Depth (succ (succ (succ zero))) (succ zero))")
        b = quote(e, "(Depth (succ (succ (succ zero))) (succ (succ zero)))")
        for method, proof, answer in ((pick, short, a), (up, long, b)):
            for term, goal in ((short, a), (long, b), (bad, a), (short, b), (long, a)):
                expected = "MaterialMember" if (term, goal) == (proof, answer) else "WitnessMismatch"
                yield "same fields", member(using(method), term, goal), expected
        yield "projection hidden", member(using(opaque), short, a), "Outside"
        yield "annotation not erased", member(using(), (Symbol("Ann"), b, short), a), "Outside"
        yield "partial constructor", member(using(), short[:-1], a), "BadShape"
        yield "argument as goal", member(using(), short, short), "Outside"
        yield "unexpanded", member(using(allowance=0), short, a), "ExpansionLimit"
        yield "undeclared", member(using(), Symbol("new-base"), a), "UnknownName"
        yield "no family", member(depth, short, a), "UnknownName"
        # This term executes eight setup nodes and six per successor.
        yield "one visit short", member(using(), short, a, 25), "IndexLimit"
        yield "exact visit budget", member(using(), short, a, 26), "MaterialMember"

        # Check the proof that a live computation kept while paused.
        work, = e.eval("(depth:resume (depth:start 65) 2)").to_python()
        tag, n, rest, count, trace = work
        if tag != Symbol("Prefix") or rest != quote(e, "(succ " * 16 + "zero" + ")" * 16):
            raise AssertionError(work)
        result = quote(e, "Halvings"), n, rest, count
        rows = using(row=pending)
        cost = (8 + 6 * 65) + (8 + 6 * 32)
        yield "paused", member(rows, trace, result, cost), "MaterialMember"
        yield "spent visits", member(rows, trace, result, cost - 1), "IndexLimit"
        yield "changed meaning", member(using(up, pending), trace, result, 1000), "WitnessMismatch"
        yield "wrong remainder", member(rows, trace, (result[0], n, n, count), 1000), "WitnessMismatch"

        # Both subtrees must check at the specified, different indices.
        split = quote(e, """(: Split (Inductive 0 (Pi i Nat (Sort 0))
            (Constructors (left-leaf (Pi n Nat (Split n))) (right-leaf (Pi n Nat (Split n)))
              (fork-at (Pi i Nat (Pi l (Split i) (Pi r (Split (succ i)) (Split i))))))))""")
        goal = quote(e, "(Split zero)")
        for left, right in (("left-leaf", "right-leaf"), ("right-leaf", "left-leaf")):
            for x, y, expected in (("zero", "(succ zero)", "MaterialMember"),
                                   ("zero", "zero", "WitnessMismatch"),
                                   ("(succ zero)", "(succ zero)", "WitnessMismatch")):
                word = quote(e, f"(fork-at zero ({left} {x}) ({right} {y}))")
                yield "two branches", member(split, word, goal, 0), expected


def coupled_edits():
    # Keep one literal constructor expression while the two programs
    # move independently. Expected answers come from integer arithmetic.
    with Engine(language="relay") as e:
        e.load(ROOT / "examples/relay/measurement_revision.metta")
        e.import_("formation")
        for sender, si in (("one", 1), ("two", 2)):
            for receiver, ri in (("one", 1), ("two", 2)):
                block, = e.eval(f"""(let (Answers ($all))
                    (module:query (route-module {sender} {receiver}) (quote (type:declarations)))
                    (formation:project $all (quote (provide expectIndex Route))))""").to_python()
                for n in (0, 3, 5):
                    raw = "(succ " * n + "zero" + ")" * n
                    root = quote(e, f"(finish {raw} (entry {raw}))")
                    leaf = quote(e, f"(entry {raw})")
                    for term, k, holds in ((root, n, si == ri), (root, n+1, False),
                                           (leaf, n+1, si == 1), (leaf, n+2, si == 2)):
                        result = quote(e, "(Route " + "(succ " * k + "zero" + ")" * k + ")")
                        article = (Symbol("MaterialMember"), 256, (Symbol("Using"), 512, block),
                                   128, (Symbol("Has"), term, result))
                        yield "coupled edits", article, "MaterialMember" if holds else "WitnessMismatch"


def indexed_by_lists():
    with Engine(language="relay") as e:
        e.import_("formation")
        e.eval("(import! &self lists (List cons nil))")
        e.eval("(import! &self occurs (Occurs))")
        block, = e.eval("(formation:paths (formation:source (quote (List Occurs))))").to_python()
        _, first, second = block
        joint = Symbol("MaterialFamily"), 256
        yield "after list", (*joint, block), "MaterialFamily"
        yield "without list", (*joint, second), "UnknownName"
        yield "reordered import", (*joint, (block[0], second, first)), "UnknownName"
        yield "missing paths", (*joint, (block[0], first[1], second[1])), "MaterialFamily"
        # This is a legitimate datatype with compatible nil and cons.
        # It isn't the list basis: it has an additional inhabitant.
        other = quote(e, """(: List (Inductive 1 (Pi A (Sort 0) (Sort 0)) (Constructors
             (nil (Pi A (Sort 0) (List A)))
             (cons (Pi A (Sort 0) (Pi x A (Pi t (List A) (List A)))))
             (extra (Pi A (Sort 0) (List A))))))""")
        yield "more constructors", packet([other, second[1]]), "Formed"
        yield "different basis", (*joint, (block[0], other, second)), "Outside"
        yield "changed source", (*joint, (block[0], (first[0], other, first[2]), second)), "Conflict"


def declared_clients():
    """Compare two written motives at the declared family. Check the
    requested syntax of automatic insertion here, before asking the
    formation reader about the independently stated mathematical goals."""
    low = "(Id (Sort 0) Nat Nat)"
    wide = "(Id (Sort 1) Nat Nat)"
    lift = "(J (Sort 0) Nat (fn z (fn r (Id (Sort 1) Nat z))) (Refl Nat) Nat p)"
    branch = f"(branch {lift} (succ zero) (fn k Nat (reply {lift} k)))"
    targets = {
        "leaf": (f"(reply {lift} zero)", f"(Protocol {lift})"),
        "branch": (branch, f"(Protocol {lift})"),
        "sigma": (f"(Pair {lift} {branch})", f"(Sigma q {wide} (Protocol q))"),
    }
    with Engine(language="relay") as e:
        e.load(ROOT / "examples/relay/indexed_protocol.metta")
        e.eval("(import! &self interface)")
        e.eval("(import-as! &self mathematics math)")
        e.eval("(bind! &module (math:freeze))")
        e.eval("(import! &self formation)")
        block, = e.eval("(formation:source (quote (Protocol)))").to_python()
        mode = (Symbol("Levels"), 512, 0, 3, 3)
        for label, (body, family) in targets.items():
            t = quote(e, f"(Has (fn p {low} {body}) (Pi p {low} {family}))")
            actual, = e.eval(f"""(let (Translation $k $slots $src $target $article)
                         (interface:translate-one &module &src-{label} 2000000) $target)""").to_python()
            if actual != t:
                raise AssertionError((label, actual, t))
            orig, = e.eval(f"&src-{label}").to_python()
            written, = e.eval(f"&dst-{label}").to_python()
            for case, verdict in [(t, "Checked"), (orig, "Unresolved"), (written, "Checked")]:
                yield "interface-" + label, (Symbol("Formation"), mode, block, case), verdict
            if orig[2] != t[2]:
                for bad in [(t[0], t[1], orig[2]), (t[0], orig[1], t[2])]:
                    yield "stale-" + label, (Symbol("Formation"), mode, block, bad), "Unresolved"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_formation.lean"]
    checks = list(family_tests())
    checks.extend(joint_tests())
    checks.extend(indexed_by_lists())
    checks.extend(coupled_edits())
    checks.extend(computed_fields())
    checks.extend(declared_clients())
    with Engine(language="relay") as e:
        reader = Formation(e, command, "formation", cwd=args.lean_project, timeout=180)
        if (reader._accept((Symbol("Formation"),), "MaterialFamily")
                or reader._accept((Symbol("MaterialFamily"),), "Formed")):
            raise AssertionError("a single judgment cannot discharge the combined request")
        for request in ("Formation", "MaterialFamily", "MaterialMember"):
            for answer in ("Checked", "MaterialFamily", "MaterialMember", "WitnessMismatch", "IndexLimit"):
                appropriate = {"Checked": "Formation", "MaterialFamily": "MaterialFamily"}.get(
                    answer, "MaterialMember")
                if reader._accept((Symbol(request),), answer) != (request == appropriate):
                    raise AssertionError((request, answer))
        seen = e.load(ROOT / "examples" / "relay" / "family_review.metta").to_python()
        if (seen[-7] != Symbol("Formed") or seen[-4] != Symbol("Checked")
                or seen[-2:] != [Symbol("Agrees"), Symbol("Unresolved")]):
            raise AssertionError(seen)
        checks.extend(mixed_tests(e))
        checks.extend(program_tests(e))
        checks.extend(comparisons(e))
        checks.extend(revision_tests(e))
        for label, src, want in declarations():
            checks.append((label, packet([quote(e, src)]), want))
        verdict, = reader.verify(e, [case for _, case, _ in checks]).to_python()
        if verdict[:2] != (Symbol("Audited"), "formation") or len(verdict[2]) != len(checks):
            raise AssertionError(str(verdict)[-400:])
        counts = Counter()
        revisions = []
        for (label, case, want), receipt in zip(checks, verdict[2]):
            if receipt[-1] != Symbol(want):
                raise AssertionError((label, want, receipt, case))
            counts[want] += 1
            if label == "revision":
                revisions.append(receipt[1])
        if len(set(revisions)) != 4 or revisions[0] != revisions[-1]:
            raise AssertionError(("receipts should identify content, not live grants", revisions))
        before = reader.invocations
        bad = packet([quote(e, "(: d (Definition Nat zero))")],
                     (Symbol("Has"), (Symbol("idx"), 0), Symbol("Nat")))
        err, = reader.verify(e, [bad]).to_python()
        if err[-1] != Symbol("IllScopedTerm") or reader.invocations != before:
            raise AssertionError(err)
        ask = '(formation:check-all host:formation "formation" 128 &whole ' \
              '(quote ((Has (Ref latest zero) (Series gauge (succ zero))) ' \
              '(Has (Ref latest (succ zero)) (Series gauge (succ zero))))))'
        live, = e.eval(ask).to_python()
        if live[:2] != (Symbol("Audited"), "formation") or live[2][0][-1] != Symbol("Checked"):
            raise AssertionError(live)
        material_ask = '(formation:material host:formation "formation" 128 Program)'
        e.eval("(import! &self lists (List))")
        e.eval("(import! &self occurs (Occurs))")
        indexed = '(formation:material host:formation "formation" 256 (After List Occurs))'
        seen, = e.eval(indexed).to_python()
        if seen[:2] != (Symbol("Audited"), "formation") or seen[2][0][-1] != Symbol("MaterialFamily"):
            raise AssertionError(seen)
        live, = e.eval(material_ask).to_python()
        if live[:2] != (Symbol("Audited"), "formation") or live[2][0][-1] != Symbol("MaterialFamily"):
            raise AssertionError(live)
        e.eval("(import! &self depth (Depth half halve halves small-one))")
        proof_ask = """(formation:member host:formation "formation" 512
          (Using 1000 (halves half Depth)) 26 (quote (halve (succ zero) zero small-one))
          (quote (Depth (succ (succ (succ zero))) (succ zero))))"""
        checked, = e.eval(proof_ask).to_python()
        if checked[:2] != (Symbol("Audited"), "formation") or checked[2][0][-1] != Symbol("MaterialMember"):
            raise AssertionError(checked)
        reader.withdraw()
        if e.eval(proof_ask).to_python() != [Symbol("Unavailable")]:
            raise AssertionError("witness review after withdrawal")
        if e.eval(material_ask).to_python() != [Symbol("Unavailable")]:
            raise AssertionError("joint reading after withdrawal")
        if e.eval(ask).to_python() != [Symbol("Unavailable")]:
            raise AssertionError("review after withdrawal")
        print("PASS signature formation:", dict(counts), "scope, live batch and withdrawal")


if __name__ == "__main__":
    main()
