"""Data calls into installed dialect libraries and witnessed module steps."""
import argparse
import json
from pathlib import Path

from check_dialects import MODES, ROOT, expect, parse_sexprs, render, run

IMPORT = "!(import! &self (library receiver))\n"
FULL = (ROOT / "tests/tcalc/modules/gslt/FullLambda.module").read_text()
IDENTITY = '"App"("Lam"(^x.x),"Ok")'
TOOL = ROOT / "tools/module_steps.metta"


def libraries(binary):
    [pairs] = run(binary, "petta", """!(import! &self (library lib_combinatorics))
!(choose2l (4 2 2 1))""")
    expect("direct PeTTa", pairs, "((4 2) (4 2) (2 2) (4 1) (2 1) (2 1))")
    [div] = run(binary, "he", """!(import! &self (library math))
!(let* (($q (math.floor-div -23 5)) ($r (math.floor-mod -23 5))) (DivMod $q $r))""")
    expect("direct HE", div, "(DivMod -5 2)")
    for lang in MODES:
        example = ROOT / "examples/relay/observations/library_calls.metta"
        expect(lang, run(binary, lang, example), ["((1 1) (1 4) (1 4))", "(Pairs ())",
               div, "(Outside data)", "(DivMod 1 3)", "local",
               "(Answers (EqVerified EqRejected EqRejected))"])
        rows = run(binary, lang, IMPORT + """
(= (choose2l $xs) mine)
(= (math.floor-div $x $y) mine)
(= (receive $topic $data) mine)
(= (DivMod $q $r) forged)
!(receiver:ask (petta combinatorics) pairs (4 2 2 1))
!(receiver:ask (he division) divmod (-23 5))
!(receiver:ask (petta combinatorics) pairs (1 $x))
!(receiver:ask (petta combinatorics) pairs ((+ 3 4) 8))
!(receiver:ask (petta combinatorics) pairs (+ 1 2))
!(receiver:ask (he division) divmod (7 0))
!(receiver:ask (he division) other (4 5))
!(receiver:ask (he combinatorics) pairs (1 2))
!(receiver:ask (petta division) divmod (1 2))
!(receiver:ask (petta combinatorics) pairs (1 2))
!(math.floor-div 5 2)
!(choose2l (1 1 4))
!(+ 40 2)""")
        expect(lang, rows, [pairs, div, "(Outside data)", "(Outside data)", "(Outside data)",
                            "(Outside divisor)", "(Outside operation)", "(Outside receiver)",
                            "(Outside receiver)", "((1 2))", "mine", "mine", "42"])

    # The reader contains a context-owned integer, even below a data
    # constructor. Neither receiver may rebuild it as a bare number.
    rows = run(binary, "relay", IMPORT + """
!(bind! &read (transform:frontier "(step one) (Alive)" 10 Outcomes))
!(let $r &read (receiver:ask (he egraph) batch ((Explain (box $r) (box $r)))))
!(let $r &read (receiver:ask (petta combinatorics) other ($r)))
!(receiver:ask (he egraph) batch ((Explain (box 1) (box 1))))
!(receiver:ask (petta combinatorics) other (1))
!(work:view &read)
!(work:cancel &read)""")
    expect("reader stays local", rows, ["(Outside data)", "(Outside data)",
           "(Answers ((EqProof ((refl (box 1))) 0)))", "(Outside operation)",
           "(OutcomeFrontier 0 0 0 10 1 more)", "cancelled"])


def equality_evidence(binary):
    # A fresh process receives the proof alone. Both the tag and the
    # unevaluated application must match the receiving assumptions.
    for sender, reader in zip(MODES, MODES[1:] + MODES[:1]):
        [answer] = run(binary, sender, IMPORT + """
!(receiver:ask (he egraph) batch
    ((Assume t (+ 3 4) Seven) (Explain (box (+ 3 4)) (box Seven))))""")
        [(tag, (proof,))] = parse_sexprs(answer)
        expect(sender, [render(tag), render(proof[0])], ["Answers", "EqProof"])
        check = f"(Check (box (+ 3 4)) (box Seven) {render(proof)})"
        rows = run(binary, reader, IMPORT + f"""
(=e red crimson)
!(receiver:ask (he egraph) batch
    (Push (Assume t (+ 3 4) Seven) {check} Pop {check}
     Push (Assume t 7 Seven) {check} Pop
     (Assume other (+ 3 4) Seven) {check}))
!(receiver:ask (he egraph) batch ((Explain red crimson) (Explain (+ 3 4) Seven)))
!(receiver:ask (he egraph) batch ((Explain $x 7)))
!(let $s (new-space) (receiver:ask (he egraph) batch ((Explain (box $s) (box $s)))))
!(receiver:ask (he egraph) batch (Pop))
!(receiver:ask (he egraph) batch ((Assume t a b) (Assume t b c)))""")
        expect((sender, reader), rows, [
            "(Answers (EqVerified EqRejected EqRejected EqRejected))",
            "(Answers (NoEquality NoEquality))", "(Outside data)", "(Outside data)",
            "(Outside UnbalancedScope)", "(Outside DuplicateAssumption)"])

        # A claim can survive losing its first proof. Neither old proof
        # becomes usable just because a third route establishes it again.
        routes = run(binary, reader, IMPORT + """
!(let* (((Answers ($via-b)) (receiver:ask (he egraph) batch
           ((Assume ab a b) (Assume bd b d) (Explain a d))))
        ((Answers ($via-c)) (receiver:ask (he egraph) batch
           ((Assume ac a c) (Assume cd c d) (Explain a d)))))
    (receiver:ask (he egraph) batch
      (Push (Assume ac a c) (Assume cd c d)
         (Check a d $via-b) (Check a d $via-c)
       Pop (Explain a d)
       (Assume ad a d) (Check a d $via-b) (Check a d $via-c) (Explain a d))))""")
        expect(reader, routes, ["(Answers (EqRejected EqVerified NoEquality EqRejected "
                                "EqRejected (EqProof ((hyp ad a d)) 0)))"])


def keyed_calls(binary):
    # The producer, consumer and checker are separate processes. The only
    # state they share is the source, claim and proofs in these messages.
    source = "(Source (Record (: score (Definition (Pi (Sigma Nat Nat) Nat) (Lam (succ (Fst (idx 0))))))))"
    view = "(View (Sigma Nat Nat) Nat (Lam (Fst (idx 0))) Nat (Ref score))"
    proof = """(fn x (fn y (fn same
                  (J Nat (Fst x)
                    (fn k (fn h (Id Nat (succ (Fst x)) (succ k))))
                    (Refl (succ (Fst x))) (Fst y) same))))"""
    inputs = "((Pair 1 4) (Pair 1 9) (Pair 2 4))"
    revised = source.replace("Fst", "Snd")
    example = ROOT / "examples/relay/observations/keyed_calls.metta"

    def ask(lang, theory, request):
        [reply] = run(binary, lang, IMPORT + f"!(receiver:ask mathematics {theory} {request})")
        return reply

    # Carry the actual inductive definitions and the checked statement.
    # This includes the caller's arithmetic and proofs from the set library.
    doc, question, certificate, terms, subset, fresh = run(binary, "relay", """
!(include "examples/relay/observations/list_views.metta")
!(import! &self family)
!(bind! &items (quote ((Cons 1 Nil) (Cons 2 Nil) Nil (Cons 1 Nil))))
!(bind! &excerpt (family:excerpt &m &width-law &items))
!(module:inspect &m)
!(let $v &width-view $v)
!(let $p &width-law $p)
!(let $xs &items $xs)
!(let (Excerpt $doc $_) &excerpt $doc)
!(let (Excerpt $_ $law) &excerpt $law)""")
    if len(subset) >= len(doc) or fresh == certificate:
        raise AssertionError("declaration projection did not produce a smaller, separately judged theory")
    sent = f"{question} {certificate} {terms}"
    saved = ask("petta", doc, f"(Batch {sent})")
    [(tag, status, rows)] = parse_sexprs(saved)
    expect("lengths", [render(tag), render(status), *[render(row[0]) for row in rows]],
           ["Batch", "Shared", "Computed", "Reused", "Computed", "Reused"])
    expect("length via HE", ask("he", doc, f"(Replay {sent} {saved})"), "Replayed")
    expect("lengths via Relay", ask("relay", doc, f"(Batch {sent})"), saved)
    selected = f"{question} {fresh} {terms}"
    for dialect in MODES:
        expect(dialect, ask(dialect, subset, f"(Batch {selected})"), saved)
        priced = ask(dialect, subset, f"(PricedBatch {selected} (Prices 4 1 10 1 1))")
        expect(dialect, priced, f"(Decision (Inspected 2 4 40 28) {fresh} {saved})")
        proposed = f"{question} (Try (Ref double-same) (Levels 0 0 0)) {terms}"
        expect(dialect, ask(dialect, subset, f"(PricedBatch {proposed} (Prices 4 1 10 1 1))"), priced)
        declined = ask(dialect, subset, f"(PricedBatch {selected} (Prices 22 1 10 1 1))")
        [(decision, why, original, direct)] = parse_sexprs(declined)
        expect(dialect, render(original), fresh)
        expect(dialect, (render(decision), render(why), render(direct[1])),
               ("Decision", "(Skip 40 40)", "(Direct Price)"))
        expect(dialect, ask(dialect, subset, f"(Replay {selected} {render(direct)})"), "Replayed")
        expect(dialect, ask(dialect, subset, f"(Replay {sent} {saved})"), "(Refused batch)")
        expect(dialect, ask(dialect, subset, f"(Replay {selected} {saved})"), "Replayed")
    expect("input declarations", run(binary, "relay", Path(__file__).with_name("keyed_inputs.metta")), [
        "(Received True Shared (Computed Reused Computed Reused Reused) Replayed ChangedSignature)",
        "OpenQuery", "Withheld", "NotSelected", "Residual", "Checked",
        "(Read 3 Replayed (Refused batch) (Computed Reused))", "(Direct NoProof)",
        "(Bounds Checked Shared (Computed Computed) (Pending 0))",
        "(Bounds Checked Shared (Computed Reused) Replayed)",
        "(DirectReplay (Skip 2 10) Try (Pending 0))",
    ])

    for a, b, c in zip(MODES, MODES[1:] + MODES[:1], MODES[2:] + MODES[:2], strict=True):
        expect(a, run(binary, a, example), ["(Seen Shared (Computed (succ (succ zero))) "
                                            "(Reused (succ (succ zero))) (Computed (succ (succ (succ zero)))) Replayed)"])
        law = ask(a, source, f"(Respects {view} {proof} (Levels 0 0 0))")
        batch = ask(b, source, f"(Batch {view} {law} {inputs})")
        [(tag, status, rows)] = parse_sexprs(batch)
        expect(b, (render(tag), render(status), [render(row[0]) for row in rows]),
               ("Batch", "Shared", ["Computed", "Reused", "Computed"]))
        replay = f"(Replay {view} {law} {inputs} {batch})"
        expect(c, ask(c, source, replay), "Replayed")
        expect(c, ask(c, revised, replay), "(Refused batch)")
        wrong = batch.replace("(Reused (Pair 1 9) (succ (succ zero))", "(Reused (Pair 1 9) zero")
        expect(c, ask(c, source, f"(Replay {view} {law} {inputs} {wrong})"), "(Refused 1)")
        expect(c, ask(c, source, replay), "Replayed")
        expect(a, run(binary, a, IMPORT + """
!(receiver:ask mathematics (Source (Ask (println! bad))) (Batch X Y Z))
!(receiver:ask mathematics (Source (Record (= (call 2) 7))) (Batch X Y Z))
!(receiver:ask mathematics (Source (Record (: score (Definition Nat Nat)))) (Batch X Y Z))
!(receiver:ask mathematics (Source) (Batch (View Nat Nat (Lam (idx 0)) Nat (Lam (idx 0))) NoProof ($x)))
!(receiver:ask mathematics (Source) (Ask (unused)))"""),
               ["(Outside declarations)"] * 3 + ["(Outside data)", "(Outside question)"])


def caller_equations(binary):
    # Literal and equational reads coexist on the same live Space. The
    # library call sees its own definitions, then the host can revise its own.
    for lang in ("he", "petta"):
        yes, no = ("True", "False") if lang == "he" else ("true", "false")
        observed = run(binary, lang, """!(import! &self (library receiver))
(=e red crimson)
(item crimson)
!(match &self (item red) plain)
!(eq:match &self (item red) by-equality)
!(eq:same &self red crimson)
!(== (box red) (box crimson))
!(eq:same &self (box red) (box crimson))
!(receiver:ask (petta combinatorics) pairs (1 1 4))
!(match &self (item $x) (raw $x))
!(remove-atom &self (=e red crimson))
!(eq:same &self red crimson)
!(eq:match &self (item red) stale)""")
        expect(lang, observed, ["by-equality", yes, no, yes, "((1 1) (1 4) (1 4))",
                               "(raw crimson)"] + ([yes] if lang == "petta" else []) + [no])
        # A new rule on an alias changes the original's observable successors.
        smaller = run(binary, lang, """
(= (smaller Stop) (empty))
(= (smaller Once) Stop)
(= (smaller Pair) Stop)
(= (smaller Pair) Once)
(=e Pair Alias)
!(collapse (smaller Alias))
!(add-atom &self (= (smaller Alias) Alias))
!(collapse (smaller Pair))
!(remove-atom &self (= (smaller Alias) Alias))
!(collapse (smaller Alias))""")
        edit = [yes] if lang == "petta" else []
        expect(lang, smaller, ["(Stop Once)"] + edit + ["(Stop Once Alias)"] + edit + ["(Stop Once)"])


def request(source, subject, budget=1000, name="FullLambda", sort="Term"):
    return (f'!(receiver:ask (petta module) {json.dumps(name)} '
            f'(Outgoing {json.dumps(source)} {json.dumps(sort)} {json.dumps(subject)} {budget}))')


def edges(row, status="Complete"):
    [result] = parse_sexprs(row)
    expect(row, render(result[0]), status)
    if status == "Pending":
        expect(row, render(result[2]), "unfinished")
    expect(row, render(result[-1][0]), "work")
    answers = []
    for edge, (prove, sort, source, arrow, target, proof) in result[1]:
        expect(row, [render(x) for x in (edge, prove, sort, arrow, proof[0])],
               ["edge", "prove", '"Term"', "~>", "witness"])
        answers.append((render(proof[1][1]), render(target)))
    return answers, result[-1][1]


def steps(binary):
    other = FULL.replace("[argument/#0]body", '"Err"')
    two = FULL.replace('~> [argument/#0]body;', '~> [argument/#0]body;\n'
                       '      "Other" . argument:Term |- "App"("Lam"(^.body), argument) ~> "Err";')
    imported = (ROOT / "tests/tcalc/modules/gslt/refused_import.module").read_text()
    calls = [request(FULL, IDENTITY), request(other, IDENTITY), request(two, IDENTITY),
             request(FULL, '"App"("Lam"(^a."Lam"(^b.a)),"Ok")'),
             request(FULL, '"App"("Lam"(^x."Lam"(^x.x)),"Ok")'),
             request(FULL, '"Ok"'), request(FULL, IDENTITY, 1),
             request(FULL, IDENTITY, 0), request(FULL, '"Missing"'),
             request(FULL, IDENTITY, name="Missing"), request(imported, IDENTITY, name="Importing"),
             request(FULL, "???"), request("Module ???", IDENTITY),
             '!(receiver:ask (petta module) "FullLambda" (str:concat "Module " "???"))',
             request(FULL, '"App"("Lam"(^x."Lam"(^y.z)),"Ok")'),
             request(FULL, '"Lam"(^x."App"("Lam"(^y.x),x))'),
             request(FULL, '"App"("Lam"(^.#0),"Ok")')]
    expected = [('"Beta"', '("Ok")')]
    for lang in MODES:
        rows = run(binary, lang, IMPORT + "\n".join(calls))
        expect(lang, len(rows), len(calls))
        expect(lang, edges(rows[0])[0], expected)
        expect(lang, edges(rows[1])[0], [('"Beta"', '("Err")')])
        both, work = edges(rows[2])
        expect(lang, both, expected + [('"Other"', '("Err")')])
        expect(lang, edges(rows[3])[0], [('"Beta"', '("Lam" (lam ("Ok")))')])
        expect(lang, edges(rows[4])[0], [('"Beta"', '("Lam" (lam ^0))')])
        expect(lang, edges(rows[5])[0], [])
        expect(lang, rows[6:-2], ["(Pending () unfinished (work 1))", "(Pending () budget (work 0))",
               "(Unadmitted formation)", '(Unadmitted "an unknown theory")', "(Unadmitted imports)",
               "(Malformed term)", "(Malformed syntax 7)", "(Outside data)", "(Unadmitted formation)"])
        expect(lang, edges(rows[-2])[0], [('"Beta"', '("Lam" (lam ^0))')])
        [under] = parse_sexprs(rows[-2])
        expect("under the binder", render(under[1][0][1][-1][1][2]), "(at 0 0)")
        expect(lang, rows[-1], rows[0])
        [cut] = run(binary, lang, TOOL, inputs=(two, "FullLambda", "Term", IDENTITY, str(work - 1)))
        seen, spent = edges(cut, "Pending")
        expect(lang, spent, work - 1)
        if not seen or seen != both[:len(seen)]:
            raise AssertionError((lang, "lost partial edges", cut))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, required=True)
    exe = parser.parse_args().binary.resolve()
    libraries(exe)
    equality_evidence(exe)
    keyed_calls(exe)
    caller_equations(exe)
    steps(exe)
    print("Three callers, checked batches, equality replay, library isolation, module edits, binders and partial steps passed")
