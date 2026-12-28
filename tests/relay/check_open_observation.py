"""Suspension is neither failure nor a complete bag. Test the public drivers."""
import argparse
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    tests = 0

    def check(source, expected, *flags, waiting=False, repl=False):
        nonlocal tests
        args = ["--repl"] if repl else ["-e", source]
        result = subprocess.run([binary, "--quiet", "--lang", "relay", *flags, *args],
                                input=f":begin\n{source}\n:end\n:quit\n" if repl else None,
                                text=True, capture_output=True, timeout=15)
        if (result.returncode != int(waiting and not repl) or
                result.stdout.splitlines() != expected or
                ("suspended" in result.stderr) != waiting):
            raise AssertionError((source, expected, result))
        tests += 1

    pending = "(let 3 (+ $x 1) $x)"
    mixed = f"!(+ 1 2)\n!(amb one one {pending})\n!(+ 4 5)"
    for repl in (False, True):
        check(mixed, ["[3]", "[one, one]", "[9]"], waiting=True, repl=repl)
    check(mixed, ["3", "9"], "--count-only", waiting=True)
    check(f"!{pending} !(+ 4 5)", ["[9]"], waiting=True)
    check(f"!(count (collapse (amb one {pending}))) !(+ 4 5)", ["[9]"], waiting=True)
    check("!(count (collapse (empty)))", ["[0]"])
    for given, rest in [(2, "2"), (4, "")]:
        check(f"!(let* (($h (search (amb one {pending}))) ($p (take $h 8)) "
              f"($n (work:input $h $x {given})) ($q (take $h 8))) (Result $p $n $q))",
              [f"[(Result (Page (one) waiting) 1 (Page ({rest}) complete))]"])
    snapshot = f"""!(let* (($h (search {pending})) ($_ (take $h 1))
        ($view (work:obligations $h))
        (((Conditional $y (Matches 3 (+ $y 1)))) $view)
        ($wrong (work:input $h $y 2)) ($_ (unify $y 101))
        ($right (work:input $h $x 2)) ($p (take $h 1)))
        (Result $view $wrong $right $p (work:obligations $h)))"""
    check(snapshot, ["[(Result ((Conditional 101 (Matches 3 (+ 101 1)))) 0 1 (Page (2) complete) ())]"])
    check(f"!(let* (($h (work:live {pending})) ($_ (take $h 1))) (work:obligations $h))",
          ["[(Protected)]"])
    check(f"!(let* (($h (search {pending})) ($_ (take $h 1)) ($_ (work:cancel $h)))"
          " (work:obligations $h))", ["[cancelled]"])
    check(f"!(let* (($h (search {pending})) ($_ (take $h 1)) ($h2 (work:transfer $h)))"
          " (work:obligations $h))", ["[moved]"])

    bag = "(collapse (amb 2 1 1))"
    ordered = f"(serialize canonical {bag})"
    dependent = "(serialize canonical (reify (chain (unify $r red) $_ 7)))"
    for expr, value in [
        ("(map-atom SEQ $i (got $i))", "((got 1) (got 1) (got 2))"),
        ("(filter-atom SEQ $i True)", "(1 1 2)"),
        ("(foldl-atom SEQ 0 $a $i (+ $a $i))", "4"),
        ("(cons-atom 3 SEQ)", "(3 1 1 2)"),
        ("(decons-atom SEQ)", "(1 (1 2))"),
        ("(union-atom SEQ (quote (b)))", "(1 1 2 b)"),
        ("(union-atom (quote (b)) SEQ)", "(b 1 1 2)"),
        ("(sort-atom SEQ)", "(1 1 2)"),
        ("(unique-atom SEQ)", "(1 2)"),
        ("(intersection-atom SEQ (quote (1 2)))", "(1 2)"),
        ("(subtraction-atom (quote (1 2 3)) SEQ)", "(3)"),
        ("(min-atom SEQ)", "1.0"),
        ("(max-atom SEQ)", "2.0"),
        ('(format-args "{} {} {}" SEQ)', '"1 1 2"'),
    ]:
        check("!" + expr.replace("SEQ", ordered), [f"[{value}]"])
        for handle, reason in [(bag, "ExpectedAnswerSequence"),
                               (dependent, "ConstrainedAnswerProjection")]:
            term = expr.replace("SEQ", handle)
            check("!" + term, [f"[(Error {term} {reason})]"])
    check(f"!(map-atom (answers:values {bag}) $x $x)", ["[(1 1 2)]"])
    check(f"!(let $s {dependent} (chain (index-atom $s 0) $_ $r))", ["[red]"])
    check('!(map-atom (quote (NativeHandle "tmetta-answers" 1)) $x $x)',
          ['[(NativeHandle "tmetta-answers" 1)]'])
    check("!(map-atom (search (amb 1 2)) $x $x)",
          ["[(Error (map-atom (search (amb 1 2)) $x $x) ExpectedSequence)]"])
    example = Path(__file__).resolve().parents[2] / "examples/relay/unfinished.metta"
    diagonal = "[(Pair red red), (Pair blue blue)]"
    check(example.with_name("scoped_demand.metta").read_text(), [
        "[(Pair red red), (Pair red blue), (Pair blue red), (Pair blue blue)]",
        diagonal, diagonal, "[(Pair 1 3), (Pair 2 4)]",
        "[(Pair 1 3), (Pair 1 4), (Pair 2 3), (Pair 2 4)]",
        "[(Summary held held), (Summary held held)]", "[(Pair (+ 1 2) (+ 1 2))]",
    ])
    check(example.read_text(), [
        "[(Waiting (succ zero) Nat ((zero zero)))]",
        "[(Answered (succ zero) (((succ zero) (succ zero)) (zero zero)))]",
        "[Invalidated]", "[Invalidated]", "[(InvalidWorld zero Conflict)]",
        "[(BadReply zero type-mismatch)]",
        "[(Answered zero ()), (Waiting zero Nat ())]",
        "[(Answered zero ((zero zero)))]",
        "[(Answered zero ()), (Answered zero ((zero zero)))]",
    ])
    prelude = example.read_text().split("!(open:view", 1)[0]
    check(prelude + "!(open:view (open:resume ((zero zero) ((succ (succ zero)) zero)) (paused)))",
          ["[(Waiting (succ zero) Nat ((zero zero)))]"])
    check(prelude + "!(open:resume () (Answered zero ()))", ["[NotPending]"])
    check(prelude + "!(open:resume () (Pending (quote (Return Nat (fn n Nat Nat) Nat zero)) ()))",
          ["[NotPending]"])
    check(prelude + "!(open:run ((zero $hole)) (demand))", ["[InvalidTable]"])
    check(prelude + "!(open:run ((zero zero) malformed) (demand))", ["[InvalidTable]"])
    three = "(succ (succ (succ zero)))"
    check(example.with_name("chair_request.metta").read_text(), [
        "[(Waiting zero Nat ())]",
        f"[(Waiting {three} (Id Nat {three} {three}) ((zero {three})))]",
        "[Invalidated]", f"[(BadReply {three} endpoints)]",
        f"[(Answered {three} (({three} (Refl {three})) (zero {three})))]",
    ])
    fan = example.with_name("limit_fan.metta").read_text()
    check(fan, ["[(Typed Ord)]", "[(Normal Nat zero)]", "[(Normal Nat (succ (succ zero)))]"])
    check(example.with_name("natural_indices.metta").read_text(), [
        "[(Elaborated (vectors::Vec Bool (succ (succ (succ zero)))) (Sort 0))]",
        "[(NeedsExpansion 1 3 2)]", "[(Needs 1 Nat)]",
        "[(Rejected type-mismatch (type:infer (vectors::Vec 3 (succ (succ zero)))))]",
        "[(Rejected type-mismatch (type:infer (vectors::Vec Bool -1)))]",
        '["(vectors::Cons Bool 0 True (vectors::Nil Bool)) : (vectors::Vec Bool 1)"]',
        "[(Elaborated (Indexed Nat (succ (succ zero))) (Sort 0))]",
        "[(Rejected type-mismatch (type:infer (Indexed Bool 2)))]",
        "[(Rejected type-mismatch (type:infer (Indexed Nat (quote 2))))]",
    ])
    check("(: Bad (Inductive 0 (Sort 0) (Constructors (mk (Pi f (Pi b Bad Nat) Bad)))))"
          " !(type:infer Bad)", ["[(InvalidSignature Bad negative-occurrence)]"])
    jobs = example.with_name("before_sending.metta").read_text()
    receipt = ("[(Meeting (Page () waiting) (Done J2 42) (Done J1 42) ((Sent J2 42)) "
               "(Committed ((Sent J2 42))) ((Slot) (Tool old)) (Committed ((Tool new))) "
               "stale revoked unauthorized (Committed ((Sent J1 42))) spent "
               "((Tool new) (Sent J1 42)))]")
    check(jobs, [receipt])
    # Reverse the actual arrivals while leaving both reply values unchanged.
    def swap(text, a, b):
        return text.replace(a, "TEMP").replace(b, a).replace("TEMP", b)
    check(swap(jobs, "$x 42", "$y 42"), [swap(receipt, "J1", "J2")])
    print(f"PASS: {tests} Relay open observations and sequence projections")


if __name__ == "__main__":
    main()
