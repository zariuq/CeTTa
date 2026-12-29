"""Ordered observations, atomic delivery and changes of evidence in Relay."""
import argparse
from pathlib import Path
import re
import subprocess

from check_together import check, run


ROOT = Path(__file__).resolve().parents[2]
EXAMPLES = ROOT / "examples/relay/observations"
PAIR = """!(bind! &q (new-space queue)) !(add-atom &q one) !(add-atom &q two)"""
INBOX = """!(import-as! &self evidence ev)
!(bind! &ledger (new-space))
!(bind! &q (new-space queue))
!(add-atom &q (QueuedObs first (Obs (2) (5))))
!(add-atom &q (QueuedObs second (Obs (2) (5))))
"""
CLAIM = "(Obs (2) (5))"


def orders(binary):
    for kind, sequence, index, tail in (
        ("queue", "2, 3, 1", 2, 3), ("stack", "1, 3, 2", 2, 2), ("priority", "1, 2, 3", 1, 2)
    ):
        for mode in ("strict", "full"):
            rows = ", ".join(f"(msg {n})" for n in sequence.split(", "))
            first = sequence[0]
            check(binary, f"""
                !(bind! &q (new-space {kind} {mode}))
                !(get-type &q)
                !(add-atom &q (msg 2)) !(add-atom &q (msg 3)) !(add-atom &q (msg 1))
                !(get-atoms &q)
                !(match &q (msg $x) $x)
                !(transform &q (read (msg $x)) $x)
                !(space:{kind}:get &q 0)
                !(space:{kind}:peek &q) !(space:{kind}:pop &q)
                !(space:{kind}:truncate &q 1)
                !(space:{kind}:pop &q) !(space-len &q)
                !(space:{kind}:peek &q)
            """, f"(Typed (Space {kind}))", rows, sequence, sequence, f"(msg {index})",
                f"(msg {first})", f"(msg {first})", f"(msg {tail})", "0",
                f"(Error (space:{kind}:peek <space 1>) Empty{kind.title()}Space)")
    check(binary, PAIR + """
        !(match &q (, $x $y) (Hit $x $y))
        !(let $s &q (get-type $s))
        !(let $s (quote &q) (get-type $s))
        !(space:queue:get &q (+ 1 0))
    """, "(Hit one one), (Hit one two), (Hit two one), (Hit two two)",
        "(Typed (Space queue))", "(Residual unknown (get-type &q))", "two")
    check(binary, PAIR + "(= (space:queue:pop $s) custom) !(space:queue:pop &q) !(space-len &q)",
          "custom", "2")
    fresh = run(binary, """
        !(bind! &q (new-space queue))
        !(add-atom &q (Pair $x $x))
        !(space:queue:get &q 0) !(space:queue:peek &q) !(space:queue:pop &q)
    """)
    names = [re.fullmatch(r"\[\(Pair (\$x#\d+) \1\)\]", line) for line in fresh]
    if len(names) != 3 or not all(names) or len({m[1] for m in names}) != 3:
        raise AssertionError(fresh)


def footprints(binary):
    for question, head in (("space:queue:peek &q", "one"), ("space-len &q", "2"),
                           ("space:queue:get &q 1", "two")):
        check(binary, PAIR + f"""
            !(bind! &other (new-space queue))
            !(bind! &h (search (amb ({question}) ({question}) ({question}))))
            !(take &h 1) !(add-atom &other three) !(take &h 1)
            !(space:queue:pop &q) !(take &h 1)
        """, f"(Page ({head}) more)", f"(Page ({head}) more)", "one", "invalidated")
    for op, arg in (("pop", ""), ("truncate", " 0")):
        check(binary, PAIR + f"""
            !(bind! &h (search (space:queue:{op} &q{arg})))
            !(take &h 1) !(get-atoms &q)
        """, f"(Page () (fault (Error (space:queue:{op} <space 1>{arg}) ReadOnlyCollection)))", "one, two")
    for op, arg, why in (("stack:pop", "", "(BadType (Space stack) (Space queue))"),
                         ("queue:get", " -1", "ExpectedNonNegativeIndex"),
                         ("queue:get", " 2", "IndexOutOfBounds"),
                         ("queue:truncate", " 3", "IndexOutOfBounds")):
        check(binary, PAIR + f"""
            !(bind! &h (work:live (space:{op} &q{arg})))
            !(take &h 1) !(get-atoms &q)
        """, f"(Page ((Error (space:{op} <space 1>{arg}) {why})) complete)", "one, two")
    check(binary, PAIR + """
        !(bind! &r (new-space priority))
        !(bind! &w (work:live (reflect (transform:commit-one &q (take one) got &r))))
        !(take &w 1) !(get-atoms &q) !(space-len &r)
    """, "(Page () (fault (Error (transform:commit-one &q (take one) got &r) TransformPublicationRefused)))",
        "one, two", "0")


def interruption(binary):
    # Check every cut until the acknowledgement is needed. A return can be
    # interrupted after the effect. The ledger must already own the claim.
    first, second = (f"(QueuedObs {i} {CLAIM})" for i in ("first", "second"))
    before = ["[0]", f"[{first}, {second}]", f"[(RecordedFromQueue first {CLAIM} 1)]", "[1]", "[1]"]
    after = ["[1]", f"[{second}]", f"[(Live first {CLAIM})]",
             f"[(RecordedFromQueue second {CLAIM} 1)]", "[0]", "[2]"]
    total = 0
    for order in ("fifo", "dfs"):
        committed = False
        for cut in range(1, 257):
            answer = run(binary, INBOX + f"""
                !(bind! &hall (world:recorded (quote ((Permit reader)))))
                !(bind! &g (world:grant &hall (quote (Rule (read (Permit reader)) (,)))))
                !(bind! &ticket (propose &g))
                !(bind! &w (work:live (let $r (ev:receive &ledger &q) (Ack $r (+ $answer 0)))))
                !(work:schedule &w {order})
                !(work:watch &w &g &ticket)
                !(take &w 1 (Dispatches {cut}))
                !(world:revoke &hall &g)
                !(take &w 1)
                !(work:cancel &w)
                !(space-len &ledger)
                !(get-atoms &q)
                !(get-atoms &ledger)
                !(ev:receive &ledger &q)
                !(space-len &q)
                !(space-len &ledger)
            """)
            waiting = "[(Page () waiting)]" in answer
            prefix = [f"[{order}]", "[watching]", "[(Page () waiting)]" if waiting else "[(Page () paused)]",
                      "[revoked]", "[(Page () (interrupted revoked))]", "[cancelled]"]
            if answer == prefix + after and cut > 1:
                committed = True
            elif committed or waiting or answer != prefix + before:
                raise AssertionError((order, cut, answer))
            total += 1
            if waiting:
                break
        else:
            raise AssertionError(f"{order} never waited for acknowledgement")
    return total


def same_program(binary, path):
    source = path.read_text()
    default = run(binary, source)
    for mode in (["--print-syntax", "atoms"], []):
        def read(style):
            name = path if style == "sexpr" else path.with_suffix(".indent.metta")
            return subprocess.run([binary, "--quiet", "--lang", "relay", "--syntax", style, *mode, str(name)],
                                  text=True, capture_output=True, timeout=30, check=True).stdout.splitlines()
        a, b = read("sexpr"), read("indent")
        if not a or a != b or (not mode and a != default):
            raise AssertionError((path, mode, a, b, default))
    return default


def stream(binary):
    path = EXAMPLES / "buffered_stream.metta"
    rows = same_program(binary, path)
    samples = ["(Sample 1 zero)", "(Sample 2 (succ zero))", "(Sample 3 (succ (succ zero)))"]
    if rows != ["[Idle]", "[(Queued 1)]", "[(Queued 2)]", "[(Queued 3)]",
                f"[(Pair {samples[0]} {samples[0]})]",
                "[(Interrupted watching (Page () waiting) revoked (interrupted revoked) cancelled "
                f"(Received {samples[0]}) (Next {samples[1]}))]",
                "[(Delivered 2)]", "[(Delivered 3)]", "[Idle]", f"[{', '.join(samples)}]"]:
        raise AssertionError(rows)
    init = path.read_text().split("!(stream:deliver", 1)[0]
    check(binary, init + """
        !(stream:buffer Bool (quote (Ref naturals)))
        !(stream:emit &source)
        !(stream:deliver &source &source)
        !(stream:deliver &source (new-space stack))
        !(stream:deliver &source not-a-mailbox)
        !(space:queue:peek &source)
        !(space-len &receipts)
    """, "(Unresolved (Rejected type-mismatch (type:normal (Ann (stream::Stream Bool) (Ref naturals)))))",
        "(Queued 1)", "InvalidReceiver", "InvalidReceiver", "InvalidReceiver", samples[0], "0")
    # Two distinct occurrences of a constant signal survive one receipt.
    check(binary, init.replace("(Pair n (succ n))", "(Pair n n)") + """
        !(stream:emit &source) !(stream:emit &source)
        !(stream:deliver &source &receipts)
        !(stream:emit &source)
        !(stream:deliver &source &receipts)
        !(get-atoms &receipts) !(space:queue:peek &source)
    """, "(Queued 1)", "(Queued 2)", "(Delivered 1)", "(Queued 3)", "(Delivered 2)",
        "(Sample 1 zero), (Sample 2 zero)", "(Sample 3 zero)")
    # Fair contenders both see the old cursor. The losing proposal may
    # neither advance it twice nor take the following sample. In depth-first
    # order the second call sees the successor and can use it legitimately.
    for order, n in (("fifo", 1), ("dfs", 2)):
        queued = " ".join(f"(Queued {i+1})" for i in range(n))
        delivered = " ".join(f"(Delivered {i+1})" for i in range(n))
        check(binary, init + f"""
            !(bind! &a (work:live (amb (stream:emit &source) (stream:emit &source))))
            !(work:schedule &a {order}) !(take &a 2)
            !(stream:emit &source)
            !(bind! &b (work:live (amb (stream:deliver &source &receipts)
                                        (stream:deliver &source &receipts))))
            !(work:schedule &b {order}) !(take &b 2)
            !(space:queue:peek &source) !(get-atoms &receipts)
        """, order, f"(Page ({queued}) complete)", f"(Queued {n+1})",
            order, f"(Page ({delivered}) complete)", samples[n], ", ".join(samples[:n]))


def evidence(binary):
    check(binary, INBOX + """
        !(ev:assert &ledger first unrelated)
        !(ev:receive &ledger &q) !(get-atoms &q)
        !(ev:withdraw &ledger first)
        !(ev:receive &ledger &q) !(get-atoms &q)
        !(get-atoms &ledger)
    """, "1", f"(RecordedFromQueue first {CLAIM} 0)", f"(QueuedObs first {CLAIM}), (QueuedObs second {CLAIM})",
        "1", f"(RecordedFromQueue first {CLAIM} 0)", f"(QueuedObs first {CLAIM}), (QueuedObs second {CLAIM})",
        "(Withdrawn first unrelated)")
    for malformed in ("(QueuedObs $id x)", "(QueuedObs id $claim)", "unrelated"):
        check(binary, INBOX.split("!(add-atom", 1)[0] + f"""
            !(ev:receive &ledger &q) !(add-atom &q {malformed})
            !(ev:receive &ledger &q) !(space-len &q) !(space-len &ledger)
        """, "Idle", "InvalidObservation", "1", "0")

    source = (EXAMPLES / "learned_map.metta").read_text()
    suffix = Path(__file__).with_name("queued_probe.metta").read_text()
    for a, b in ((5, 5), (4, 4), (9, 9), (4, 5), (5, 4)):
        code = suffix.replace("&qp-answer-1 (quote (5))", f"&qp-answer-1 (quote ({a}))")
        code = code.replace("&qp-answer-2 (quote (5))", f"&qp-answer-2 (quote ({b}))")
        setup, revoked, result = run(binary, source + "\n" + code)[-3:]
        if ("(ChosenProbe (Probe (2) ((4) (5))))" not in setup or
                "(Page () (interrupted revoked))" not in revoked or
                f"(LeftBoth (QueueLen 2) (QueuePeek (QueuedObs qobs-1 (Obs (2) ({a})))))" not in revoked):
            raise AssertionError((setup, revoked))
        both, rest = result.split(" (WithdrawOne ")
        one, neither = rest.split(" (WithdrawBoth ")
        if (f"(First qobs-1 (Obs (2) ({a})) (Recorded 1) (QueueLen 1)" not in both or
                f"(Second qobs-2 (Obs (2) ({b})) (Recorded 1) (QueueLen 0))" not in both or
                f"(DistinctIds True) (EqualObs {a == b})" not in both or
                "(Live (obs-1 qobs-2))" not in one or
                "(Count 2) (Prediction Underdetermined) (RestoredAmbiguity True)" not in neither):
            raise AssertionError(result)
        for group, answers in ((both, (a, b)), (one, (b,))):
            supported = [f for f in (lambda x: 2*x + 1, lambda x: x + 2) if all(f(2) == y for y in answers)]
            held = "(" + " ".join(str(supported[0](x)) for x in (0, 3, 4)) + ")" if supported else "Inconsistent"
            if f"(Count {len(supported)})" not in group or f"(Three (0 3 4) {held})" not in group:
                raise AssertionError(result)


def verify(binary):
    orders(binary)
    footprints(binary)
    stream(binary)
    mail = run(binary, (EXAMPLES / "ordered_mail.metta").read_text())
    if (len(mail) != 3 or "(DistinctOccIds True) (EqualPayloads True)" not in mail[0] or
            "(HeadPreserved (Len 3) (Peek (Envelope (OccId 1) (Mail ping))))" not in mail[1] or
            "(Page () (interrupted revoked))" not in mail[1] or
            "(Delivered c2 (Envelope (OccId 1) (Mail ping)))) more" not in mail[2] or
            "(Delivered c2 (Envelope (OccId 2) (Mail ping)))) complete" not in mail[2] or
            "(Third (Envelope (OccId 3) (Mail pong)) (Len 0))" not in mail[2]):
        raise AssertionError(mail)
    evidence(binary)
    cuts = interruption(binary)
    print(f"PASS: ordered views and edits, stream receipts in both syntaxes, five learning cases, {cuts} interruption cuts")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    verify(parser.parse_args().binary.resolve(strict=True))
