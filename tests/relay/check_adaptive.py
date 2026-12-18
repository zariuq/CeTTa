"""Independent finite identification, adaptive scheduling and policy controls."""
from itertools import product
from pathlib import Path
import re

from check_consultation import nat


ROWS = ("0001", "0100", "1000", "1010")


def table(rows):
    return "(" + " ".join("(" + " ".join(row) + ")" for row in rows) + ")"


def ticket(i, q):
    return f"(Consult {i} () dialogue {nat(q)})"


def bit(q, value):
    return f"({'bright' if int(value) else 'dark'} {nat(q)})"


def entry(i, q, value, who):
    reply = bit(q, value)
    return f"(Observed {ticket(i, q)} {who} {reply} (ReadingBit {nat(q)}) {reply})"


def adaptive(r):
    generated(r)
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    source = (root / "diagnosis.metta").read_text()
    for a, b in product(range(4), repeat=2):
        pairs = {(row[a], row[b]) for row in ROWS}
        if len(pairs) == len(ROWS):
            raise AssertionError((a, b))
    first = entry(0, 0, 0, "central")
    second = entry(2, 1, 1, "west")
    menu = f"(Options 1 (Ask {nat(1)}) (Ask {nat(3)}))"
    early = ["()", "()", "Unresolved", "()",
             "(Probe 0 (Either (Probe 1 (Identified 0) (Identified 1)) "
             "(Probe 3 (Identified 1) (Identified 0))) (Probe 2 (Identified 2) (Identified 3)))",
             "()", "(Typed (Program Nat (Lam (ReadingBit (idx 0))) Nat))", "()", "()", "4",
             "(Unconfirmed ((Unchecked 0 (Sigma ImpossibleTest ImpossibleTest)) "
             "(Unchecked 1 (Sigma ImpossibleTest ImpossibleTest)) (Unchecked 2 ImpossibleTest) "
             "(Unchecked 3 ImpossibleTest)))",
             *["()"]*4, f"(Asked {ticket(0, 0)} Initial)", "()", "1", "1", "()",
             f"({first})", menu, "Left"]
    select = ["1", "()", "((Chose 1 Left))", f"(Asked {ticket(2, 1)} Initial)"]
    r.check(source, *early, *select,
            "(BadReply type-mismatch)", "()", "1", "()", "(Committed ((Withdrawn)))", "1", "()",
            f"(Asked {ticket(2, 1)} stale)", "()", "1", "1", "()", "()",
            f"({first} (Chose 1 Left) {second})", "(Replayed (succ zero))", "()",
            "(Replayed (succ zero))", "(DifferentChoice 1 Left Right)",
            "(Unconfirmed ((Unchecked 0 (Sigma (Id Nat zero zero) (Id Nat (succ zero) zero)))))",
            "((Withdrawn))", "(Page () complete)")
    fork = source.split("!(consult:choose &run")[0]
    r.check(fork + """
        !(consult:choose &run &fork Both)
        !(consult:decide &run &fork Continue)
        !(consult:choose &run &first Left)
        !(work:fork &run)
        !(work:freeze &run)
        !(bind! &owner (work:transfer &run))
        !(consult:choose &run &fork Left)
        !(consult:choose &owner &fork Right)
        !(bind! &page (consult:pull &owner Unbounded))
        !(consult:choose &owner &fork Left)
        !(consult:events &page)
        !(consult:describe &page)
        !(work:cancel &owner)
    """, *early, "NoDecision", "NotSelected", "NotChoosing", "protected", "protected",
            "()", "moved", "1", "()", "0", "((Chose 1 Right))", f"(Asked {ticket(2, 3)} Initial)",
            "cancelled")
    # Cut the delivery of a decision before, between and after its two
    # outputs. No instrument offer has yet been obtained for the next site.
    cut = fork + "!(consult:choose &run &fork Left)\n"
    probe = r.execute(cut + """
        !(work:view &run)
        !(take &run 1)
        !(work:view &run)
        !(take &run 2)
        !(work:view &run)
    """)
    steps = [int(n) for n in re.findall(r"\(Frontier \d+ \d+ \d+ dfs (\d+)\)", probe.stdout)]
    if probe.returncode or len(steps) != 3 or not steps[0] < steps[1] < steps[2]:
        raise AssertionError((steps, probe.stderr))
    x, y = (n-steps[0] for n in steps[1:])
    for limit in [0, x-1, x, x+1, y-1, y]:
        r.check(cut + f"""
            !(bind! &cut (consult:pull &run {limit}))
            !(bind! &next (consult:more &run &cut Unbounded))
            !(consult:events &next)
            !(consult:describe &next)
            !(work:cancel &run)
        """, *early, "1", "()", "()", *select[2:], "cancelled")

    # Try every row, taking each of the legal choices. Check the
    # erased path with the pre-existing pure journal interpreter too.
    start = f"""!(import! &self relay_diagnosis)
        !(import! &self relay_history)
        !(bind! &design (diagnose:design (quote {table(ROWS)}) 2))
        !(bind! &p (diagnose:program &design))
        !(bind! &m (math:freeze))
        !(bind! &job (adaptive:start &m &p))
        !(bind! &q (consult:pull &job Unbounded))
        !(bind! &ok (quote (Has (Refl zero) (Id Nat zero zero))))
    """
    for idx, row in enumerate(ROWS):
        for sensor in ([1, 3] if row[0] == "0" else [2]):
            code = start
            want = ["()"]*8
            events = []
            erased = []
            for q in (0, sensor):
                site = ticket(len(events), q)
                value = bit(q, row[q])
                who = "central" if not q else "remote"
                events.append(entry(len(events), q, row[q], who))
                erased.append(f"(Saw {nat(q)} {value})")
                code += f"""
                    !(consult:describe &q)
                    !(bind! &offer (consult:offer &q {who} (quote {value}) &ok))
                    !(consult:submit &job &q (consult:letter &offer))
                    !(consult:decide &job (consult:pull &job Unbounded) Continue)
                    !(bind! &q (consult:pull &job Unbounded))
                    !(consult:events &q)
                """
                want += [f"(Asked {site} Initial)", "()", "1", "1", "()", f"({events[-1]})"]
                if q == 0 and sensor != 2:
                    side = "Left" if sensor == 1 else "Right"
                    events.append(f"(Chose 1 {side})")
                    erased.append(side)
                    code += f"""
                        !(consult:describe &q)
                        !(consult:choose &job &q {side})
                        !(bind! &q (consult:pull &job Unbounded))
                        !(consult:events &q)
                    """
                    want += [menu, "1", "()", f"({events[-1]})"]
            result = nat(idx)
            code += f"""
                !(let $final &q $final)
                !(bind! &es (let (Page ($o (Finished $x $t)) complete) &q $t))
                !(adaptive:replay &m &p &es)
                !(adaptive:audit &m &p &es (quote (fn l (fn r Left))))
                !(history:replay &p (quote (Journal ({" ".join(erased)}) (Result {result}))))
                !(take &job 1)
            """
            want += [f"(Page ({events[-1]} (Finished {result} ({' '.join(events)}))) complete)",
                     "()", f"(Replayed {result})",
                     "(DifferentChoice 1 Right Left)" if sensor == 3 else f"(Replayed {result})",
                     f"(Replayed (Result {result}))", "(Page () complete)"]
            r.check(code, *want)

    # A decision, its pending continuation and a failed experiment
    # are distinct outputs, including nested and equal alternatives.
    r.check((root / "prepare_choice.metta").read_text(),
            *["()"]*5, "(Options 0 Done Done)", "Right", "cancelled",
            "()", "(available Nat (succ zero))", "(Normal Direction Left)", "(Normal Direction Right)",
            "()", "()", "()", "(Options 0 Done (Ask (succ zero)))", "Left",
            f"(Next {ticket(1, 1)})", "(DifferentChoice 0 Right Left)", "1",
            "(Page ((Chose 0 Left) (Finished zero ((Chose 0 Left)))) complete)",
            "(Normal (Id Direction Left Left) (Refl Left))")
    sig = "Nat (fn i Nat Nat) Nat"
    dead = f"(Fail {sig})"
    ret = f"(Return {sig} zero)"
    inner = f"(Choose {sig} {dead} {dead})"
    branch = f"(Choose {sig} {inner} {ret})"
    base = f"""
        !(import! &self relay_adaptive)
        (: opaqueSide (Opaque Direction Right))
        !(bind! &m (math:freeze))
        !(bind! &p (quote {branch}))
        !(bind! &j (adaptive:start &m &p))
        !(bind! &page (consult:pull &j Unbounded))
    """
    r.check(base + """
        !(consult:describe &page)
        !(case (adaptive:suggest &page (quote (fn a (fn b (Ref opaqueSide)))))
             (((Undecided $why) Pending) ($v $v)))
        !(consult:choose &j &page Left)
        !(bind! &menu (consult:pull &j Unbounded))
        !(consult:describe &menu)
        !(consult:choose &j &menu Right)
        !(consult:pull &j Unbounded)
        !(adaptive:replay &m &p (quote ((Chose 0 Left) (Chose 1 Right))))
        !(adaptive:replay &m &p (quote ((Chose 0 Left) (Chose 1 Left))))
        !(adaptive:replay &m &p (quote ((Chose 0 Left))))
        !(adaptive:replay &m &p (quote ((Chose 1 Left))))
        !(adaptive:replay &m &p (quote ((Chose 0 Neither))))
        !(adaptive:replay &m &p (quote ((Chose 0 Right) (Chose 1 Right))))
        !(adaptive:replay &m &p (quote ((Chose 0 $var))))
    """, *["()"]*5, "(Options 0 More Done)", "Pending", "1", "()",
            "(Options 1 Failed Failed)", "1",
            "(Page ((Chose 1 Right) (Stopped ((Chose 0 Left) (Chose 1 Right)))) complete)",
            "Failed", "Failed", "(Options 1 Failed Failed)", "WrongChoice", "WrongChoice",
            "TrailingEvents", "MalformedHistory")

def attainable(rows, limit):
    """Can any binary decision tree of this height identify the rows?"""
    if len(rows) == 1:
        return True
    if len(rows) > 2**limit:
        return False
    for column in range(len(rows[0])):
        groups = [tuple(row for row in rows if row[column] == bit) for bit in "01"]
        if all(groups) and all(attainable(g, limit-1) for g in groups):
            return True
    return False


def generated(r):
    prefix = """!(import! &self relay_diagnosis)
        !(bind! &m (math:freeze))
        (= (verify $rows $depth)
           (case (diagnose:design $rows $depth)
             ((Unresolved Open)
              ($t (case (diagnose:verify &m $rows (diagnose:program $t) $depth)
                    (((Verified $claims) (size-atom $claims))
                     ($bad $bad)))))))
    """
    for width in (1, 2):
        universe = ["".join(w) for w in product("01", repeat=width)]
        for depth in range(width + 1):
            code = prefix
            want = ["()", "()"]
            for bits in range(1, 2**len(universe)):
                sample = [w for i, w in enumerate(universe) if bits & 1 << i]
                code += f"!(verify (quote {table(sample)}) {depth})\n"
                want.append(str(len(sample)) if attainable(sample, depth) else "Open")
            r.check(code, *want)

    r.check("""!(import! &self relay_diagnosis)
!(diagnose:design () 0)
!(diagnose:design (quote (() ())) 3)
!(diagnose:design (quote ((0 1) (0 1))) 3)
!(diagnose:design (quote ((0 1) (0 0) (0 1))) 3)
!(diagnose:design (quote ((0 1) (0))) 3)
!(diagnose:design (quote (bad (1))) 3)
!(diagnose:design (quote ((0 1) (0 ?))) 1)
!(diagnose:design (quote ((0 1) (0 $x))) 1)
!(diagnose:design (quote ((0 1))) -1)
!(diagnose:design (quote ((0 1))) 0)
!(bind! &m (math:freeze))
!(diagnose:verify &m (quote ((0 1))) (quote (Fail Nat (fn i (ReadingBit i)) Nat)) 1)
!(diagnose:verify &m (quote ((0))) (diagnose:program (quote (Probe 1 (Identified 0) (Identified 0)))) 1)""", "()", "NoCandidates", "Unresolved", "Unresolved", "Unresolved",
            "BadMatrix", "BadMatrix", "BadMatrix", "BadMatrix", "BadInput", "(Identified 0)", "()",
            "(Unconfirmed ((Unchecked 0 ImpossibleTest)))",
            "(Unconfirmed ((Unchecked 0 ImpossibleTest)))")
