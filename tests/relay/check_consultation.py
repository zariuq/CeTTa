"""Protocol controls and an independent pre-order for scientific questions."""
from pathlib import Path
import re


def nat(n):
    return "(succ " * n + "zero" + ")" * n


def visits(sites, path=()):
    if len(sites) == 1:
        return [(path, sites[0])]
    mid = len(sites) // 2
    a, b = sites[:mid], sites[mid:]
    return ([(path, None)] + visits(a, path + (0,))
            + visits(b, path + (int(a != b),)))


def request(i, path, station):
    fields = " ".join(f"(Field {j})" for j in path)
    return f"(Consult {i} ({fields}) study::sample {nat(station)})"


def questions(sites):
    return [request(i, p, q) for i, (p, q) in enumerate(visits(sites)) if q is not None]


def observation(tag, q, v, who="north"):
    data = f"(study::reported {nat(q)} {nat(v)})"
    return f"(Observed {tag} {who} {data} (study::Reading {nat(q)}) {data})"


def consultation(r):
    source = (Path(__file__).resolve().parents[2] / "examples/relay/consultation.metta").read_text()
    first, second = questions([0, 0])
    obs1, obs2 = observation(first, 0, 0), observation(second, 0, 1)
    initial = [*["()"]*4, "(Experiment (read read) (study::again (study::sample zero)))", *["()"]*4,
               f"(Asked {first} Initial)", "((Open))", "(BadReply type-mismatch)"]
    selected = initial + ["1", "()", f"(Selected {first})", "((Open))"]
    after = selected + ["1", "()", f"(Next {second})", "()", f"(Asked {second} Initial)"]
    pending = after + ["()", "1", "()", f"(Selected {second})"]
    withdrawn = pending + ["(Committed ((Withdrawn)))", "1", "()", f"(Asked {second} stale)",
                           "((Withdrawn))"]
    end = [*withdrawn, "()", "1", "()", "1", "()",
            "(Evidence (read read) (0 1) (Posterior early 0 1))",
            "((Withdrawn))", "(Page () complete)", "()", "(Evidence (read read) (0 1) (Unknown (read read)))"]
    r.check(source, *end)
    stream = source.replace("study:run ", "study:stream ").replace("study:assess ", "study:assess-stream ")
    r.check(stream, *end)
    q = source.split("!(consult:submit &j &q1")[0]
    active = source.split("!(consult:decide &j &selected")[0]
    staged = source.split("!(consult:withdraw &b)")[0]
    retry = source.split("!(bind! &c ")[0]
    r.check(q + """
        !(preview (consult:letter &a))
        !(consult:withdraw &a)
        !(consult:submit &j &q1 (consult:letter &a))
        !(consult:describe (consult:pull &j Unbounded))
        !(consult:state &a)
    """, *initial, "not-proposed", "(Committed ((Withdrawn)))", "1", f"(Asked {first} Unavailable)",
            "((Withdrawn))")
    r.check(retry + """
        !(consult:decide &j &sel2 Continue)
        !(consult:submit &j &q2 (consult:letter &b))
        !(consult:submit &j &retry (consult:letter &b))
        !(consult:describe (consult:pull &j Unbounded))
    """, *withdrawn, "0", "0", "1", f"(Asked {second} WrongInvitation)")

    # Rechecking permission and re-reading the old data are independent.
    deliver = (f"(Page ({obs2} (Finished (Pair zero (study::reported zero (succ zero))) "
               f"({obs1} {obs2}))) complete)")
    r.check(staged + """
        !(add-atom &self (Notice clear))
        !(consult:decide &j &sel2 Continue)
        !(consult:pull &j Unbounded)
        !(consult:withdraw &b)
        !(consult:decide &j &sel2 Continue)
        !(take &j 1)
    """, *pending, "()", "1", deliver, "AlreadyDecided", "0", "(Page () complete)")
    deny = """
        !(remove-atom &self (quote (: approved (Definition Nat zero))))
        !(add-atom &self (quote (: approved (Definition Nat (succ zero)))))
    """
    restore = """
        !(remove-atom &self (quote (: approved (Definition Nat (succ zero)))))
        !(add-atom &self (quote (: approved (Definition Nat zero))))
    """
    r.check(staged + deny + """
        !(consult:decide &j &sel2 Continue)
        !(bind! &again (consult:pull &j Unbounded))
        !(consult:describe &again)
        !(consult:state &b)
        !(consult:offer &again north (quote (reported zero zero)) &yes)
    """ + restore + """
        !(bind! &fresh (consult:offer &again north (quote (reported zero (succ zero))) &yes))
        !(consult:submit &j &again (consult:letter &fresh))
        !(consult:decide &j (consult:pull &j Unbounded) Continue)
        !(consult:pull &j Unbounded)
    """, *pending, "()", "()", "1", "()", f"(Asked {second} changed-theory)", "((Open))",
            "(NotIssued (Rejected endpoints (Has (Refl zero) (Id Nat (Ref approved) zero))))",
            "()", "()", "()", "1", "1", deliver)
    r.check(staged + deny + restore + """
        !(consult:decide &j &sel2 Continue)
        !(consult:describe (consult:pull &j Unbounded))
        !(consult:state &b)
    """, *pending, *["()"]*4, "1", f"(Asked {second} changed-theory)", "((Open))")
    r.check(staged + """
        !(work:cancel &j)
        !(consult:decide &j &sel2 Continue)
        !(consult:state &b)
        !(consult:withdraw &b)
    """, *pending, "cancelled", "cancelled", "((Open))", "(Committed ((Withdrawn)))")

    r.check(active + """
        !(work:fork &j)
        !(work:freeze &j)
        !(bind! &other (work:transfer &j))
        !(consult:decide &j &selected Continue)
        !(consult:decide &other &selected Continue)
        !(bind! &page (consult:pull &other 0))
        !(consult:events &page)
        !(consult:state &a)
        !(bind! &full (consult:more &other &page Unbounded))
        !(consult:events &full)
        !(consult:describe &full)
        !(consult:withdraw &a)
    """, *selected, "protected", "protected", "()", "moved", "1", "()", "paused",
            "((Open))", "()", f"({obs1})", f"(Asked {second} Initial)", "AlreadyDecided")

    # Measure the two answer boundaries on this build. A fuel cut can
    # occur after publication, but before either output is delivered.
    probe = r.execute(active + """
        !(work:view &j)
        !(consult:decide &j &selected Continue)
        !(take &j 1)
        !(work:view &j)
        !(take &j 2)
        !(work:view &j)
    """)
    steps = [int(n) for n in re.findall(r"\(Frontier \d+ \d+ \d+ dfs (\d+)\)", probe.stdout)]
    if probe.returncode or len(steps) != 3 or not steps[0] < steps[1] < steps[2]:
        raise AssertionError((steps, probe.stderr))
    x, y = (n-steps[0] for n in steps[1:])
    for limit in [1, x//2, x-1, x, (x+y)//2, y-1, y]:
        r.check(active + f"""
            !(consult:decide &j &selected Continue)
            !(bind! &cut (consult:pull &j {limit}))
            !(bind! &after (consult:more &j &cut Unbounded))
            !(consult:events &after)
            !(consult:describe &after)
            !(consult:state &a)
        """, *selected, "1", "()", "()", f"({obs1})", f"(Asked {second} Initial)",
                f"((Delivered {first} north (study::reported zero zero)))")

    # Reinterpret a name without changing the submitted reading.
    reinterpreted = source.split("!(add-atom &self (Edge")[0].replace(
        "!(bind! &trial", "(: baseline (Definition Nat zero))\n!(bind! &trial").replace(
        "&q1 north (quote (reported zero zero))", "&q1 north (quote (reported zero (Ref baseline)))")
    # Keep the original program to compare with the new receiver.
    reinterpreted = reinterpreted.replace(
        "!(bind! &trial (study:design (study:plan)",
        "!(bind! &p (study:plan))\n!(bind! &trial (study:design &p")
    r.check(reinterpreted + """
        !(import! &self study (again sample))
        !(import-as! &self equations eqs)
        !(bind! &records (let (Page ($o (Finished $x $es)) complete) &final $es))
        !(remove-atom &self (quote (: baseline (Definition Nat zero))))
        !(add-atom &self (quote (: baseline (Definition Nat (succ zero)))))
        !(bind! &s (quote ((again (sample zero)))))
        !(consult:replay (study:plan) &s sample &records)
        !(consult:replay &p &s sample &records)
        !(consult:replay &p &s sample (cdr-atom &records))
        !(consult:replay &p &s sample (cons-atom (car-atom &records) &records))
        !(consult:replay &p &s sample (eqs:append &records &records))
    """, "()", *withdrawn, "()", "1", "()", "1", "()",
            "(Evidence (read read) (0 1) (Posterior early 0 1))",
            "((Withdrawn))", "(Page () complete)", *["()"]*6, f"(ChangedReading {first})",
            "(Replayed (Pair zero (study::reported zero (succ zero))))",
            f"(ChangedRequest {first} {second})", f"(ChangedRequest {second} {first})", "TrailingEvents")

    # Repeated, unequal and partially repeated sub-studies. The
    # expected source order comes from the explicit uncompressed visits.
    for sites in ([0], [1, 0], [1, 1, 1], [1, 0, 1, 0], [2, 1, 0, 2, 1]):
        codes = " ".join(nat(x) for x in sites)
        program = f"""
            !(import! &self consult)
            !(import! &self study)
            !(import! &self study (sample))
            !(bind! &p (study:plan))
            !(bind! &args (cons-atom (study:tree (quote ({codes}))) ()))
            !(bind! &j (consult:start &p &args sample))
            !(bind! &ok (quote (Has (Refl zero) (Id Nat zero zero))))
            !(bind! &page (consult:pull &j Unbounded))
        """
        want = ["()"]*8
        tape = []

        for i, (qnum, tag) in enumerate(zip(sites, questions(sites), strict=True)):
            reading = f"(study::reported {nat(qnum)} {nat(i)})"
            program += f"""
                !(consult:describe &page)
                !(bind! &offer (consult:offer &page north (quote {reading}) &ok))
                !(consult:submit &j &page (consult:letter &offer))
                !(bind! &choose (consult:pull &j Unbounded))
                !(consult:describe &choose)
                !(consult:decide &j &choose Continue)
                !(bind! &page (consult:pull &j Unbounded))
                !(consult:events &page)
            """
            tape.append(observation(tag, qnum, i))
            want += [f"(Asked {tag} Initial)", "()", "1", "()", f"(Selected {tag})", "1",
                     "()", f"({tape[-1]})"]

        program += """
            !(let (Page ($o (Finished $x $events)) complete) &page
               (consult:replay &p &args sample $events))
            !(take &j 1)
        """
        want += [f"(Replayed (Pair {nat(sites[-1])} {reading}))", "(Page () complete)"]
        r.check(program, *want)
        staged = program.replace("consult:start &p &args sample", "study:open-stream &p (car-atom &args)")
        r.check(staged.replace("consult:replay &p &args sample", "consult:replay &p &args (Each sample)"), *want)

    # The evidence calculation keeps multiplicities: each constant
    # pair has two paths in the persistent model, one in the resampler.
    table = source.split("!(bind! &trial")[0] + """
        !(bind! &p (study:plan))
        !(study:design &p 2 early late (quote (read)) 1)
        !(study:design &p 2 early late (quote (read read)) 3)
        !(bind! &trial (study:design &p 2 early late (quote (read)) 3))
    """
    want = [*["()"]*4, "(Unknown 1)", "AmbiguousStation", "()"]
    for a in range(3):
        for b in range(2):
            events = f"({observation(first, 0, a)} {observation(second, 0, b)})"
            table += f"!(study:assess &trial (quote {events}))\n"
            left = 2 if a == b else 0
            verdict = f"(Posterior early {left} {left+1})" if a < 2 else f"(Anomaly ({a} {b}))"
            want += [f"(Evidence (read read) ({a} {b}) {verdict})"]
    r.check(table, *want)

    # A well-typed sequencer need not request both arms. Staging
    # requires the ordered client, not just the same type.
    definitions = (Path(__file__).resolve().parents[2] / "lib/relay_study.metta").read_text()
    source = definitions[definitions.index("(quote (Source"):definitions.index(")\n(= (study:plan)")]
    r.check(f"""
        !(import! &self effects (AskFor Return))
        !(import-as! &self mathematics math)
        !(import! &self inspect)
        !(import! &self consult)
        !(import! &self study)
        !(import! &self study (again followed packet replies sample Study task))
        !(bind! &old (study:plan))
        (: last (Definition (Pi p (Ref task) (Pi q (Ref task) (Ref task)))
                  (fn p (fn q q))))
        !(bind! &bad (inspect:install (math:freeze) Study {source.replace("(Ref follow)", "(Ref last)")}))
        !(bind! &t (quote (again (sample zero))))
        !(study:open-stream &bad &t)
        !(bind! &valid (study:open-stream &old &t))
        !(consult:describe (consult:pull &valid Unbounded))
        !(work:cancel &valid)
    """, *["()"]*9, "DifferentProgram", "()", f"(Asked {first} Initial)", "cancelled")

    large = (Path(__file__).resolve().parents[2] / "examples/relay/continued_study.metta").read_text()
    for depth in [3, 30]:
        r.check(large.replace("range-atom 0 30", f"range-atom 0 {depth}"),
                *["()"]*7, f"(Asked {request(depth, [0]*depth, 0)} Initial)", "()", "1", "1",
                "()", f"(Asked {request(depth+1, [0]*depth, 0)} Initial)", "cancelled")
