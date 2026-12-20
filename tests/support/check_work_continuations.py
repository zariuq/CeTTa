#!/usr/bin/env python3
"""Exercise the imported Work interface through ordinary MeTTa."""
import os
from pathlib import Path
import re
import subprocess
import sys


EXAMPLES = Path(__file__).resolve().parents[2] / "examples" / "continuations"
SETUP = """!(import! &self work)
(= (choices) a) (= (choices) a) (= (choices) b) (= (choices) c)
(= (lookup k) (Pair A B)) (= (lookup k) (Pair A B)) (= (lookup k) leaf)
(= (width $v) (if (== (get-metatype $v) Expression) (size-atom $v) 0))
(= (inspect $key) (let $v (lookup $key) (width $v)))
(= (other $v) 99)
(= (before) (let $w (add-atom &self pulled) (Pair A B)))
(= (after $x) (let $w (add-atom &self (got $x)) $x))
(= (echo $x) $x)
(= (fresh) (Pair $x $x))
(= (void) (superpose ()))
"""
EDIT = """!(let* (($h (work:then (before) width))
        ((taken () paused) (work-take $h 1)) ($s (work:view $h)))
   (match $s (Work:Pending $t "1" $parent Work:Replace) BODY))"""
FRONTIER = """!(let* (($h (work-new (choices))) (() (work-route $h ratio))
        (() (work-budget $h 2)) ((taken () paused) (work-take $h 1))
        ($s (work:view $h))) BODY)"""


def check(binary, mode):
    def run(src, *, setup=SETUP, stress=False):
        env = os.environ.copy()
        if stress:
            env.update(CETTA_PETTA_COLLECT_STRESS="1", CETTA_OEM_COLLECT_STRESS="1")
        proc = subprocess.run([binary, "--lang", *mode, "-e", setup + src],
                              env=env, text=True, capture_output=True, timeout=30)
        if proc.returncode or proc.stderr:
            raise AssertionError((mode, src, proc.returncode, proc.stdout, proc.stderr))
        return "\n".join(line.removeprefix("[").removesuffix("]")
                         for line in proc.stdout.splitlines())

    def ends(src, expected, **kwargs):
        out = run(src, **kwargs)
        if out.splitlines()[-len(expected.splitlines()):] != expected.splitlines():
            raise AssertionError((mode, src, out, expected))

    words = ["(work:view x)", "(work:then a b)", "(work:select h t)", "(work:replace a b c)"]
    ends(" ".join("!" + w for w in words), "\n".join(words), setup="")
    ends("(= (work:view $x) (authored $x)) !(work:view abc)", "(authored abc)", setup="")
    ends((EXAMPLES / "select.metta").read_text(), "(taken (b c a a) complete)", setup="")
    published = "true" if mode[0] == "petta" else "()"
    ends((EXAMPLES / "context.metta").read_text(),
         "((Accepted b1 7))\n(History (Accepted a1 7) (taken () complete))\n"
         f"((Accepted a1 7))\n()\n()\n{published}\n((Accepted b2 7))", setup="", stress=True)
    # Drive both protocols to exhaustion without ever increasing the budget.
    # A work owner and its residual have to survive between directives.
    for source in ("(work-new (inspect k))", "(work:then (lookup k) width)"):
        pulls = run(f"""!(bind! &owner (new-space))
            !(let $h {source} (let () (work-budget $h 1) (add-atom &owner (held $h))))
            """ + "!(match &owner (held $h) (work-take $h 8))\n" * 320)
        answers = []
        complete = False
        for line in pulls.splitlines():
            if line in ("true", "()"):
                continue
            result = re.fullmatch(r"\(taken \(([0-9 ]*)\) (paused|complete)\)", line)
            if not result or (complete and line != "(taken () complete)"):
                raise AssertionError((mode, source, line))
            answers.extend(result[1].split())
            complete = result[2] == "complete"
        if not complete or answers != ["3", "3", "0"]:
            raise AssertionError((mode, source, complete, answers))
    normal = "3\n3\n0" if mode[0] == "petta" else "3, 3, 0"
    ends((EXAMPLES / "inspect.metta").read_text(), normal + "\n(Results 3 99 0)",
         setup="", stress=True)
    ends((EXAMPLES / "changing_world.metta").read_text(),
         "((Pair red red))\n(taken ((Pair red red) (Pair blue blue)) complete)\n"
         "((Pair red red) (Pair red blue) (Pair blue red) (Pair blue blue))", setup="")
    ends("""!(let* (($h (work-new (inspect k))) (() (work-budget $h 1))
                    ($a (work-take $h 1)) ($b (work-take $h 1)) (() (work-budget $h 0)))
              (R $a $b (work-take $h 8)))""",
         "(R (taken () paused) (taken () paused) (taken (3 3 0) complete))")
    ends("!(let $h (work:then (void) width) (work-take $h 1))", "(taken () complete)")
    ends("""!(let* (($h (work:then (choices) after)) ((taken () paused) (work-take $h 1))
                    ($a (work-take $h 1)) (() (work-cancel $h))) $a)
            !(collapse (match &self (got $a) $a))""", "(taken (a) more-possible)\n(a)")
    alias = run("""!(let* (($h (work:then (fresh) echo)) ((taken () paused) (work-take $h 1)))
                    (work-take $h 3))""", stress=True)
    if not re.search(r"\(taken \(\(Pair (\$[^ ]+) \1\)\) complete\)$", alias):
        raise AssertionError((mode, alias))
    ends(EDIT.replace("BODY", """(match $s (Work:Input $t (Pair A B))
             (match $s (Work:Next $t width)
               (let* (($w (add-atom $s (Work:Next $t fake)))
                      (() (work:replace $h $t other))) (work-take $h 2))))""")
         + "\n!(collapse (match &self pulled yes))", "(taken (99) complete)\n(yes)", stress=True)
    ends(FRONTIER.replace("BODY", """(match $s (Work:Pending $t "3" $p Work:Select)
          (let* (($w (add-atom $s fake)) (() (work:select $h $t))
                 (() (work-budget $h 0))) (work-take $h 8)))"""),
         "(taken (b c a a) complete)")
    ends(FRONTIER.replace("BODY", """(let* ((() (work-route $h fifo)) (() (work-route $h ratio))
              (() (work-budget $h 0))) (work-take $h 8))"""), "(taken (a c b a) complete)")
    # Neither a pending packet nor a budget pause establishes failure.
    ends("""!(let* (($h (work:then (lookup k) width)) ($p (work-exists $h))
                    ($z (work-exists $h)) ($r (work-take $h 1))
                    ($e (work-count $h)) ($x (work-count $h)))
               (R $p $z $r $e $x))""",
         "(R (exists unknown paused) (exists True more-possible) (taken (3) more-possible) "
         "(counted 0 paused enumerate) (counted 1 paused enumerate))")
    ends("""!(let* (($h (work:then (lookup k) width)) (() (work-budget $h 1))
                    ($p (work-take $h 1)) ($s (work:view $h)) (() (work-budget $h 0))
                    ($q (work-take $h 1)) ($r (work-take $h 1)))
               (R $p (match $s (Work:State $a) $a) $q $r))""",
         "(R (taken () paused) paused (taken () paused) (taken (3) more-possible))")
    ends("""(= (twice $x) (left-value $x)) (= (twice $x) (right-value $x))
            !(let* (($h (work:then (choices) twice)) ($p (work-take $h 3))
                    ($r (work-take $h 3)) ($v (work-take $h 1))) (R $p $r $v))""",
         "(R (taken () paused) (taken ((left-value a) (right-value a)) paused) "
         "(taken ((left-value a)) more-possible))", stress=True)
    ends("""(: saved-first (-> Number Number)) (= (saved-first $x) $x)
            (: saved-second (-> Number Number)) (= (saved-second $x) (+ $x 1)) (= (inp) 41)
         """ + EDIT.replace("(before) width", "(inp) saved-first")
         .replace("BODY", "(let () (work:replace $h $t saved-second) (work-take $h 2))"),
         "(taken (42) complete)")
    # A rejected expression in consumer position must neither run nor
    # consume the packet. Its old consumer still receives the original input.
    ends(EDIT.replace("BODY", """(let $v (collapse (work:replace $h $t (after forbidden)))
                                         (work-take $h 2))""") +
         " !(collapse (match &self (got $v) $v))", "(taken (3) complete)\n()")
    refused = run("""!(bind! &holder (new-space))
        !(let $h (work:then (before) width) (add-atom &holder (Held $h)))
        !(match &holder (Held $h) (work-take $h 1))
        !(collapse (match &holder (Held $h) (let $s (work:view $h)
            (match $s (Work:Pending $ticket $n $p Work:Replace)
                (work:replace $h $ticket missing)))))
        !(match &holder (Held $h) (work-take $h 2))
        !(collapse (match &self pulled yes))""", stress=True)
    if "WorkIncompatibleConsumer" not in refused or not refused.endswith(
            "(taken (3) complete)\n(yes)"):
        raise AssertionError((mode, refused))
    checks = [
        ("(work:replace $h $t missing)", "WorkIncompatibleConsumer"),
        ("(work:replace $h $t (after forbidden))", "WorkIncompatibleConsumer"),
        ("(work:replace $h $t typed)", "WorkIncompatibleConsumer"),
        ('(work:replace $h (NativeHandle "work-ticket" 3) other)', "WorkStaleTicket"),
        ("(let $g (work:then (choices) width) (work:replace $g $t other))", "WorkStaleTicket"),
        ("(let $_ (work:replace $h $t other) (work:replace $h $t other))", "WorkStaleTicket"),
        ("(let $_ (work-take $h 0) (work:replace $h $t other))", "WorkStaleTicket"),
        ("(let $_ (add-atom &self (= (new) 12)) (work:replace $h $t other))", "WorkStaleTicket"),
        ("(work:select $h $t)", "WorkSelectionRefused"),
    ]
    typed = "(: typed (-> Number Number)) (= (typed $x) $x)\n"
    for body, reason in checks:
        out = run(typed + EDIT.replace("BODY", body))
        if not out.endswith(" " + reason + ")"):
            raise AssertionError((mode, body, out, reason))
    out = run(typed + "(: next (-> Number Number)) (= (next $x) 9)\n" +
              EDIT.replace("(before) width", "(before) typed")
              .replace("BODY", "(work:replace $h $t next)"))
    if not out.endswith(" WorkIncompatibleConsumer)"):
        raise AssertionError((mode, out))
    print("PASS", *mode, "owned continuation cuts, selection, edits and refusal")


if __name__ == "__main__":
    for profile in [("he",), ("he", "--profile", "he-dtt"), ("petta",)]:
        check(str(Path(sys.argv[1]).absolute()), profile)
