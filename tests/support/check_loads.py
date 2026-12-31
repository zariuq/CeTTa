#!/usr/bin/env python3
"""Files that branches load while others work.

A file holds up nobody but those who want the same file in the same space, and is loaded
there once, whoever asks for it.  The others see its rows as they come, unless it is loaded
in a transaction: then all of it is there at one moment.

In each program the branches give each other signs outside, so that what is to happen at
the same time does, however slow the machine is."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import resource
import subprocess
import tempfile

# The files, which lie beside the program.
FILES = {
    "signs": """!(import! &self (library fs))
!(import! &self (library io))
(= (gives $sign) (fs:append-text $sign "x\\n"))
(= (until $sign $left)
   (if (== $left 0) never
       (if (fs:exists $sign) seen (progn (io:sleep 5) (until $sign (- $left 1))))))""",
    # Says that it is being loaded, and waits for another branch.
    "waits": """!(import! &self signs)
(row 1)
!(gives READ)
!(let $sign (until CHANGED 200) (add-atom &self (the-file $sign)))
(row 2)""",
    "five": "(row 5)",
    "brings": "(x 1)",
    "brings_and_stops": "(x 1)\n!(/ 1 0)",
    # The first half waits a while for somebody who sees it.
    "halves": """!(import! &self signs)
(half 1)
!(until CHANGED 30)
(half 2)
(= (halves) (msort (collapse (match &self (half $x) $x))))""",
    "two_files": "!(import! &self five)\n!(import! &self halves)",
    "outer": "!(import! &self waits)",
    "outer_halves": "(half 0)\n!(import! &self halves)\n(half 3)",
    # What it does outside tells how often it has been loaded.
    "acts": """!(import! &self signs)
(row 1)
!(gives NOTES)
!(io:sleep 200)
(row 2)
(= (price $n) (* 10 $n))""",
    "only_acts": "!(import! &self signs)\n!(gives NOTES)\n!(io:sleep 200)",
    "outer_acts": "!(import! &self only_acts)",
    "acts_long": "!(import! &self signs)\n(row 1)\n!(gives NOTES)\n!(gives READ)\n!(io:sleep 1300)\n(row 2)",
    # The first who loads it finds that nothing is ready.
    "fails_once": """!(import! &self signs)
(row 1)
!(if (fs:exists NOTES) () (progn (gives NOTES) (io:sleep 200) (/ 1 0)))
(row 2)""",
    "fails_after_five": "!(import! &self five)\n(row 6)\n!(/ 1 0)",
    "priced": "(= (price $n) (* 10 $n))",
    "names_and_fails": """!(import! &self signs)
!(import-as! &self priced k)
!(gives READ)
!(until CHANGED 4000)
!(/ 1 0)""",
    # The same in a file that is loaded whole while that one waits, and in one that fails, too.
    **{f"names_too_and_{ends}": f"""!(import! &self signs)
!(until READ 4000)
!(import-as! &self priced k)
!(gives CHANGED)
!(until NOTES 4000)
!({does})""" for ends, does in (("stands", "gives READ"), ("fails", "/ 1 0"))},
    # One of its branches goes on when another has raised an error.
    "branches_and_fails": """!(import! &self signs)
(row 1)
!(hyperpose ((progn (io:sleep 100) (add-atom &self (row 2)) (io:sleep 300) (add-atom &self (row 3)) done)
             (progn (io:sleep 200) (/ 1 0))))
(row 4)""",
    # Everything can take it: it has one function, for a map holds one row that begins with `=`.
    "brings_and_fails": """(= (until $sign $left)
   (if (== $left 0) never
       (if (__cetta_lib_fs_exists $sign) seen (let $_ (__cetta_lib_io_wait_ready 5) (until $sign (- $left 1))))))
(x 1)
(y 2)
!(__cetta_lib_fs_append_text READ "x")
!(until CHANGED 4000)
!(/ 1 0)""",
    # Its space goes to the module's store when it is linked there.
    "links_and_fails": """(row 1)
!(add-atom &self (row 2))
!(import-as! &self priced k)
!(add-atom &self (row 3))
!(remove-atom &self (row 0))
!(/ 1 0)""",
    # Only the first who loads it waits.
    "first_waits": """!(import! &self signs)
(row 1)
!(if (fs:exists NOTES) () (progn (gives NOTES) (gives READ) (until CHANGED 4000)))
(row 2)""",
    # Waits only where it finds the row that a transaction has written.
    "waits_if_told": """!(import! &self signs)
(row 1)
!(if (== (collapse (match &self (slowly) 1)) ()) ()
     (let $sign (until CHANGED 200) (add-atom &self (the-file $sign))))""",
    # Acts only where it finds the row that a transaction has written, and otherwise waits for that.
    "acts_if_told": """!(import! &self signs)
!(if (== (collapse (match &self (acting) 1)) ()) (until READ 4000)
     (progn (gives NOTES) (progn (gives READ) (until CHANGED 200))))""",
    # Each imports the next, once all are being loaded.
    **{f"ring_{one}": f"""!(import! &self signs)
({one} 1)
!(gives {sign})
!(until {other} 4000)
!(import! &self ring_{following})
({one} 2)""" for one, sign, other, following in (("a", "READ", "CHANGED", "b"), ("b", "CHANGED", "READ", "a"))},
    # Two of these are loaded at once, or neither sees the other.
    **{name: f"""!(import! &self signs)
(row {name})
!(gives {sign})
!(let $sign (until {other} 200) (add-atom &notes ({name} $sign)))""" for name, sign, other in (
        ("one", "READ", "CHANGED"), ("other", "CHANGED", "READ"))},
    # Each says that it is being loaded, and waits until both have said so.
    "both_at_once": """!(import! &self signs)
(= (until-both $sign $left)
   (if (== $left 0) never
       (if (== (fs:read-text $sign) "x\\nx\\n") seen (progn (io:sleep 5) (until-both $sign (- $left 1))))))
(row 1)
!(gives READ)
!(let $sign (until-both READ 4000) (add-atom &notes (loaded $sign)))""",
    # It wants the job that another keeps.
    "takes": """!(import! &self (library lib_transform))
!(let $n (once (transform &jobs (take (job $n)) $n)) (add-atom &notes (took $n)))
(taken)""",
    # Fails where it finds that row, once it is loaded into another space, too.
    "fails_here": """!(import! &self signs)
!(if (== (collapse (match &self (here) 1)) ()) (progn (gives READ) (until CHANGED 4000)) (progn (until READ 4000) (/ 1 0)))""",
    # Imports nothing itself.
    "until_noted": """(= (spins $left) (if (== $left 0) never (if (__cetta_lib_fs_exists NOTES) seen (spins (- $left 1)))))
!(__cetta_lib_fs_append_text CHANGED "x\n")
!(spins 200000)""",
    # Each names the other as a module, once both are being loaded.
    **{f"names_{one}": f"""!(import! &self signs)
!(gives {sign})
!(until {other} 200)
!(import-as! &self names_{following} {following})""" for one, sign, other, following in (
        ("a", "READ", "CHANGED", "b"), ("b", "CHANGED", "READ", "a"))},
    # Its space links two modules before all of it is there.
    "links": """(row 1)
!(import-as! &self priced k)
(row 2)
(row (deep (term "three")))
!(import-as! &self five m)
!(add-atom &self (row 4))
(= (dear $n) (+ 1 (k:price $n)))
(row 6)""",
    "links_one": "(row 1)\n!(import-as! &self five m)\n(row 2)",
    "rows_and_word": "(row 1)\n(row (deep (term \"two\")))\n(= (cost $n) (* 10 $n))",
    "many_rows": "(row 0 first)\n!(add-atom &board (begun yes))\n" +
                 "\n".join(f'(row {i} (of "text {i}"))' for i in range(1, 30001)),
    # The program has one of its own by that name.
    "clashes": "!(import! &self signs)\n(= (price $n) $n)\n!(gives READ)\n!(until CHANGED 4000)",
}
HEAD = "!(import! &self signs)\n"


def beside(*branches):
    return f"!(collapse (hyperpose ({' '.join(branches)})))"


def waits(loads, does="(transaction (add-atom &marks (mark 1)))", space="&self"):
    """One branch LOADS the file that waits until the other has done what it DOES."""
    return HEAD + f"""(= (loads) (let $_ (collapse {loads}) loaded))
(= (does) (let* (($_ (until READ 4000)) ($_ (collapse {does})) ($_ (gives CHANGED))) did))
{beside("(loads)", "(does)")}
!(collapse (match {space} (the-file $sign) $sign))"""


GONE_ON = (r"^\(loaded did\)\n\(seen\)$", [])


def wanted(made, does, there="(collapse (get-atoms &there))"):
    """One branch DOES something to a space, which is MADE so, when a file that is to fail has brought it."""
    return HEAD + f"""!(bind! &there {made})
{beside(FAILS.format("(import! &there brings_and_fails)"), f"(let* (($_ (until READ 4000)) ($_ (collapse {does})) ($_ (gives CHANGED))) did)")}
!{there}"""


def appears(loads, seen="(match &self (half $x) $x)", look="(halves-there)", way="transaction", whole="(1 2)"):
    """One branch LOADS the halves, while the other LOOKs all the time at what is there."""
    return HEAD + f"""(= (halves-there) (msort (collapse {seen})))
(= (looks $last $left)
   (if (== $left 0) (never)
     (let $all {look}
       (if (== $all $last) (progn (io:sleep 1) (looks $last (- $left 1)))
         (progn (if (== $last none) (gives READ) (if (== $all {whole}) () (gives CHANGED)))
           (if (== $all {whole}) ($all) (let $more (looks $all (- $left 1)) (cons-atom $all $more))))))))
(= (loads) (let $_ (until READ 4000) ({way} (progn {loads} loaded))))
{beside("(loads)", "(looks none 4000)")}"""


SPACE = "!(add-atom &there (row 0))\n"
FAILS = "(case (catch {}) (((Error $_ (ImportUndoIncomplete $_ $_ $_)) half-undone) ((Error $_ $_) failed) ($_ loaded)))"
ROWS = "!(msort (collapse (match &self (row $x) $x)))"
# What each prints, how often a file has said that it was loaded, and how many branches have
# to run at once where that is more than two.
CASES = {
    # Whatever another does meanwhile, it is not held up.
    **{f"a file is loaded, and {what}": (waits("(import! &self waits)", does), *GONE_ON) for what, does in (
        ("a transaction ends", "(transaction (add-atom &marks (mark 1)))"),
        ("a transaction acts outside", "(transaction (progn (add-atom &marks (mark 1)) (fs:exists READ)))"),
        ("a space gets a name", "(bind! &fresh (new-space))"),
        ("a space is named by what is put there", "(add-atom &fresh (mark 1))"),
        ("a setting is changed", "(pragma! max-stack-depth 5000)"),
        ("another file is loaded", "(import! &self five)"),
        ("another file is loaded in a transaction", "(transaction (import! &self five))"),
        ("another file is included", "(include five)"),
        ("two others are loaded", "(import! &self (five halves))"),
        ("a module is loaded", "(import-as! &self five k)"),
        ("a library is loaded", "(import! &self (library str))"))},
    # And so on every way by which files are loaded.
    **{f"a transaction ends while a file is {how}": (SPACE + waits(loads, space=space), *GONE_ON) for how, loads, space in (
        ("included", "(include waits)", "&self"),
        ("loaded into a space", "(import! &there waits)", "&there"),
        ("loaded into a new one", "(import! &made waits)", "&made"),
        ("loaded by a file", "(import! &self outer)", "&self"),
        ("loaded by a file into a new space", "(import! &made outer)", "&made"),
        ("loaded as a module", "(import-as! &self waits k)", "&self"),
        ("loaded as a module into a new space", "(import-as! &made waits k)", "&made"),
        ("loaded in a list", "(import! &self (five waits))", "&self"),
        ("loaded in a list into a new space", "(import! &made (five waits))", "&made"),
        ("loaded in a transaction", "(transaction (import! &self waits))", "&self"),
        ("loaded by a file in a transaction", "(transaction (import! &self outer))", "&self"))},
    "a transaction ends while a rule loads a file": (HEAD + """!(import! &self waiting)
!(await (transform &go (take load) (progn (import! &self waits) (println! loaded))))
!(await (transform &go (take do)
   (let* (($_ (until READ 4000)) ($_ (transaction (add-atom &marks (mark 1)))) ($_ (gives CHANGED))) (println! did))))
!(progn (add-atom &go load) (add-atom &go do))
!(collapse (match &self (the-file $sign) $sign))""", r"(?s)\A(?=.*^did$)(?=.*^loaded$).*^\(seen\)$", []),

    # Who reads beside it sees a file that is loaded in a transaction whole or not at all, and
    # any other as far as it is.
    "a file appears as it is loaded": (
        appears("(import! &self halves)", way="progn"), r"^\(loaded \(\(\) \(1\) \(1 2\)\)\)$", []),
    "a file appears under a new name as it is loaded": (
        appears("(import! &made halves)", "(match &made (half $x) $x)", way="progn"), r"^\(loaded \(\(\) \(1\) \(1 2\)\)\)$", []),
    **{f"a file that is {how} in a transaction appears at one moment{to}": (
        setup + appears(loads, seen, look, whole=whole), rf"^\(loaded \(\(\) {re.escape(whole)}\)\)$", [])
       for how, setup, loads, seen, whole in (
           ("loaded", "", "(import! &self halves)", "(match &self (half $x) $x)", "(1 2)"),
           ("included", "", "(include halves)", "(match &self (half $x) $x)", "(1 2)"),
           ("loaded into a space", SPACE, "(import! &there halves)", "(match &there (half $x) $x)", "(1 2)"),
           ("loaded into a new space", "", "(import! &made halves)", "(match &made (half $x) $x)", "(1 2)"),
           ("loaded with another", "", "(import! &self (five halves))", "(match &self (half $x) $x)", "(1 2)"),
           ("loaded with another into a new space", "", "(import! &made (five halves))", "(match &made (half $x) $x)", "(1 2)"),
           ("loaded by a file", "", "(import! &self outer_halves)", "(match &self (half $x) $x)", "(0 1 2 3)"),
           ("loaded by a file into a new space", "", "(import! &made outer_halves)", "(match &made (half $x) $x)", "(0 1 2 3)"))
       for to, look in (("", "(halves-there)"), (" to a transaction", "(transaction (halves-there))"))},
    "a file that is loaded in a transaction appears at one moment to a rule": (HEAD + """!(import! &self waiting)
!(await (transform &self (, (read (half $x)) (let $all (msort (collapse (match &self (half $y) $y)))))
                   (progn (println! (saw $all)) (gives READ))))
!(await (transform &go (take load) (println! (transaction (progn (import! &self halves) loaded)))))
!(add-atom &go load)""", r"(?s)\A(?=.*^loaded$).*^\(saw \(1 2\)\)$", []),
    "a file that is loaded in a transaction fails, and nobody has seen it": (HEAD + f"""
(= (loads) (let $r (catch (transaction (import! &self fails_after_five))) (let $_ (gives CHANGED) failed)))
(= (looks $left)
   (let $all (collapse (match &self (row $x) $x))
     (if (== $all ()) (if (fs:exists CHANGED) nothing (progn (io:sleep 1) (looks (- $left 1)))) (saw $all))))
{beside("(loads)", "(looks 4000)")}
!(import! &self five)
{ROWS}""", r"^\(failed nothing\)\ntrue\n\(5\)$", []),

    # The same file at once: it is loaded once, and whoever wants it finds all of it.
    **{f"branches load the same file at once{how}": (HEAD + f"""(= (loads) (let $_ {loads} (msort (collapse (match {space} (row $x) $x)))))
{beside(*["(loads)"] * 3)}""", r"^\(\(1 2\) \(1 2\) \(1 2\)\)$", ["x"]) for how, loads, space in (
        ("", "(import! &self acts)", "&self"),
        (" into a new space", "(import! &made acts)", "&made"),
        (", each in a transaction", "(transaction (import! &self acts))", "&self"),
        (", each in a transaction, into a new space", "(transaction (import! &made acts))", "&made"))},
    "it takes more than a second": (HEAD + f"""(= (loads) (let $_ (import! &self acts_long) (msort (collapse (match &self (row $x) $x)))))
{beside("(loads)", "(let $_ (until READ 4000) (loads))")}""", r"^\(\(1 2\) \(1 2\)\)$", ["x"]),

    # Who has acted outside keeps what it has loaded until it is decided, and longer than a
    # turn: whoever wants the same file finds it loaded then, and need not act again.
    **{f"transactions load a file whose form acts, {which}": (HEAD + f"""
(= (loads $sign) (transaction {does}))
{beside("(loads READ)", "(loads CHANGED)")}""", r"^\(loaded loaded\)$", ["x"]) for which, does in (
        ("which leaves nothing", "(progn (import! &self only_acts) loaded)"),
        ("and go on", "(progn (import! &self only_acts) (progn (io:sleep 1300) loaded))"),
        ("each after another act", "(progn (gives $sign) (progn (import! &self only_acts) (progn (io:sleep 1300) loaded)))"),
        ("each in a transaction inside", "(progn (transaction (import! &self only_acts)) (progn (io:sleep 1300) loaded))"),
        ("which a file loads", "(progn (import! &self outer_acts) (progn (io:sleep 1300) loaded))"),
        ("into a new space", "(progn (import! &made only_acts) (progn (io:sleep 1300) loaded))"))},
    "a transaction has loaded a file whose form acts, and a branch wants it": (HEAD + f"""
{beside("(transaction (progn (import! &self only_acts) (progn (gives READ) (progn (io:sleep 1300) loaded))))",
        "(let* (($_ (until READ 4000)) ($_ (import! &self only_acts))) other)")}""", r"^\(loaded other\)$", ["x"]),
    "it fails, and that branch loads the file itself": (HEAD + f"""
{beside(FAILS.format("(transaction (progn (import! &self only_acts) (progn (gives READ) (progn (io:sleep 300) (/ 1 0)))))"),
        "(let* (($_ (until READ 4000)) ($_ (import! &self only_acts))) other)")}""", r"^\(failed other\)$", ["x", "x"]),
    "of two transactions that load the same file one acts": (HEAD + f"""
{beside("(transaction (progn (add-atom &self (acting)) (progn (import! &self acts_if_told) loaded)))",
        "(let* (($sees (transaction (import! &self acts_if_told))) ($_ (gives CHANGED))) other)")}""", r"^\(loaded other\)$", ["x"]),
    "a transaction and another branch load the same file at once": (HEAD + f"""
(= (loads) (progn (import! &self acts) loaded))
{beside("(transaction (loads))", "(loads)", "(transaction (loads))")}
{ROWS}""", r"^\(loaded loaded loaded\)\n\(1 2\)$", ["x"]),
    # Nobody else finds what a transaction loads, and so nobody waits for that.
    "a branch loads the file that a transaction is loading": (HEAD + f"""
{beside("(transaction (progn (add-atom &self (slowly)) (import! &self waits_if_told) loaded))",
        "(let* (($_ (io:sleep 200)) ($_ (import! &self waits_if_told)) ($_ (gives CHANGED))) other)")}
{ROWS}
!(collapse (match &self (the-file $sign) $sign))""", r"^\(loaded other\)\n\(1\)\n\(\)$", []),
    "branches load the same module at once": (HEAD + f"""
{beside("(let $_ (import-as! &self acts k) (k:price 2))", "(let $_ (import-as! &self acts m) (m:price 3))")}""",
        r"^\(20 30\)$", ["x"]),
    # Its rows are there as the module's, and once more.
    "branches import what a module has loaded": (HEAD + f"""!(import-as! &self acts k)
{beside(*["(import! &self acts)"] * 3)}
{ROWS}""", r"^\(true true true\)\n\(1 1 2 2\)$", ["x"]),
    "a branch names a module and imports its file, which another still loads": (HEAD + f"""
{beside("(import! &self first_waits)",
        "(let* (($_ (until READ 4000)) ($_ (import-as! &self first_waits k)) ($_ (import! &self first_waits))) both)",
        "(let* (($_ (until READ 4000)) ($_ (io:sleep 300)) ($_ (gives CHANGED))) told)")}
{ROWS}""", r"^\(true both told\)\n\(1 1 2 2\)$", ["x"], 3),
    "who has waited for a file that fails loads it himself": (HEAD + f"""
(= (loads) {FAILS.format("(import! &self fails_once)")})
!(msort (collapse (hyperpose ((loads) (loads)))))
{ROWS}""", r"^\(failed loaded\)\n\(1 2\)$", ["x"]),
    # Neither waits for the other: each finds the other's file as far as it is.
    "two files import each other, and each is loaded by another branch": (HEAD + f"""
{beside("(import! &self ring_a)", "(import! &self ring_b)")}
!(msort (collapse (match &self (a $x) $x)))
!(msort (collapse (match &self (b $x) $x)))""", r"^\(true true\)\n\(1 2\)\n\(1 2\)$", []),

    "modules name each other, and each is loaded by another branch": (HEAD + f"""
(= (names $file $prefix) (case (catch (import-as! &self $file $prefix)) (((Error $_ ($what $_)) $what) ($_ loaded))))
{beside("(names names_a k)", "(names names_b m)")}""", r"^\(ModuleImportCycle ModuleImportCycle\)$", []),
    # The file waits for the job, and who keeps that wants the file.
    "who keeps what a file waits for wants the file": (HEAD + f"""!(import! &self (library lib_transform))
!(add-atom &jobs (job 1))
(= (keeps)
   (transaction (let* (($n (once (transform &jobs (take (job 1)) 1))) ($_ (gives READ)) ($_ (io:sleep 300)) ($_ (import! &self takes)))
     (did $n (collapse (match &self (taken) 1))))))
{beside("(keeps)", "(let $_ (until READ 4000) (import! &self takes))")}
!(collapse (match &self (taken) 1))
!(collapse (get-atoms &notes))""", r"^\(\(did 1 \(\)\) true\)\n\(1\)\n\(\)$", []),

    # What a branch has made goes to the store of the first module that it links, and so does
    # the rest of the file.
    **{f"a file links modules into {what} that a branch has made": (HEAD + f"""
(= (loads) {way.format(f"""(let* (($made {made}) ($_ (import! $made links)))
   (made (msort (collapse (match $made (row $x) $x))) (collapse (match $made (= (dear $n) $is) $is))))""")})
{beside("(loads)", "(loads)")}""", r'^\((\(made \(1 2 4 5 6 \(deep \(term "three"\)\)\) \(\(\+ 1 \(k:price \$V\d\)\)\)\) ?){2}\)$', [])
       for what, made, way in (
           ("a space", "(new-space)", "{}"), ("a set", "(new-space set)", "{}"), ("a queue", "(new-space queue)", "{}"),
           ("a space in a transaction", "(new-space)", "(transaction {})"))},
    # Another branch can do it at any time, too.
    **{f"another branch links a module into the space while the file's {part} are read": (f"""
!(bind! &board (new-space))
(= (seen $what) (if (== (collapse (match &board ($what $x) $x)) ()) (seen $what) yes))
(= (loads) (let* (($made (new-space)) ($_ (add-atom &board (box $made))) ($_ (import! $made many_rows)))
   (rows-there (length (collapse (match $made (row $x $text) $x))) (length (collapse (match $made (row $x (of $text)) $text))))))
(= (links) (let* (($_ (seen {sign})) ($space (car-atom (collapse (match &board (box $x) $x)))) ($_ (import-as! $space priced k)))
   (linked (seen {sign}))))
{beside("(loads)", "(links)")}""", r"^\(\(rows-there 30001 30000\) \(linked yes\)\)$", []) for part, sign in (("forms", "box"), ("rows", "begun"))},
    # The transaction rests on its own space, and on nothing that was there only meanwhile.
    "a file links a module into the space of a transaction, and the transaction ends": (f"""
(= (tries $made) (let $_ (import! $made links_one) (msort (collapse (match $made (row $x) $x)))))
""" + "\n".join([beside("(tries (new-space))", "(transaction (tries (new-space)))")] * 4),
        r"\A(\(\(1 2 5\) \(1 2 5\)\)\n){4}\Z", []),
    # What the instance of a module holds is copied into the store of the branch.
    "a file that has a name already is loaded into a space that a branch has made": (f"""
!(import-as! &self rows_and_word k)
(= (loads) (let* (($made (new-space)) ($_ (import! $made rows_and_word)))
   (made (collapse (match $made (row $x) $x)) (collapse (match $made (= (cost $n) $is) $is)))))
{beside("(loads)", "(transaction (loads))")}""", r'^\((\(made \(1 \(deep \(term "two"\)\)\) \(\(\* 10 \$V\d\)\)\) ?){2}\)$', []),
    # A later one can lie where an earlier one was.
    "a file is loaded into one space after another that a branch has made": (f"""
(= (loads) (let* (($made (new-space)) ($_ (import! $made five))) (collapse (match $made (row $x) $x))))
""" + "\n".join([beside("(loads)", "(transaction (loads))", "(loads)")] * 8), r"\A(\(\(5\) \(5\) \(5\)\)\n){8}\Z", []),

    # Two files at once.
    "two files are loaded at once": (HEAD + f"""
{beside("(import! &self one)", "(import! &self other)")}
{ROWS}
!(msort (collapse (get-atoms &notes)))""", r"^\(true true\)\n\(one other\)\n\(\(one seen\) \(other seen\)\)$", []),
    "two files are loaded at once into the same new space": (HEAD + f"""
{beside("(import! &made one)", "(import! &made other)")}
!(msort (collapse (match &made (row $x) $x)))
!(msort (collapse (get-atoms &notes)))""", r"^\(true true\)\n\(one other\)\n\(\(one seen\) \(other seen\)\)$", []),
    "one file is loaded at once into two spaces": (HEAD + f"""
{beside("(import! &made both_at_once)", "(import! &self both_at_once)")}
!(collapse (match &made (row $x) $x))
{ROWS}
!(collapse (get-atoms &notes))""", r"^\(true true\)\n\(1\)\n\(1\)\n\(\(loaded seen\) \(loaded seen\)\)$", []),

    # A new name means one space from the beginning, whoever has given it.
    "somebody writes to the new space while a file is loaded into it": (HEAD + f"""
(= (writes) (let* (($_ (until READ 4000)) ($_ (add-atom &made (row 9))) ($_ (gives CHANGED))) wrote))
{beside("(import! &made waits)", "(writes)")}
!(msort (collapse (match &made (row $x) $x)))
!(collapse (match &made (the-file $sign) $sign))""", r"^\(true wrote\)\n\(1 2 9\)\n\(seen\)$", []),
    "somebody writes to the new space while a module is loaded into it": (HEAD + f"""
(= (writes) (let* (($_ (until READ 4000)) ($_ (add-atom &made (row 9))) ($_ (gives CHANGED))) wrote))
{beside("(import-as! &made waits k)", "(writes)")}
!(msort (collapse (match &made (row $x) $x)))
!(collapse (match &made (the-file $sign) $sign))""", r"^\(true wrote\)\n\(1 2 9\)\n\(seen\)$", []),
    "somebody writes to the new space while a file is loaded into it in a transaction": (HEAD + f"""
(= (writes) (let* (($_ (until READ 4000)) ($_ (add-atom &made (row 9))) ($_ (gives CHANGED))) wrote))
{beside("(transaction (progn (import! &made waits) loaded))", "(writes)")}
!(msort (collapse (match &made (row $x) $x)))
!(collapse (match &made (the-file $sign) $sign))""", r"^\(loaded wrote\)\n\(1 2 9\)\n\(seen\)$", []),
    # The file is loaded: it is not loaded again into what the name means then.
    "the name is bound again while a file is loaded into its space": (HEAD + f"""
{beside("(import! &made first_waits)",
        "(let* (($_ (until READ 4000)) ($_ (collapse (bind! &made (new-space)))) ($_ (gives CHANGED))) bound)")}
!(collapse (match &made (row $x) $x))""", r"^\(true bound\)\n\(\)$", ["x"]),

    # What a file has loaded whole before it fails is loaded.
    "a file fails when it has loaded another": (HEAD + f"""
{beside(FAILS.format("(import! &self fails_after_five)"), "()")}
!(import! &self five)
{ROWS}
!(let $all (module-inventory!) (msort (collapse (match $all (loaded-module $name $_ relative-file) $name))))""",
        r'^\(failed \(\)\)\ntrue\n\(5\)\n\("five" "signs"\)$', []),
    # What it has written itself goes, and with that what the branches of its forms have written.
    "a file fails in one of its branches while another writes there": (HEAD + f"""
{beside(FAILS.format("(import! &self branches_and_fails)"), "(progn (io:sleep 100) (add-atom &self (row 9)) wrote)")}
!(io:sleep 300)
{ROWS}""", r"^\(failed wrote\)\n(\(\)\n)?\(9\)$", [], 4),
    "a file fails in one of its branches, which run at once": (HEAD + f"""
!{FAILS.format("(import! &self branches_and_fails)")}
{ROWS}""", r"^failed\n\(\)$", []),
    "a file fails in a space that a branch has made": (HEAD + f"""
(= (own $first)
   (let $space (new-space)
      (let* (($_ (add-atom $space (row 0))) ($how {FAILS.format("(import! $space links_and_fails)")}))
         ($how (collapse (get-atoms $space))))))
{beside("(own 1)", "(own 2)")}""", r"^\(\(failed \(\(row 0\)\)\) \(failed \(\(row 0\)\)\)\)$", []),
    "a file fails, and a step has called a function by its prefix": (HEAD + f"""
{beside(FAILS.format("(import! &self names_and_fails)"),
        "(progn (until READ 4000) (transaction (let $n (k:price 2) (progn (gives CHANGED) (io:sleep 300) (add-atom &self (got $n))))) stepped)")}
!(collapse (match &self (got $n) $n))""", r"^\(failed stepped\)\n\(\(k:price 2\)\)$", [], 2),
    # In a transaction a step means what it means by itself.
    **{f"while a file is loaded that fails, one {what} {how}": (wanted(made, way.format(does)), rf"^\(failed did\)\n\({left}\)$", [])
       for what, made, does, left in (
           ("adds the same row to a set", "(new-space set)", "(add-atom &there (x 1))", r"\(x 1\)"),
           ("adds the same row to a set if it is new", "(new-space set)", "(add-atom-nodup &there (x 1))", r"\(x 1\)"),
           ("adds the same row to a map", "(new-space map replace)", "(add-atom &there (x 1))", r"\(x 1\)"),
           ("gives a key of a map another value", "(new-space map replace)", "(add-atom &there (x 3))", r"\(x 3\)"),
           ("adds the same row to a bag", "(new-space)", "(add-atom &there (x 1))", r"\(x 1\)"),
           ("adds the same row to a bag if it is new, which it is not", "(new-space)", "(add-atom-nodup &there (x 1))", ""),
           ("adds the same row to a queue", "(new-space queue)", "(add-atom &there (x 1))", r"\(x 1\)"),
           ("takes a row of a set and puts it back", "(new-space set)",
            "(progn (remove-atom &there (x 1)) (add-atom &there (x 1)))", r"\(x 1\)"),
           ("puts a row in a set and takes it again", "(new-space set)",
            "(progn (add-atom &there (x 1)) (remove-atom &there (x 1)))", ""),
           ("loads a file with the same row", "(new-space set)", "(import! &there brings)", r"\(x 1\)"),
           ("derives the same row for a set", "(new-space set)", "(saturate &there ((same (read (y 2)) (make (x 1)))) 4)", r"\(x 1\)"),
           ("rejects a malformed derivation for a set", "(new-space set)", "(saturate &there ((rule same (read (y 2)) (make (x 1)))) 4)", ""),
           ("loads a file with the same row that fails, too", "(new-space set)", "(catch (import! &there brings_and_stops))", ""))
       for how, way in (("by itself", "{}"), ("in a transaction", "(transaction {})"),
                        ("in one inside another", "(transaction (transaction {}))"))},
    # What is undone has not been said.
    **{f"while a file is loaded that fails, one adds the same row to a set in a transaction that {what}": (
        wanted("(new-space set)", does), rf"^\(failed did\)\n\({left}\)$", []) for what, does, left in (
        ("fails", "(catch (transaction (progn (add-atom &there (x 1)) (/ 1 0))))", ""),
        ("has no answer", "(transaction (progn (add-atom &there (x 1)) (empty)))", ""),
        ("fails inside another", "(transaction (progn (catch (transaction (progn (add-atom &there (x 1)) (/ 1 0)))) (add-atom &there (y 2))))",
         r"\(y 2\)"))},
    # The first try has seen no mark, and wanted (x 1); then somebody has made one.
    "while a file is loaded that fails, a transaction begins again and wants another row": (HEAD + f"""!(bind! &there (new-space set))
(= (marks) (length (collapse (match &marks (mark $x) $x))))
(= (wants) (transaction (let $n (marks) (progn (let $row (if (== $n 0) (x 1) (y 2)) (add-atom &there $row)) (gives NOTES) (until MARKED 4000) (tried $n)))))
{beside(FAILS.format("(import! &there brings_and_fails)"), "(let* (($_ (until READ 4000)) ($how (wants)) ($_ (gives CHANGED))) $how)",
        "(let* (($_ (until NOTES 4000)) ($_ (add-atom &marks (mark 1))) ($_ (gives MARKED))) marked)")}
!(collapse (get-atoms &there))""", r"^\(failed \(tried 1\) marked\)\n\(\(y 2\)\)$", ["x"], 4),
    # A prefix has every owner that has given it.
    **{f"a file fails when it has given a prefix, and {what}": (HEAD + f"""
{beside("(let $how " + FAILS.format("(import! &self names_and_fails)") + " (let $_ (gives NOTES) $how))", other)}
!(let $price (k:price 2) (known $price))""", rf"^\(failed {said}\)\n\(known {price}\)$", ["x"]) for what, other, said, price in (
        ("nobody else has", "(let* (($_ (until READ 4000)) ($_ (gives CHANGED))) nothing)", "nothing", r"\(k:price 2\)"),
        ("another branch has, too", "(let* (($_ (until READ 4000)) ($_ (import-as! &self priced k)) ($_ (gives CHANGED))) named)", "named", "20"),
        ("another branch has in a transaction", "(let* (($_ (until READ 4000)) ($_ (transaction (import-as! &self priced k))) ($_ (gives CHANGED))) named)", "named", "20"),
        ("a file that is loaded has, too", FAILS.format("(import! &self names_too_and_stands)"), "loaded", "20"),
        ("a file that is loaded in a transaction has", FAILS.format("(transaction (import! &self names_too_and_stands))"), "loaded", "20"),
        ("a file that fails has, too", FAILS.format("(import! &self names_too_and_fails)"), "failed", r"\(k:price 2\)"))},
    "a file fails, and another loads it into another space": (HEAD + f"""!(add-atom &self (here))
{beside(FAILS.format("(import! &self fails_here)").replace("failed)", "(let $_ (gives CHANGED) failed))"),
        "(progn (io:sleep 100) (import! &there fails_here))")}
!(let $all (module-inventory!) (msort (collapse (match $all (loaded-module $name $_ relative-file) $name))))""",
        r'^\(failed true\)\n\("fails_here" "signs"\)$', []),
    "a library fails, and another has imported it": ("(mine k:find k:abs k:bit-count)\n" + "\n".join(
        beside(FAILS.format(f"(import-as! &self (library {library}) k)"), f"(import! &self (library {library}))")
        for library in ("str", "float", "integer")) + """
!((str:find "abcd" "c") (float:abs -1.5) (integer:bit-count 7))""", r"^\(failed true\)\n\(2 1.5 3\)$", []),
    "a file fails, and another has named the same module": (HEAD + f"""
{beside(FAILS.format("(import! &self names_and_fails)"),
        "(let* (($_ (until READ 4000)) ($_ (import-as! &self priced m)) ($_ (gives CHANGED))) named)")}
!(import-as! &self five other)
!(collapse (m:price 2))""", r"^\(failed named\)\ntrue\n\(20\)$", []),

    # The names of a library are there once it can be used.
    "others ask for a name of a library while a branch imports it": (f"""
(= (asks $last $left)
   (if (== $left 0) ()
     (let $answer (collapse (catch (__cetta_lib_io_submit 5)))
       (if (== $answer $last) (asks $last (- $left 1))
         (let $more (asks $answer (- $left 1)) (cons-atom $answer $more))))))
{beside("(import! &self (library io))", *["(asks none 60000)"] * 2)}""", r"\A(?!.*unavailable)\(true \(.*expected.*\)\)$", []),

    # What it writes and takes it writes and takes as anybody does.
    "a file wants the job that another keeps": (HEAD + f"""!(import! &self (library lib_transform))
!(add-atom &jobs (job 1))
(= (keeps)
   (transaction (let* (($n (once (transform &jobs (take (job 1)) 1))) ($_ (gives READ)) ($_ (io:sleep 200))) (did $n))))
{beside("(catch (keeps))", "(let $_ (until READ 4000) (import! &self takes))")}
!(collapse (get-atoms &notes))""", r"^\(\(did 1\) true\)\n\(\)$", []),
    "a file brings a row of which one has read all, who has acted": (HEAD + f"""
!(add-atom &self (row 0))
(= (reads)
   (transaction (let* (($all (collapse (match &self (row $x) $x))) ($_ (gives READ)) ($_ (io:sleep 200))) (read $all))))
{beside("(catch (reads))", "(let $_ (until READ 4000) (import! &self five))")}
{ROWS}""", r"^\(\(read \(0\)\) true\)\n\(0 5\)$", []),
    "another module is imported before one that has a clash": (HEAD + f"""!(add-atom &self (= (k:price $n) 7))
(= (clash) (case (catch (import-as! &self clashes k)) (((Error $what $_) (failed $what)) ($_ loaded))))
{beside("(clash)", "(let* (($_ (until READ 4000)) ($_ (import-as! &made five k)) ($_ (gives CHANGED))) other)")}""",
        r"^\(\(failed \(permission_error \(import_into &self\) .*\)\) other\)$", []),
    "a module has a clash while another is imported": (HEAD + SPACE + f"""!(add-atom &self (= (k:price $n) 7))
(= (clash) (case (catch (import-as! &self clashes k)) (((Error $what $_) (progn (gives NOTES) (failed $what))) ($_ loaded))))
{beside("(clash)", "(let* (($_ (until READ 4000)) ($_ (import-as! &there until_noted k))) other)")}""",
        r"^\(\(failed \(permission_error \(import_into &self\) .*\)\) other\)$", ["x"]),
}


def run(binary, workers, profile, name):
    text, right, wanted = CASES[name][:3]
    with tempfile.TemporaryDirectory(prefix="cetta-loads-", dir=os.environ.get("TMPDIR")) as folder:
        for file, lines in {**FILES, "program": text}.items():
            if len(lines) > 100000 and file not in text:
                continue
            for sign in ("READ", "CHANGED", "NOTES", "MARKED"):
                lines = lines.replace(sign, f'"{folder}/{sign.lower()}"')
            Path(folder, f"{file}.metta").write_text(lines + "\n")
        # In the default profile there is no inventory, no name is bound again, and all spaces are bags.
        if not profile and re.search(r"module-inventory!|bind! &made|new-space (set|map|queue)", text):
            profile = "extended"
        done = subprocess.run([binary, "--lang", "petta", *(["--profile", profile] if profile else []),
                               "--num-threads", str(workers), f"{folder}/program.metta"],
                              stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120,
                              preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CPU, (30, 30)))
        notes = Path(folder, "notes")
        noted = notes.read_text().split() if notes.exists() else []
    if done.returncode == 0 and re.search(right, done.stdout, re.M) and noted == wanted:
        return None
    return f"FAIL: {name} on {workers} workers, profile {profile or 'default'}, status {done.returncode}, noted {noted}\n{done.stdout}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--only", default="", help="those with this in their names")
    parser.add_argument("--profile", help="in this profile alone, instead of the default one and ai")
    options = parser.parse_args()
    binary = str(options.binary.resolve())
    cases = [(workers, profile, name) for name, case in CASES.items() if options.only in name
             for profile in ([options.profile] if options.profile else ["", "ai"])
             for workers in (2, 4) if workers >= (case[3] if len(case) > 3 else 2)]
    with ThreadPoolExecutor(options.jobs) as pool:
        failures = [text for text in pool.map(lambda case: run(binary, *case), cases) if text]
    assert not failures, "\n".join(failures[:int(os.environ.get("SHOW", 4))]) + f"\n{len(failures)} of {len(cases)} runs"
    print(f"PASS: files are loaded once, and hold up nobody else, in {len(cases)} runs")


if __name__ == "__main__":
    main()
