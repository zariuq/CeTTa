"""Check PeTTa's predicate boundary against the existing ordered answers."""
import locale
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
BIN = Path(sys.argv[1]).resolve()


def check(source, expected, machine, heap, quiet=False, time_locale=None, extended=True):
    # Run in one fixed locale. A time locale replaces only LC_TIME.
    env = dict(os.environ, CETTA_PETTA_SEARCH_MACHINE=machine,
               CETTA_PETTA_NATIVE_PRIORITY_HEAP=heap, LC_ALL="C.UTF-8")
    if time_locale:
        del env["LC_ALL"]
        env.update(LANG="C.UTF-8", LC_TIME=time_locale)
    flags = ["--no-results"] if quiet else []
    profile = ["--profile", "extended"] if extended else []
    run = subprocess.run([BIN, "--lang", "petta", *profile, *flags, source],
                         cwd=ROOT, env=env, text=True, capture_output=True, timeout=30)
    assert (run.returncode, run.stdout, run.stderr) == (0, expected, ""), (
        source, machine, heap, run.returncode, run.stdout, run.stderr, expected)


with tempfile.TemporaryDirectory() as work:
    # Identify the foreign interface independently of the answers under
    # test. Explicit native databases are available in either build.
    probe = Path(work) / "provider.metta"
    probe.write_text("!(import! &self lib_prolog)\n!(prolog:available?)\n")
    availability = subprocess.run([BIN, "--lang", "he", probe], cwd=ROOT, check=True,
                                  text=True, capture_output=True, timeout=30)
    assert availability.stdout in ("[()]\n[True]\n", "[()]\n[False]\n"), availability
    foreign = availability.stdout == "[()]\n[True]\n"

    source = Path(work) / "text.metta"
    source.write_text("""!(collapse (let $_ (translatePredicate (atom_concat $l $r ab)) ($l $r)))
!(collapse (let $_ (translatePredicate (atom_codes λ $codes)) $codes))
!(collapse (let $_ (translatePredicate (atom_chars ab $chars)) $chars))
!(collapse (let $_ (translatePredicate (char_code b $n)) $n))
!(collapse (let $_ (translatePredicate (sub_atom abc $i 1 $j $a)) ($i $j $a)))
!(collapse (let $_ (translatePredicate (number_codes 42 $cs)) $cs))
!(collapse (let $_ (translatePredicate (number_chars 42 $cs)) $cs))
!(collapse (let $result (callPredicate (Predicate (quote (atom_length abc $n)))) ($result $n)))
""", encoding="utf-8")
    for setting in "01":
        check(source, "(( ab) (a b) (ab ))\n((955))\n((a b))\n(98)\n"
              "((0 2 a) (1 1 b) (2 0 c))\n((52 50))\n((4 2))\n((true 3))\n",
              setting, "1", extended=False)


for setting in "01":
    check(ROOT / "tests/petta/working_dir_source.metta",
          "true\n" + str(ROOT / "tests/petta") + "\n", setting, "1")
    for name in ("foreign_predicate_bridge", "libpl_boundary_substitution", "libpl_call_plan",
                 "priority_heap_native", "priority_heap_payload", "libpl_clause_ref_lifetime",
                 "libpl_partial_list_round_trip", "libpl_unicode", "libpl_nested_string_replace",
                 "translate_predicate_prolog_goals", "identity_forwarding_prolog",
                 "swrite_text", "prolog_exception_values", "error_value_continuation_prolog",
                 "open_equation_negative_certificate", "numeric_order_promotions_prolog",
                 "numeric_equality_prolog", "prolog_arithmetic_parity_prolog",
                 "hyperpose_worker_reuse"):
        path = ROOT / "tests" / "petta" / name
        is_heap = name.startswith("priority_heap")
        for heap in "01" if is_heap else "1":
            check(path.with_suffix(".metta"), path.with_suffix(".expected").read_text(),
                  setting, heap, is_heap)

# The flag cpu_count says how many workers hyperpose has. Each worker keeps
# its own state, so with one of them every branch reads what the first wrote.
with tempfile.TemporaryDirectory() as work:
    source = Path(work) / "worker.metta"
    branches = " ".join(["(let done (count 1000) (get-state place))"] * 20)
    source.write_text(f"""(= (count $n) (if (== $n 0) done (count (- $n 1))))
!(println! (callPredicate (Predicate (set_prolog_flag cpu_count 1))))
!(change-state! place 1)
!(println! (collapse (hyperpose ((change-state! place 2) {branches}))))
""")
    for setting in "01":
        check(source, "true\n(true" + " 2" * 20 + ")\n", setting, "1", True)

# An import can transport variable constraints. A ground value whose
# proof is open must never turn into an unconditional result.
with tempfile.TemporaryDirectory() as work:
    rule = Path(work) / "conditions.pl"
    rule.write_text(":- table uncertain/0.\n"
                    "uncertain :- tnot(uncertain).\n"
                    "offered(ok) :- uncertain.\n"
                    "paired(X,good) :- dif(X,ban).\n")
    source = Path(work) / "conditions.metta"
    source.write_text(f"""!(import! &self (library lib_import))
!(import_prolog_functions_from_file "{rule.as_posix()}" (offered paired))
!(println! (catch (offered)))
!(println! (catch (callPredicate (Predicate (uncertain)))))
!(println! (collapse (let* (($a (paired $x)) ($x ban)) $a)))
!(println! (collapse (let* (($a (paired $x)) ($x free)) $a)))
""")
    for setting in "01":
        check(source, "(Error (offered) (undecided uncertain))\n"
              "(Error (uncertain) (undecided uncertain))\n()\n(good)\n", setting, "1", True)

# A connected delay can travel to a caller. A private one would have
# no way to wake there. Reading it must neither lose it nor cause its
# effect. The argument and its reported dif goal use the same variable.
with tempfile.TemporaryDirectory() as work:
    rule = Path(work) / "private.pl"
    rule.write_text(""":- dynamic touched/1.
private_wait(ok) :- freeze(X,assertz(touched(X))),garbage_collect.
joined(X,ok) :- freeze(X,Y=go),freeze(Y,assertz(touched(link))),garbage_collect.
mixed(X,ok) :- dif(X,ban),freeze(_,fail),garbage_collect.
both(ok) :- freeze(_,fail),undefined.
awake(ok) :- freeze(X,true),X=now.
back(ok) :- (freeze(_,fail),fail;true),garbage_collect.
collected(ok) :- findall(ok,freeze(_,fail),[ok]),garbage_collect.
observed(L) :- findall(X,touched(X),L).
""")
    source = Path(work) / "private.metta"
    source.write_text(f"""!(import! &self (library lib_import))
!(import_prolog_functions_from_file "{rule.as_posix()}"
    (private_wait joined mixed both awake back collected observed))
!(println! (catch (private_wait)))
!(println! (catch (mixed $x)))
!(println! (catch (both)))
!(println! (awake))
!(println! (back))
!(println! (collected))
!(println! (observed))
!(println! (collapse (let* (($a (joined $x)) ($x yes)) $a)))
!(println! (observed))
""")
    # Native suspensions are goals. The SWI adapter exports the full
    # attribute graph without calling attribute_goals//1. The two sides of
    # dif share their variables, and the private freeze is independent.
    if foreign:
        suspended = (
            "(Error (private_wait) (undecided ((put_attrs $V0 (att freeze (: user (assertz (touched $V0))) ())))))\n"
            "(Error (mixed $V0) (undecided ((put_attrs $V0 (att dif (vardif ((- $V1 ban)) ()) ())) "
            "(put_attrs $V1 (att dif (node ((= $V0 ban))) ())) (put_attrs $V2 (att freeze (: user fail) ())))))\n"
            "(Error (both) (undecided (: system undefined) ((put_attrs $V0 (att freeze (: user fail) ())))))\n")
    else:
        suspended = (
            "(Error (private_wait) (undecided ([|] (freeze $V0 (: user (assertz (touched $V0)))) ([]))))\n"
            "(Error (mixed $V0) (undecided ([|] (dif $V0 ban) ([|] (freeze $V1 (: user fail)) ([])))))\n"
            "(Error (both) (undecided (: system undefined) ([|] (freeze $V0 (: user fail)) ([]))))\n")
    for setting in "01":
        check(source, suspended + "ok\nok\nok\n()\n(ok)\n(link)\n", setting, "1", True)

# An application owns both hooks. Reading a suspended result must not
# run the description hook. Its later unification runs once per branch.
with tempfile.TemporaryDirectory() as work:
    rule = Path(work) / "ports.pl"
    rule.write_text(""":- module(ports,[post/2,observed/1]).
:- dynamic seen/1.
post(X,ok) :- put_attr(X,ports,ban).
attr_unify_hook(Ban,Y) :- assertz(seen(checked)), dif(Y,Ban).
attribute_goals(X) --> {assertz(seen(described)),get_attr(X,ports,V)}, [put_attr(X,ports,V)].
observed(X) :- findall(K,seen(K),X).
""")
    source = Path(work) / "ports.metta"
    source.write_text(f"""!(import! &self (library lib_import))
!(import_prolog_functions_from_file "{rule.as_posix()}" (post observed))
!(println! (collapse (let* (($a (post $x)) ($x ban)) $a)))
!(println! (observed))
!(println! (collapse (let* (($a (post $x)) ($x good)) $a)))
!(println! (observed))
!(println! (collapse (let* ((True (#> $x 3)) ($a (post $x))
                            ($x (superpose (ann 4 5)))) ($a $x))))
!(println! (observed))
""")
    for setting in "01":
        check(source, "()\n(checked)\n(ok)\n(checked checked)\n"
              "((ok 4) (ok 5))\n(checked checked checked checked)\n", setting, "1", True)

# No consult or import has initialized a predicate database on this path.
with tempfile.TemporaryDirectory() as work:
    source = Path(work) / "first.metta"
    source.write_text("""!(println! (collapse (progn (callPredicate (Predicate (quote (between 1 3 $x)))) $x)))
!(println! (collapse (progn (callPredicate (Predicate (quote (member $x (a b b))))) $x)))
!(println! (collapse (progn (callPredicate (Predicate (quote (member a ())))) ok)))
""")
    for setting in "01":
        check(source, "(1 2 3)\n(a b b)\n()\n", setting, "1", True)

# The input variable remains shared with a field returned through a call
# to a user-defined rule. Changing the order of its outputs is observable.
with tempfile.TemporaryDirectory() as work:
    rule = Path(work) / "agenda.pl"
    rule.write_text(":- use_module(library(heaps)).\n"
                    "peek_entry(H,[V,K]) :- min_of_heap(H,K,V).\n"
                    "take_entry(H,[V,K]) :- get_from_heap(H,K,V,_).\n"
                    "route(a,b). route(a,b). route(a,c).\n"
                    'stored("hé🙂"). stored(\'hé🙂\').\n'
                    "via_db(X,O) :- assertz(db_text(X)),retract(db_text(O)).\n"
                    "via_cycle(X,O) :- A=loop(X,A),copy_term(A,B), B=loop(O,B).\n"
                    "via_exception(X,O) :- catch(throw(key(X)),key(O),true).\n")
    source = Path(work) / "agenda.metta"
    source.write_text(f"""!(import! &self (library lib_import))
!(import_prolog_functions_from_file "{rule.as_posix()}" (peek_entry take_entry route stored via_db via_cycle via_exception))
!(import_prolog_function (superpose (empty_heap add_to_heap)))
!(println! (collapse (peek_entry (empty_heap))))
!(println! (let $h (add_to_heap (add_to_heap (empty_heap) 2 a) 1 b)
                ((peek_entry $h) (take_entry $h) (peek_entry $h))))
!(println! (collapse (route a)))
!(println! (collapse (route z)))
!(println! (collapse (stored)))
!(println! (via_db "hé🙂"))
!(println! (via_exception "hé🙂"))
!(println! (via_cycle "hé🙂"))
!(println! (let* (($h (add_to_heap (empty_heap) 7 (item $x)))
                  ($out (take_entry $h)) ($x bound)) $out))
""")
    for setting in "01":
        check(source, '()\n((b 1) (b 1) (b 1))\n(b b c)\n()\n("hé🙂" hé🙂)\n' + '"hé🙂"\n' * 3 +
              '((item bound) 7)\n', setting, "1", True)

# An earlier call can return a term that contains itself. The next call gets
# it as it is, and can bind its variables or join them with the caller's.
with tempfile.TemporaryDirectory() as work:
    rule = Path(work) / "knot.pl"
    rule.write_text("knot(X,T) :- T=f(T,X).\n"
                    "knotted(T,R) :- ( T=f(U,_),T==U -> R=yes ; R=no ).\n"
                    "knot_label(f(_,X),X).\n"
                    "name_knot(f(_,named),ok).\n"
                    "join_knot(f(_,X),Y,p(X,Y)) :- X=Y.\n"
                    "label_or_other(f(_,X),Y) :- Y=X ; Y=other.\n"
                    "no_knot(T,ok) :- acyclic_term(T).\n")
    source = Path(work) / "knot.metta"
    source.write_text(f"""!(import! &self (library lib_import))
!(import_prolog_functions_from_file "{rule.as_posix()}"
    (knot knotted knot_label name_knot join_knot label_or_other no_knot))
!(println! (knotted (knot a)))
!(println! (knot_label (knot a)))
!(println! (collapse (label_or_other (knot a))))
!(println! (collapse (no_knot (knot a))))
!(println! (let* (($t (knot $x)) ($ok (name_knot $t))) ($ok $x)))
!(println! (let* (($t (knot $x)) ($p (join_knot $t $y)) ($y same)) ($p $x)))
""")
    for setting in "01":
        check(source, "yes\na\n(a other)\n()\n(ok named)\n((p same same) same)\n", setting, "1", True)


def weekday_locale():
    """An installed locale whose name for Saturday is not English."""
    for name in ("cs_CZ.UTF-8", "de_DE.UTF-8", "fr_FR.UTF-8", "es_ES.UTF-8", "pl_PL.UTF-8"):
        try:
            locale.setlocale(locale.LC_TIME, name)
        except locale.Error:
            continue
        try:
            day = time.strftime("%A", time.gmtime(1766188800))
        finally:
            locale.setlocale(locale.LC_TIME, "C")
        if day != "Saturday":
            return name, day
    return None


# Consult a library descriptor through a quoted predicate. It has not
# passed through ordinary argument evaluation at the call site. Day names
# follow LC_TIME, as in SWI-Prolog.
with tempfile.TemporaryDirectory() as work:
    source = Path(work) / "descriptor.metta"
    source.write_text("""!(import! &self (library lib_zar))
!(println! (consult_file (library lib_datetime.pl)))
!(import_prolog_function day_of_week)
!(println! (day_of_week 1766188800))
""")
    second = weekday_locale()
    if not second:
        print("NOTE: no installed non-English locale; day names were checked in C.UTF-8 only")
    for setting in "01":
        check(source, "true\nSaturday\n", setting, "1", True)
        if second:
            check(source, f"true\n{second[1]}\n", setting, "1", True, time_locale=second[0])


with tempfile.TemporaryDirectory() as work:
    root = Path(work)
    rule = root / "host.pl"
    rule.write_text(r"""
:- use_module(library(filesex)).
:- use_module(library(process)).
:- use_module(library(random)).
time_parts(Stamp,[Y,M,D,H,I,S,Z,T,F]) :-
    stamp_date_time(Stamp,date(Y,M,D,H,I,S,Z,T,F),'UTC').
render(Stamp,Time) :-
    stamp_date_time(Stamp,Date,'UTC'),
    format_time(atom(Time),'%F %T.%3f %z %Z',Date).
time_ok(ok) :- get_time(T),float(T),T>0.
make_dirs(Dir,ok) :- make_directory_path(Dir),make_directory_path(Dir).
host_ok(X) :- process_id(P), P>0, random_between(7,7,X).
read_utf8(File,Text) :- read_file_to_string(File,Text,[]).
file_error(File,missing) :-
    catch((read_file_to_string(File,_,[]), fail),error(existence_error(source_sink,_),_),true).
join_lists(A,B,R) :- append(A,B,L),intersection(L,B,R).
check_all(L,yes) :- forall(member(X,L),number(X)).
""".lstrip())
    data = root / "data.txt"
    data.write_bytes("é🙂\n終".encode())
    target = root / "new" / "directory"
    source = root / "host.metta"
    source.write_text(f"""!(import! &self (library lib_import))
!(import_prolog_functions_from_file "{rule.as_posix()}"
    (time_parts render time_ok make_dirs host_ok read_utf8 file_error join_lists check_all))
!(println! (time_parts -0.25))
!(println! (render 1735689600.125))
!(println! (time_ok))
!(println! (make_dirs "{target.as_posix()}"))
!(println! (host_ok))
!(println! (read_utf8 "{data.as_posix()}"))
!(println! (file_error "{data.as_posix()}.missing"))
!(println! (join_lists (a a b) (b a)))
!(println! (collapse (check_all (1 2 3))))
!(println! (collapse (check_all (1 nope 3))))
""")
    for setting in "01":
        check(source, "(1969 12 31 23 59 59.75 0 UTC -)\n"
              "2025-01-01 00:00:00.125 +0000 UTC\nok\nok\n7\n\"é🙂\n終\"\n"
              "missing\n(a a b b a)\n(yes)\n()\n", setting, "1", True)
        assert target.is_dir()

print("PASS: PeTTa imports, aliases, strings, clause references, priority queues and host operations"
      + (f", day names in C.UTF-8 and {second[0]}" if second else ""))

# A predicate callback can re-enter the same program and change the
# relation its caller is reading. The outer cursor owns the old clauses.
with tempfile.TemporaryDirectory() as work:
    rule = Path(work) / "nested.pl"
    rule.write_text("""
:- dynamic slot/1.
slot(a). slot(b). slot(b).
nested(V) :- slot(X), eval([mutate,X], R), V=answer(X,R).
mutator(X,X) :- ( X=a -> retractall(slot(b)), assertz(slot(c)), garbage_collect_clauses ; true).
outer(R) :- eval([via,4],R).
invoke(X,R) :- eval([sum3,X],R).
bridge_enum(Y) :- eval([superpose,[1,2,2]], Y).
stored(Y) :- slot(Y).
""")
    source = Path(work) / "nested.metta"
    source.write_text(f"""!(import! &self (library lib_import))
!(import_prolog_functions_from_file "{rule.as_posix()}" (nested mutator outer invoke bridge_enum stored))
(= (mutate $x) (mutator $x))
(= (via $x) (invoke $x))
(= (sum3 $x) (+ $x 3))
!(println! (collapse (nested)))
!(println! (collapse (stored)))
!(println! (outer))
!(println! (collapse (bridge_enum)))
""")
    for setting in "01":
        check(source, "((answer a a) (answer b b) (answer b b))\n(a c)\n7\n(1 2 2)\n",
              setting, "1", True)
print("PASS: nested Prolog callbacks retain their caller's view, aliases and duplicate proofs")
