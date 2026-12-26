"""Which built-ins a user file can define, and which calls then reach it.

    python3 tests/prolog/redefinition.py CETTA [--swipl SWIPL]

The SWI profile follows SWI-Prolog's rule. Only the predicates with
SWI-Prolog's iso property are protected: 157 in SWI-Prolog 10.1.21,
listed below. A user file can define any other built-in or library
predicate. Calls from user code then reach the user's definition, and
library code keeps the built-in. Library predicates are imported on
first use, as SWI-Prolog autoloads them, and once imported they can no
longer be redefined. A use_module/1 import is weak and gives way to a
local definition with a warning. The ISO profiles protect every built-in
predicate and control construct (ISO/IEC 13211-1 7.5.2, 8.9.1.3).

With --swipl, SWI-Prolog produces every expected SWI-profile result
itself. That mode still uses
CETTA to list the SWI profile's built-ins.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

ISO_FLAGGED = r"""
!/0 (',')/2 (->)/2 (;)/2 (<)/2 (=)/2 (=..)/2 (=:=)/2 (=<)/2 (==)/2 (=\=)/2 (>)/2 (>=)/2
(@<)/2 (@=<)/2 (@>)/2 (@>=)/2 (\+)/1 (\=)/2 (\==)/2 abolish/1 acyclic_term/1 arg/3
asserta/1 assertz/1 at_end_of_stream/0 at_end_of_stream/1 atom/1 atom_chars/2 atom_codes/2
atom_concat/3 atom_length/2 atomic/1 bagof/3 call/1 call/2 call/3 call/4 call/5 call/6 call/7
call/8 callable/1 catch/3 char_code/2 char_conversion/2 clause/2 close/1 close/2 compare/3
compound/1 copy_term/2 current_char_conversion/2 current_input/1 current_op/3 current_output/1
current_predicate/1 current_prolog_flag/2 (discontiguous)/1 (dynamic)/1 fail/0 false/0
findall/3 float/1 flush_output/0 flush_output/1 functor/3 get_byte/1 get_byte/2 get_char/1
get_char/2 get_code/1 get_code/2 ground/1 halt/0 (initialization)/1 integer/1 (is)/2
keysort/2 length/2 message_queue_create/2 message_queue_destroy/1 message_queue_property/2
(multifile)/1 mutex_create/2 mutex_destroy/1 mutex_lock/1 mutex_property/2 mutex_trylock/1
mutex_unlock/1 nl/0 nl/1 nonvar/1 number/1 number_chars/2 number_codes/2 numbervars/3 once/1
op/3 open/3 open/4 peek_byte/1 peek_byte/2 peek_char/1 peek_char/2 peek_code/1 peek_code/2
phrase/2 phrase/3 predicate_property/2 put_byte/1 put_byte/2 put_char/1 put_char/2
put_code/1 put_code/2 read/1 read/2 read_term/2 read_term/3 repeat/0 retract/1 retractall/1
set_input/1 set_output/1 set_prolog_flag/2 set_stream_position/2 setof/3 sort/2
stream_property/2 sub_atom/5 subsumes_term/2 term_variables/2 thread_create/3 thread_detach/1
thread_get_message/1 thread_get_message/2 thread_get_message/3 thread_peek_message/1
thread_peek_message/2 thread_property/2 thread_self/1 thread_send_message/2 thread_signal/2
throw/1 true/0 unify_with_occurs_check/2 var/1 with_mutex/2 write/1 write/2
write_canonical/1 write_canonical/2 write_term/2 write_term/3 writeq/1 writeq/2
""".split()

# Library predicates of the libraries that the SWI profile's command line
# loads on demand.
LIBRARY = """member/2 append/3 append/2 last/2 reverse/2 nth0/3 nth1/3 nth0/4 nth1/4
memberchk/2 flatten/2 select/3 sum_list/2 max_list/2 min_list/2 list_to_set/2 maplist/2
maplist/3 maplist/4 maplist/5 foldl/4 foldl/5 foldl/6 include/3 exclude/3 partition/4
pairs_keys_values/3 pairs_keys/2 pairs_values/2 sub_term/2 term_factorized/3 list_to_assoc/2
put_assoc/4 get_assoc/3 empty_assoc/1 limit/2 offset/2 distinct/1 distinct/2""".split()

# Every built-in of the ISO profiles. All of them are protected there.
ISO_PROFILE = r"""subsumes_term/2 term_variables/2 arg/3 functor/3 (=..)/2 sort/2 keysort/2
false/0 call/2 call/3 call/4 call/5 call/6 call/7 call/8 (is)/2 (=:=)/2 (=\=)/2 (<)/2 (=<)/2
(>)/2 (>=)/2 atom_length/2 atom_concat/3 sub_atom/5 atom_chars/2 atom_codes/2 char_code/2
number_chars/2 number_codes/2 current_prolog_flag/2 set_prolog_flag/2 current_predicate/1
retractall/1 current_op/3 char_conversion/2 current_char_conversion/2 open/3 open/4 close/1
close/2 stream_property/2 set_stream_position/2 current_input/1 current_output/1 set_input/1
set_output/1 nl/1 at_end_of_stream/0 at_end_of_stream/1 flush_output/0 flush_output/1
get_char/1 get_char/2 get_byte/1 get_byte/2 get_code/1 get_code/2 peek_char/1 peek_char/2
peek_byte/1 peek_byte/2 peek_code/1 peek_code/2 put_char/1 put_char/2 put_byte/1 put_byte/2
put_code/1 put_code/2 read/1 read/2 write/2 writeq/2 write_canonical/2 read_term/2 read_term/3
write_term/2 write_term/3 true/0 fail/0 !/0 (',')/2 (;)/2 (->)/2 call/1 (\+)/1 catch/3 throw/1
repeat/0 once/1 findall/3 bagof/3 setof/3 (=)/2 (\=)/2 unify_with_occurs_check/2 (==)/2
(\==)/2 (@<)/2 (@=<)/2 (@>)/2 (@>=)/2 compare/3 var/1 nonvar/1 atom/1 atomic/1 compound/1
number/1 integer/1 float/1 acyclic_term/1 ground/1 callable/1 copy_term/2 halt/0 halt/1
asserta/1 assertz/1 retract/1 abolish/1 clause/2 write/1 writeq/1 write_canonical/1 nl/0
op/3""".split()

INDICATOR = re.compile(r"(?:\([^()]*\)|'(?:[^'\\]|\\.)*'|[^,\[\]]+)/\d+")


def indicator(text):
    """Name and arity of an indicator, written as writeq/1 writes one."""
    m = re.fullmatch(r"\((.*)\)/(\d+)", text) or re.fullmatch(r"(.*)/(\d+)", text)
    name = m.group(1)
    if len(name) > 1 and name[0] == name[-1] == "'":
        name = name[1:-1].replace("\\\\", "\\")
    return name, int(m.group(2))


def quoted(name):
    return "'" + name.replace("\\", "\\\\").replace("'", "\\'") + "'"


def head(name, arity):
    return quoted(name) + ("(" + ",".join("_" for _ in range(arity)) + ")" if arity else "")


def call(name, arity):
    return quoted(name) + ("(" + ",".join(f"_V{i}" for i in range(arity)) + ")" if arity else "")


PROTECTED = {indicator(i) for i in ISO_FLAGGED}

# A clause head M:G names G in module M, so (:)/2 cannot be defined. The
# others are compiled where they stand in a body, and only a call by call/N
# reaches a definition of them.
CONSTRUCTS = {(":", 2), ("*->", 2), ("$", 0), ("$", 1)}

# These checks use only protected built-ins, so no definition can change
# how they run.
ATTEMPT = r"""
attempt([]).
attempt([N/A|T]) :- functor(H, N, A), E = E0,
    ( catch(assertz(H), error(E0, _), true) -> true ; E0 = failed ),
    ( var(E) -> writeq(accepted(N/A)) ; writeq(refused(N/A, E)) ), nl, attempt(T).
"""
CONSULT = r"""
load([]).
load([F|T]) :- catch(consult(F), error(E, _), true),
    ( var(E) -> writeq(loaded(F)) ; writeq(refused(F, E)) ), nl, load(T).
"""


class Runner:
    def __init__(self, cetta, swipl, work):
        self.cetta, self.swipl, self.work = cetta, swipl, work
        self.checks = 0

    def run(self, profile, path, *args, cetta=False):
        if self.swipl and not cetta:
            cmd, env = [self.swipl, "-q", "-f", "none", *args, path], None
        else:
            cmd = [self.cetta, "--lang", "prolog", "--profile", profile, *args, path]
            env = dict(os.environ, PATH="")
        proc = subprocess.run(cmd, cwd=self.work, stdin=subprocess.DEVNULL, capture_output=True,
                              text=True, timeout=60, env=env)
        return proc.returncode, proc.stdout, proc.stderr

    def file(self, name, text):
        path = self.work / name
        path.write_text(text)
        return path

    def expect(self, what, profile, source, lines, error=None, warning=None):
        """The program writes LINES. ERROR is what a refused clause or
        directive reports, given as CeTTa's error term and SWI-Prolog's
        message. CeTTa's exit status tells of it."""
        status, out, err = self.run(profile, self.file("program.pl", source))
        # SWI-Prolog's prompt ends an empty line when its input is empty.
        got = [line for line in out.splitlines() if line]
        if error:
            term, message = error
            ok = (message in err) if self.swipl else (status == 2 and term in err)
        else:
            ok = status == 0 and (warning in err if warning else not err)
        if not ok or got != lines:
            raise AssertionError((what, profile, status, out, err, lines, error))
        self.checks += 1


def profile_builtins(r):
    """Every SWI-profile built-in, as the profile's current_predicate/1
    enumerates them in a fresh session. The multifile ones are the hooks that
    a program can define in user."""
    status, out, err = r.run("swi", r.file("enumerate.pl", ""), "--query",
                             "findall(N/A, (current_predicate(N/A), functor(H, N, A), "
                             "\\+ predicate_property(H, multifile)), L), writeq(L), nl, halt.",
                             cetta=True)
    if status or err:
        raise AssertionError(("enumerate", status, err))
    return INDICATOR.findall(out)


def check_protected_set(r, builtins):
    """An assertion is refused for exactly the iso-flagged built-ins,
    compared over every built-in of the profile."""
    if len(ISO_FLAGGED) != 157 or len(PROTECTED) != 157:
        raise AssertionError("the list must name 157 distinct predicates")
    if r.swipl:
        status, out, err = r.run("swi", r.file("iso.pl", (
            "iso :- findall(N/A, (predicate_property(system:H, iso), functor(H, N, A)), L),"
            " writeq(L), nl.\n:- initialization(iso, main).\n")))
        names = {indicator(i) for i in INDICATOR.findall(out)}
        if status or names != PROTECTED:
            raise AssertionError(("SWI-Prolog's iso predicates", status, err,
                                  sorted(names ^ PROTECTED)))
        r.checks += 1
    status, out, err = r.run("swi", r.file("attempt.pl", ATTEMPT + (
        f"items([{','.join(builtins)}]).\ngo :- items(L), attempt(L).\n"
        ":- initialization(go, main).\n")))
    lines = out.splitlines()
    if status or err or len(lines) != len(builtins):
        raise AssertionError(("protected set", status, err, len(lines)))
    for line, text in zip(lines, builtins):
        pi = indicator(text)
        if pi == (":", 2):
            # A clause head M:G names G in module M. M is unbound here.
            want = f"refused({text},instantiation_error)"
        elif pi in PROTECTED:
            want = f"refused({text},permission_error(modify,static_procedure,{text}))"
        else:
            want = f"accepted({text})"
        if line != want:
            raise AssertionError(("protection", line, want))
    r.checks += 1


def check_protected_sources(r):
    """A clause in a user file for any of the 157 is refused with
    permission_error(modify,static_procedure,PI). That is reported, and the
    file is loaded without the clause."""
    files = []
    for i, text in enumerate(ISO_FLAGGED):
        r.file(f"p{i}.pl", f"{head(*indicator(text))} :- true.\n")
        files.append(f"p{i}")
    status, out, err = r.run("swi", r.file("sources.pl", CONSULT + (
        f"files([{','.join(files)}]).\ngo :- files(L), load(L).\n"
        ":- initialization(go, main).\n")))
    refused = err.count("No permission to modify static procedure" if r.swipl else
                        "error(permission_error(modify,static_procedure,")
    if status or refused != 157 or out.splitlines() != [f"loaded({f})" for f in files]:
        raise AssertionError(("source refusals", status, refused, out, err))
    r.checks += 1


# The system calls it for each of its own messages, too.
HOOKS = {("thread_message_hook", 3)}


def check_definitions(r, builtins):
    """Every unprotected built-in and a sample of library predicates are
    defined in one user file. A clause compiled before the definition and
    one compiled after both reach it. The file defines initialization/2 too,
    so its goal comes from the command line."""
    names = dict.fromkeys(indicator(t) for t in builtins + LIBRARY)
    names = [n for n in names if n not in PROTECTED and n not in CONSTRUCTS and n not in HOOKS]
    lines, goals, want = [], [], []
    for k, (name, arity) in enumerate(names):
        marker = quoted(f"{name}/{arity}")
        lines += [f"before{k} :- {call(name, arity)}.",
                  f"{head(name, arity)} :- writeq(user({marker})), nl.",
                  f"after{k} :- {call(name, arity)}."]
        goals += [f"before{k}", f"after{k}"]
        want += [f"user({marker})"] * 2
    lines += ["run([]).", "run([G|T]) :- catch(G, E, (writeq(G-E), nl)), run(T).",
              f"go :- run([{','.join(goals)}])."]
    start = ["-g", "go", "-t", "halt"] if r.swipl else ["--query", "go, halt."]
    status, out, err = r.run("swi", r.file("definitions.pl", "\n".join(lines) + "\n"), *start)
    got = out.splitlines()
    if r.swipl:
        # SWI-Prolog notes that these tests of a fresh variable always fail.
        err = re.sub(r"Warning: .*\nWarning: +Test is always false: "
                     r"(?:string|rational)\(_V0\)\n", "", err)
    if status or err or got != want:
        raise AssertionError(("definitions", status, err[-600:],
                              [(g, w) for g, w in zip(got, want) if g != w][:5]))
    r.checks += 1
    return len(names)


SCOPE = r"""
is_list(_) :- writeq(user_is_list), nl.
must_be(_, _) :- writeq(user_must_be), nl.
forall(_, _) :- writeq(user_forall), nl.
nb_setarg(_, _, _) :- writeq(user_nb_setarg), nl.
t :- list_to_set([a,b,a], S), writeq(S), nl,
     nth0(1, [x,y,z], E), writeq(E), nl,
     aggregate_all(count, member(_, [p,q,r]), C), writeq(C), nl,
     concurrent_forall(member(Y, [1,2]), integer(Y)), writeq(forall_library), nl,
     ( is_list(abc) -> writeq(user_yes) ; writeq(user_no) ), nl,
     forall(fail, true).
:- use_module(library(aggregate)).
:- use_module(library(thread)).
:- initialization(t, main).
"""
APPLICATION = """:- module(application, [t/0]).
t :- ( is_list(abc) -> writeq(application_yes) ; writeq(application_no) ), nl.
"""


def check_scope(r):
    """Library code keeps the built-in. User code and an application
    module, which resolves through user, reach the user's definition."""
    r.expect("library scope", "swi", SCOPE,
             ["[a,b]", "y", "3", "forall_library", "user_is_list", "user_yes", "user_forall"])
    r.file("application.pl", APPLICATION)
    r.expect("application scope", "swi",
             "is_list(_) :- writeq(user_is_list), nl.\n:- use_module(application).\n"
             ":- initialization(t, main).\n", ["user_is_list", "application_yes"])


def check_imports(r):
    """Before a first call a library predicate can be defined. A call
    imports it, and a later definition is refused. use_module/1 imports
    weakly and use_module/2 does not."""
    r.expect("defined before a use", "swi",
             "t :- member(X, [a]), writeq(X), nl.\nmember(user_member, _).\n"
             ":- initialization(t, main).\n", ["user_member"])
    r.file("late_member.pl", "member(user_member, _).\n")
    r.expect("defined after a call", "swi",
             ":- catch(member(_, [a]), _, true).\n" + CONSULT +
             "go :- load([late_member]), member(X, [b]), writeq(X), nl.\n"
             ":- initialization(go, main).\n", ["loaded(late_member)", "b"],
             warning="No permission to redefine imported_procedure `lists:member/2'" if r.swipl else
             "permission_error(redefine,imported_procedure,:(lists,/(member,2)))")
    weak = ("overrides weak import from lists" if r.swipl else
            "warning: local definition of user:last/2 overrides weak import from lists\n")
    r.expect("weak import", "swi", ":- use_module(library(lists)).\nlast(_, user_last).\n"
             "go :- last([a,b], X), writeq(X), nl.\n:- initialization(go, main).\n", ["user_last"],
             warning=weak)
    r.expect("weak import after a definition", "swi",
             "last(_, user_last).\n:- use_module(library(lists)).\n"
             "go :- last([a,b], X), writeq(X), nl.\n:- initialization(go, main).\n", ["user_last"],
             warning=weak)
    r.expect("selected import", "swi",
             ":- use_module(library(lists), [last/2]).\nlast(_, user_last).\n", [],
             error=("permission_error(redefine,imported_procedure,:(lists,/(last,2)))",
                    "No permission to redefine imported_procedure `lists:last/2'"))
    r.expect("name clash", "swi",
             "last(_, user_last).\n:- use_module(library(lists), [last/2]).\n", [],
             error=("permission_error(import_into(user),procedure,:(lists,/(last,2)))",
                    "No permission to import lists:last/2 into user (name clash)"))
    # A refused runtime write to an imported static predicate leaves the
    # import in place, also when the write ran inside a failed transaction.
    r.file("held.pl", ":- module(held, [pick/1]).\npick(imported).\n")
    r.expect("refused write keeps the import", "swi",
             ":- use_module(held).\n"
             "go :- catch((transaction((assertz(pick(user)), fail)) -> true ; true),\n"
             "            error(permission_error(modify,static_procedure,_),_), true),\n"
             "      findall(X, pick(X), L), findall(Y, held:pick(Y), A),\n"
             "      writeq(result(L, A)), nl.\n:- initialization(go, main).\n",
             ["result([imported],[imported])"])
    r.file("rows.pl", """:- module(rows,[stamp/1,insert/1,install/1,ask/1,drop/1]).
:- dynamic stamp/1, item/1.
stamp(a). stamp(b). stamp(b).
item(local).
tag(from_module).
insert(X) :- assertz(item(X)).
install(Rule) :- assertz(Rule).
ask(X) :- clause(item(X),true).
drop(X) :- retract(item(X)).
""")
    r.expect("an imported dynamic relation keeps its owner", "swi", """
:- use_module(rows).
go :- findall(X,(stamp(X),retractall(stamp(b))),Before),
      assertz(stamp(c)), findall(X,rows:stamp(X),After),
      predicate_property(stamp(_),imported_from(M)), writeq(result(Before,After,M)), nl.
:- initialization(go, main).
""", ["result([a,b,b],[a,c],rows)"])
    r.expect("a rule's target and body context can differ", "swi", r"""
:- use_module(rows).
:- dynamic item/1.
item(user).
tag(from_user).
go :- insert(other),findall(X,ask(X),Local),drop(local),
      assertz((rows:item(X):-tag(X)),R), install((item(Y):-tag(Y))),
      clause(M:item(A),B,R), B == user:tag(A),
      findall(V,rows:item(V),There),findall(V,item(V),Here),
      writeq(result(M,Local,There,Here)), nl,
      retract(rows:(item(_):-user:tag(_))), \+ clause(_,_,R),
      rows:retractall(item(_)),findall(V,rows:item(V),Empty),writeq(Empty),nl.
:- initialization(go, main).
""", ["result(rows,[local,other],[other,from_user,from_module],[user])", "[]"])
    # A module's own definition answers its calls, before or after them.
    r.file("own.pl", ":- module(own, [run/0]).\nbetween(_, _, local).\n"
           "run :- between(1, 2, X), writeq(X), nl, msort([b,a], Y), writeq(Y), nl.\n"
           "msort(_, local).\n")
    r.expect("module-local definitions", "swi",
             ":- use_module(own).\n:- initialization(run, main).\n", ["local", "local"])
    # An autoloaded meta-predicate runs its goal argument in the caller's
    # module, and so does one loaded while the caller runs.
    r.file("meta_app.pl", ":- module(meta_app, [pick/1]).\n:- meta_predicate pick(0).\n"
           "pick(G) :- call(G).\nping :- writeq(app_ping), nl.\n")
    r.expect("autoloaded meta argument", "swi",
             ":- autoload(meta_app, [pick/1]).\nping :- writeq(user_ping), nl.\n"
             "go :- pick(ping).\n:- initialization(go, main).\n", ["user_ping"])
    r.expect("meta argument after a runtime load", "swi",
             "ping :- writeq(user_ping), nl.\n"
             "go :- use_module(meta_app), pick(ping).\n:- initialization(go, main).\n",
             ["user_ping"])
    # The system's own modules find their libraries whatever this flag says.
    r.expect("a message with autoloading switched off", "swi",
             ":- set_prolog_flag(autoload, false).\n"
             "go :- print_message(warning, format(\"seen ~w\", [1])), writeq(done), nl.\n"
             ":- initialization(go, main).\n", ["done"], warning="seen 1")
    # Closures with extra arguments, from user code and inside a loaded module.
    r.file("closures.pl", ":- module(closures, [step/2]).\n"
           "step(X, Y) :- call(inc, X, Y).\ninc(X, Y) :- Y is X + 1.\n")
    r.expect("closures after loads", "swi",
             "inc(X, Y) :- Y is X + 1.\nadd(X, A0, A) :- A is A0 + X.\n"
             "go :- maplist(inc, [1,2], L), foldl(add, L, 0, S), writeq(L-S), nl,\n"
             "      use_module(closures), step(2, Z), writeq(Z), nl.\n"
             ":- initialization(go, main).\n", ["[2,3]-5", "3"])
    r.file("dispatch.pl", r"""
:- module(dispatch, [local/1, apply_one/2, remember/2]).
:- meta_predicate apply_one(1,?), remember(:,?).
apply_one(F,X) :- call(F,X).
remember(F,F).
local(X) :- call(atom(one), X).
atom(one,inside).
atom(one,again).
""")
    r.expect("module context belongs to the extended call", "swi", r"""
:- use_module(dispatch).
atom(one,outside).
go :- findall(X,local(X),A), findall(X,apply_one(atom(one),X),B),
      findall(X,call(user:dispatch:atom(one),X),C),
      findall(X,(dispatch:call(atom(one),X),!;X=wrong),D),
      findall(X,call(dispatch:apply_one,atom(one),X),E),
      remember(one,F), dispatch:remember(user:two,G),
      writeq(result(A,B,C,D,E,F,G)), nl.
:- initialization(go, main).
""", ["result([inside,again],[outside],[inside,again],[inside],[inside,again],user:one,user:two)"])
    r.expect("an autoloaded closure can change an older object", "swi", r"""
:- autoload(dispatch,[apply_one/2]).
edit(B) :- nb_setarg(1,B,changed).
go :- A=box(old), (call(apply_one,edit,A), fail ; true),
      B=box(old), (maplist(edit,[B]), fail ; true),
      C=box(old), (call(nb_setarg(1,C),new), fail ; true),
      writeq(result(A,B,C)), nl.
:- initialization(go, main).
""", ["result(box(changed),box(changed),box(new))"])
    r.expect("call/N extends its selected predicate only once", "swi", r"""
invoke(N) :- catch(call(N,user,write(bad)),error(existence_error(procedure,P),_),true),
      P == (':')/2, writeq(missing), nl.
go :- invoke(':').
:- initialization(go, main).
""", ["missing"])


DATABASE = r"""
p(G) :- catch((G -> R = yes ; R = no), error(E, _), R = E), writeq(R), nl.
go :-
  p(clause(between(_,_,_), _)), p(retract(between(_,_,_))), p(abolish(between/3)),
  p(retractall(msort(_,_))), p(predicate_property(msort(_,_), dynamic)), p(msort([b,a], _)),
  p(assertz(between(a,b,c))), p(findall(X-Y-Z, between(X,Y,Z), [a-b-c])),
  p(assertz(once(a))), p(retract(once(_))), p(abolish(once/1)), p(retractall(once(_))),
  p(dynamic(not/1)), p(predicate_property(not(_), dynamic)),
  p(predicate_property(ignore(_), built_in)), p(predicate_property(between(_,_,_), built_in)).
:- initialization(go, main).
"""
DATABASE_LINES = ["permission_error(access,private_procedure,between/3)", "no", "yes", "yes",
                  "yes", "no", "yes", "yes"] + \
                 ["permission_error(modify,static_procedure,once/1)"] * 4 + \
                 ["yes", "yes", "yes", "no"]
RETRY = """t :- G = between(1, 3, X), call(G), ( X == 1 -> assertz(between(a, b, c)) ; true ),
     writeq(X), nl, fail.
t :- findall(A-B-C, between(A, B, C), L), writeq(L), nl.
:- initialization(t, main).
"""
SOFT_CUT = """'*->'(_, _) :- writeq(user_soft_cut), nl.
t :- ( true *-> writeq(then) ; writeq(else) ), nl,
     G = '*->'(true, writeq(called)), call(G), nl.
"""
DETERMINISM = """before :- $, writeq(rest), nl.
before(G) :- $(G), nl.
($) :- writeq(user_rest), nl.
$(_) :- writeq(user_once), nl.
after :- $, writeq(rest), nl.
after(G) :- $(G), nl.
t :- before, before(writeq(once)), after, after(writeq(once)), call(($)), call($, true),
     G = $(writeq(called)), call(G), nl.
:- initialization(t, main).
"""


def check_database(r):
    """Database operations treat an unprotected built-in's name as an
    undefined user predicate, and its clauses as private. A retry continues
    the built-in that left it after a user definition appears. A defined
    soft cut never replaces the control construct, nor does a definition of
    $/0 or $/1."""
    r.expect("database operations", "swi", DATABASE, DATABASE_LINES)
    r.expect("built-in retry", "swi", RETRY, ["1", "2", "3", "[a-b-c]"])
    r.expect("soft cut", "swi", SOFT_CUT + ":- initialization(t, main).\n", ["then", "called"])
    r.expect("determinism", "swi", DETERMINISM,
             ["rest", "once", "rest", "once", "user_rest", "user_once", "called"])
    if not r.swipl:
        status, out, err = r.run("swi", r.file("soft_cut.pl", SOFT_CUT), "--query",
                                 "true *-> writeq(top).")
        if status or err or not out.startswith("top"):
            raise AssertionError(("soft cut query", status, out, err))
        r.checks += 1


def check_iso(r):
    """The ISO profiles protect every built-in, in source and by assertion.
    Names that are built-ins only in the SWI profile are ordinary there."""
    for profile in ("iso", "iso-strict"):
        status, out, err = r.run(profile, r.file("attempt.pl", ATTEMPT + (
            f"items([{','.join(ISO_PROFILE)}]).\n:- initialization((items(L), attempt(L))).\n")))
        want = [f"refused({t},permission_error(modify,static_procedure,{t}))" for t in ISO_PROFILE]
        if status or err or out.splitlines() != want:
            raise AssertionError(("iso protection", profile, status, err))
        r.checks += 1
        r.expect("iso ordinary names", profile,
                 "between(_, _, user_between).\nignore(user_ignore).\nforall(_, user_forall).\n"
                 "member(user_member, _).\nmsort(_, user_msort).\n"
                 ":- initialization((between(1, 2, A), ignore(B), forall(c, C), member(D, e),"
                 " msort(f, E), writeq([A,B,C,D,E]), nl)).\n",
                 ["[user_between,user_ignore,user_forall,user_member,user_msort]"])
        r.expect("iso source refusal", profile, "atom_length(_, _) :- true.\n", [],
                 error=("permission_error(modify,static_procedure,/(atom_length,2))", None))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("--swipl")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as root:
        r = Runner(args.cetta.resolve(), args.swipl, Path(root))
        builtins = profile_builtins(r)
        check_protected_set(r, builtins)
        check_protected_sources(r)
        defined = check_definitions(r, builtins)
        check_scope(r)
        check_imports(r)
        check_database(r)
        if not args.swipl:
            check_iso(r)
    what = (f"{r.checks} redefinition checks: {len(builtins)} SWI-profile built-ins by "
            f"protection, 157 protected sources, {defined} definitions reached before and "
            f"after a use")
    print(f"PASS: SWI-Prolog agrees with {what}" if args.swipl else f"PASS: {what}")


if __name__ == "__main__":
    main()
