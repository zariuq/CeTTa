"""Compare process start and repeated queries over a loaded database."""
import argparse
from contextlib import ExitStack
import errno
import json
import os
from pathlib import Path
import select
import statistics
import subprocess
import tempfile
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("cetta", type=Path)
parser.add_argument("--swipl", default="swipl")
parser.add_argument("--reference", type=Path,
                    help="Include an earlier CeTTa executable in the same checks")
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--prepare", action="store_true",
                  help="Time source preparation in an already started engine")
mode.add_argument("--instructions", action="store_true",
                  help="Measure incremental user instructions per resident query with Linux perf")
mode.add_argument("--resident", action="store_true",
                  help="Time each loaded query, alternating resident engines")
mode.add_argument("--resident-cpu", action="store_true",
                  help="Measure the resident main thread's CPU time with Linux schedstat")
mode.add_argument("--representation", action="store_true",
                  help="With an observation build of CeTTa, report which representation runs "
                  "each resident or direct query")
parser.add_argument("--size", type=int, default=1000)
parser.add_argument("--runs", type=int, default=5)
parser.add_argument("--case", action="append", default=[],
                    help="Run a named case only (repeat for more cases)")
parser.add_argument("--direct", action="store_true",
                    help="Submit fresh queries to the reader and check each ordered answer")
args = parser.parse_args()
if args.direct and not (args.instructions or args.resident_cpu or args.resident
                       or args.representation):
    parser.error("--direct needs --instructions, --resident-cpu, --resident or --representation")
if args.size < 1 or args.runs < 1:
    parser.error("size and runs must be positive")

base = Path(__file__).resolve().parents[2]
ancestor = (base / "tests/prolog/ancestor.pl").read_text()
n = args.size
program = """\
:- dynamic(temp/1).
:- dynamic(current_value/1).
sum(0,A,A) :- !.
sum(N,A,S) :- N > 0, M is N-1, B is A+N, sum(M,B,S).
nested(0) :- !.
nested(N) :- item(key(k,pair(0,N)),V), V=N, !, M is N-1, nested(M).
measure(0) :- !.
measure(N) :- assertz(temp(N)), retract(temp(N)), M is N-1, measure(M).
replace(0) :- !.
replace(N) :- retract(current_value(A)), B is A+1, assertz(current_value(B)),
    M is N-1, replace(M).
pinned(N,X) :- assertz(current_value(0)), assertz(current_value(-1)),
    findall(A,(current_value(A),modify(A,N)),[0,-1]), retract(current_value(X)).
modify(0,N) :- !, retract(current_value(-1)), replace(N).
modify(-1,_).
unify_terms(0) :- !.
unify_terms(N) :- M is N-1, T = node(K,pair(M,K),leaf(Z)),
    T = node(f(N),pair(Y,f(N)),leaf(Y)), Z = M, unify_terms(M).
"""
count = """\
count([],A,A).
count([_|L],A,N) :- B is A+1, count(L,B,N).
"""
controls = """\
:- dynamic(held/1).
append_tail([],Xs,Xs).
append_tail([X|Xs],Ys,[X|Zs]) :- append_tail(Xs,Ys,Zs).
reverse_slow([],[]).
reverse_slow([A|As],Bs) :- reverse_slow(As,R), append_tail(R,[A],Bs).
range(I,N,[]) :- I>N, !.
range(I,N,[I|Xs]) :- J is I+1,range(J,N,Xs).
reverse_test(0,A,A) :- !.
reverse_test(N,A,X) :- Last is N+29,range(N,Last,L),reverse_slow(L,[H|_]),
    B is A+H, M is N-1,reverse_test(M,B,X).
segment(0,T,T) :- !.
segment(N,[N|Xs],T) :- M is N-1, segment(M,Xs,T).
attach(ordinary,pair(F,L),pair(R,T),pair(F,T)) :- L=R.
attach(checked,pair(F,L),pair(R,T),pair(F,T)) :- unify_with_occurs_check(L,R).
joins(0,_,_,S,S) :- !.
joins(N,Mode,P,S,V) :- attach(Mode,pair([h|L],L),P,pair([h,K|_],T)),
    var(T), A is S+K, M is N-1, joins(M,Mode,P,A,V).
pick(a). pick(b). pick(b).
first(X) :- pick(X), !.
cuts(0,A,A) :- !.
cuts(N,A,X) :- findall(B,first(B),[a]), findall(B,(pick(B),call(!)),[a,b,b]),
    M is N-1, C is A+1, cuts(M,C,X).
unwind(0,A,A) :- !.
unwind(N,A,X) :- catch((Y=changed,throw(ball(N))),ball(K),var(Y)),
    M is N-1, B is A+K, unwind(M,B,X).
protected_sum(N,X) :- findall(V,catch((sum(N,0,A),throw(total(A))),total(V),true),[X]).
guarded(0,A,A) :- !.
guarded(N,A,X) :- catch(B is A+N,_,fail), M is N-1, guarded(M,B,X).
rethrow(0,A,A) :- !.
rethrow(N,A,X) :- catch(catch(throw(ball(N)),other,fail),ball(K),true),
    M is N-1, B is A+K, rethrow(M,B,X).
fresh_ball(0,A,A) :- !.
fresh_ball(N,A,X) :- catch(throw(pair(N,U,U)),pair(K,L,R),(L==R,var(L),L\\==U)),
    M is N-1, B is A+K, fresh_ball(M,B,X).
char_list(0,A,A) :- !.
char_list(N,A,X) :- catch((atom_chars(tag,[t,a,g]),throw(ball(N))),ball(K),true),
    M is N-1, B is A+K, char_list(M,B,X).
text_ball(0,A,A) :- !.
text_ball(N,A,X) :- catch((atom_length(tag,L),throw(ball(N,L))),ball(K,3),var(L)),
    M is N-1, B is A+K, text_ball(M,B,X).
concat_ball(0,A,A) :- !.
concat_ball(N,A,X) :- catch((atom_concat(t,ag,tag),throw(ball(N))),ball(K),true),
    M is N-1, B is A+K, concat_ball(M,B,X).
effect_ball(0,A,A) :- !.
effect_ball(N,A,X) :- catch((assertz(held(N)),throw(done(N))),done(K),retract(held(K))),
    M is N-1, B is A+K, effect_ball(M,B,X).
cycles(0,A,A) :- !.
cycles(N,A,X) :- T=loop(T,N),copy_term(T,R),R==T,R=loop(R,K),
    B is A+K, M is N-1, cycles(M,B,X).
"""
program += count
queens = (Path(__file__).parent / "queens.pl").read_text() + count
program += "".join(f"row(k({i % 7}),v({i}),{i}).\n" for i in range(n))
program += "".join(f"edge({i},{i + 1}).\n" for i in range(n))
program += "".join(f"item(key(k,pair(0,{i})),{i}).\n" for i in range(1,n+1))
parts = "".join(f"lemma(node(A,tag({i})),A).\n" for i in range(1, n + 1)) + """
lookup(0,S,S) :- !.
lookup(I,S,X) :- lemma(node(I,tag(I)),V), V==I, !,
                 T is S+V, J is I-1, lookup(J,T,X).
"""
part_sum = str(n * (n + 1) // 2)
substring = count + f"""
missing(ok) :- \\+ sub_atom('{'a' * (2*n)}',_,_,_,'{'a' * n}b').
overlap(X) :- findall(B,sub_atom('{'a' * (2*n)}',B,_,_,'{'a' * n}'),L),count(L,0,X).
"""
steps = n * 100
expected_sum = str(steps * (steps + 1) // 2)


def proof_chain(length, reverse):
    """The same proof dependencies in either equation order."""
    variables = [f"X{i}" for i in range(length)]
    values = ["base(P0)"] + [f"step(_,X{i-1})" for i in range(1, length)]
    if reverse:
        variables.reverse()
        values.reverse()
    return (f"proof :- unify_with_occurs_check(ports({','.join(variables)}),"
            f"ports({','.join(values)})),X0==base(P0),var(P0),nonvar(X{length-1}).\n")


cases = [
    ("load", ancestor, "", ""),
    ("first", ancestor, "once(ancestor(alice,X))", "bob"),
    ("all", ancestor, "findall(Y,ancestor(alice,Y),X)", "[bob,david,carol]"),
    ("tail", program, f"sum({steps},0,X)", expected_sum),
    ("protected", program, f"findall(V,catch((sum({steps},0,A),throw(total(A))),"
                           "total(V),true),[X])", expected_sum),
    ("structure", program, "findall(Y,row(k(0),v(Y),Y),L), count(L,0,X)", str((n+6)//7)),
    ("nested", program, f"nested({n}),X=ok", "ok"),
    ("open_parts", parts, f"lookup({n},0,X)", part_sum),
    ("substring_miss", substring, "missing(X)", "ok"),
    ("substring_overlap", substring, "overlap(X)", str(n+1)),
    ("unify", program, f"unify_terms({n}),X=ok", "ok"),
    ("proof_chain", proof_chain(n, False), "proof,X=ok", "ok"),
    ("proof_chain_reverse", proof_chain(n, True), "proof,X=ok", "ok"),
    ("meta", program, "G=edge(_,Y),findall(Y,call(G),L),count(L,0,X)", str(n)),
    ("nrev", controls, f"reverse_test({n},0,X)", str(n*(n+59)//2)),
    *((f"dlist_{mode}_{length}", controls,
       f"segment({length},L,T),joins({n},{mode},pair(L,T),0,X),var(T)", str(n*length))
      for mode in ("ordinary", "checked") for length in (16, 1024)),
    ("cuts", controls, f"cuts({n},0,X)", str(n)),
    ("unwind", controls, f"unwind({n},0,X)", str(n*(n+1)//2)),
    ("cycles", controls, f"cycles({n},0,X)", str(n*(n+1)//2)),
    ("update", program, f"measure({n}),findall(Z,temp(Z),X)", "[]"),
    ("replace", program, f"assertz(current_value(0)),replace({n}),retract(current_value(X))", str(n)),
    ("pinned", program, f"pinned({n},X)", str(n)),
    ("queens", queens, "findall(B,queens(B),L),count(L,0,X)", "92"),
    ("join", program, "findall(Z,(edge(_,Y),edge(Y,Z)),L),count(L,0,X)", str(n-1)),
]

# The usual resident driver times a compiled call inside a service loop.
# These requests enter the reader independently. A generated SWI top level
# reads the same terms and prints the same bindings as the CeTTa REPL.
if args.direct:
    top = """
repeat, read_term(G,[variable_names(Vars)]),
    ( G == end_of_file -> !
    ; ( call(G),
        ( Vars = [] -> write(true) ; Vars = ['X'=X], write('X = '), write(X) ),
        write(' ;'), nl, fail
      ; write('false.'), nl, flush_output ),
      fail
    )
"""
    graph = "".join(f"edge({i},{i+1}).\n" for i in range(n)) + f"""
walk({n},end).
walk(A,X) :- edge(A,B), walk(B,X).
two(I,X) :- edge(I,J), edge(J,X).
"""
    collections = graph + count + """
gather(X) :- findall(B,edge(_,B),L), count(L,0,X).
trees(X) :- findall(t(A,B,A),edge(A,B),L), count(L,0,X).
opens(X) :- findall(t(A,U,U),edge(A,_),L), count(L,0,X).
mixed(X) :- findall(B,(edge(_,B),atom_length(ab,2)),L), count(L,0,X).
grouped(X) :- bagof(B,A^edge(A,B),L), count(L,0,X).
distinct(X) :- setof(B,A^(edge(A,B);edge(A,B)),L), count(L,0,X).
"""
    family = ancestor + "\nfirst(X) :- ancestor(alice,X), !.\n"
    cases = [
        ("direct_first", family, "first(X)", ["bob"]),
        ("direct_all", family, "ancestor(alice,X)", ["bob", "david", "carol"]),
        ("direct_none", family, "ancestor(david,X)", []),
        ("direct_index", graph, f"edge({n-1},X)", [str(n)]),
        ("direct_open_parts", parts, f"lookup({n},0,X)", [part_sum]),
        ("direct_substring_miss", substring, "missing(X)", ["ok"]),
        ("direct_substring_overlap", substring, "overlap(X)", [str(n+1)]),
        ("direct_join", graph, "two(0,X)", ["2"] if n > 1 else []),
        ("direct_walk", graph, "walk(0,X)", ["end"]),
        *((f"direct_{name}", collections, f"{name}(X)", [str(n)])
          for name in ("gather", "trees", "opens", "mixed", "grouped", "distinct")),
        ("direct_proof_chain", proof_chain(n, False), "proof,X=ok", ["ok"]),
        ("direct_proof_chain_reverse", proof_chain(n, True), "proof,X=ok", ["ok"]),
        ("direct_alias", "same(A,A,ok).\n", "same(f(X),f(a),ok)", ["a"]),
        ("direct_tail", program, f"sum({steps},0,X)", [expected_sum]),
        *((f"direct_{name}", controls, f"{name}({n},0,X)", [str(n*(n+1)//2)])
          for name in ("unwind", "guarded", "rethrow", "fresh_ball", "text_ball", "char_list",
                       "concat_ball", "effect_ball")),
        ("direct_protected", program + controls, f"protected_sum({steps},X)", [expected_sum]),
        # One reversal exposes the cost before any pressure-induced
        # change of representation in the running query.
        ("direct_nrev_one", controls, "reverse_test(1,0,X)", ["30"]),
        ("direct_nrev", controls, f"reverse_test({n},0,X)", [str(n*(n+59)//2)]),
    ]


def measure(cmd, expected, report):
    start = time.perf_counter_ns()
    run = subprocess.run(["/usr/bin/time", "-o", report, "-f", "%M", *cmd],
                         text=True, capture_output=True, timeout=60, check=True)
    wall_ms = (time.perf_counter_ns() - start) / 1e6
    if run.stdout.strip() != expected:
        raise ValueError(f"{cmd} gave {run.stdout!r}, expected {expected!r}")
    return wall_ms, int(report.read_text())


def prepare(cmd, expected, report, gate):
    # Both engines wait in the first include. Releasing it starts the
    # measurement. The second include loads a regular file. A successful
    # witness query after the ready marker checks what was compiled.
    deadline = time.monotonic() + 60
    with subprocess.Popen(["/usr/bin/time", "-o", report, "-f", "%M", *cmd],
                          stdin=subprocess.DEVNULL, stdout=subprocess.PIPE) as proc:
        while True:
            try:
                fd = os.open(gate, os.O_WRONLY | os.O_NONBLOCK)
                break
            except OSError as error:
                if error.errno != errno.ENXIO or proc.poll() is not None:
                    raise
                if time.monotonic() > deadline:
                    raise TimeoutError(cmd)
                time.sleep(0.001)
        start = time.perf_counter_ns()
        os.close(fd)
        if not select.select([proc.stdout], [], [], 60)[0] or proc.stdout.readline() != b"ready\n":
            raise ValueError(f"{cmd} did not finish loading")
        elapsed = (time.perf_counter_ns() - start) / 1e6
        proc.wait(timeout=60)
        output = proc.stdout.read()
        if proc.returncode or output != (expected + "\n").encode():
            raise ValueError(f"{cmd} returned {proc.returncode} with {output!r}")
    return elapsed, int(report.read_text())


def resident(case, engines, expected, report, request, ready):
    # Keep every database live and reverse the running order on each
    # round. This avoids assigning a whole slow interval to one engine.
    def expect(proc, text):
        wanted = (text + "\n").encode()
        reply = bytearray()
        while len(reply) < len(wanted):
            if not select.select([proc.stdout], [], [], 60)[0]:
                raise TimeoutError(proc.args)
            part = os.read(proc.stdout.fileno(), len(wanted) - len(reply))
            reply.extend(part)
            if not part or not wanted.startswith(reply):
                proc.kill()
                raise ValueError(f"{proc.args} gave {reply!r}, expected {wanted!r}")

    def clock(proc):
        if args.resident_cpu:
            # The scheduler accounts for the running slice at switch-out.
            # A reader on another CPU may still be about to block on stdin.
            stat = Path(f"/proc/{proc.pid}/stat")
            deadline = time.monotonic() + 5
            while stat.read_text().rsplit(")", 1)[1].split()[0] == "R":
                if time.monotonic() > deadline:
                    raise TimeoutError(proc.args)
                time.sleep(0)
            return int(Path(f"/proc/{proc.pid}/schedstat").read_text().split()[0])
        return time.perf_counter_ns()

    samples = {name: [] for name, _ in engines}
    reports = {name: report.with_suffix("." + name) for name, _ in engines}
    live = []
    with ExitStack() as processes:
        for name, cmd in engines:
            if not args.resident_cpu:
                cmd = ["/usr/bin/time", "-o", reports[name], "-f", "%M", *cmd]
            proc = processes.enter_context(subprocess.Popen(
                cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE))
            live.append((name, proc))
            if args.direct:
                proc.stdin.write(b"true.\n")
                proc.stdin.flush()
            expect(proc, ready)
        for i in range(args.runs + 1):
            for name, proc in live[::(-1 if i % 2 else 1)]:
                start = clock(proc)
                proc.stdin.write(request.encode())
                proc.stdin.flush()
                expect(proc, expected)
                if i:
                    samples[name].append((clock(proc) - start) / 1e6)
        for _, proc in live:
            proc.stdin.close()
            if proc.wait(timeout=60):
                raise subprocess.CalledProcessError(proc.returncode, proc.args)
    for name in samples:
        median = statistics.median(samples[name])
        rss = [] if args.resident_cpu else [int(reports[name].read_text())]
        precision = 6 if args.resident_cpu else 3
        print(case, name, f"{median:.{precision}f}", *rss)


def representation(case, cmd, expected, request, ready):
    # One run of the same requests with observation records. The last
    # query record is the measured one: the serve loop or the direct query.
    records = report.with_suffix(".jsonl")
    if records.exists():
        records.unlink()
    run = subprocess.run(cmd, env=dict(os.environ, CETTA_PROLOG_OBSERVE=str(records)),
                         input=("true.\n" if args.direct else "") + request, text=True,
                         capture_output=True, timeout=120, check=True)
    if run.stdout != ready + "\n" + expected + "\n":
        raise ValueError(f"{cmd} gave {run.stdout!r}")
    goals = [json.loads(line) for line in records.read_text().splitlines()]
    goal = [r for r in goals if r["kind"] == "query"][-1]
    seen = goal["seen"]
    where = ("started on cells" if seen["cell_begin"]
             else ", ".join(f"moved to cells at {k} ({v})" for k, v in goal["moved"].items())
             or "shared")
    print(case, where, f"shared_steps={seen['shared_step']}", f"cell_steps={seen['cell_step']}",
          f"shared_clauses={seen['shared_clause']}", f"cell_heads={seen['cell_head']}")


def resident_instructions(cmd, expected, report, request, ready):
    # Subtract a warmed run from the same load plus additional requests.
    # Reverse the sample order in the second pair. Check all answers even
    # in the subtracted run and never interpret an absent counter as zero.
    def count(requests):
        measured = subprocess.run(
            ["perf", "stat", "-x,", "-e", "instructions:u", "-o", report, "--", *cmd],
            env=dict(os.environ, LC_ALL="C"), input=("true.\n" if args.direct else "") + request * requests, text=True,
            capture_output=True, timeout=120, check=True)
        if measured.stdout != ready + "\n" + (expected + "\n") * requests:
            raise ValueError(f"{cmd} gave {measured.stdout!r} for {requests} requests")
        for line in report.read_text().splitlines():
            fields = line.split(",")
            if len(fields) >= 3 and fields[2] == "instructions:u" and fields[0].isdigit():
                return int(fields[0])
        raise ValueError(f"unavailable instructions counter for {cmd}")

    samples = []
    for order in ((1, args.runs + 1), (args.runs + 1, 1)):
        observations = {n: count(n) for n in order}
        samples.append((observations[args.runs + 1] - observations[1]) / args.runs)
    return statistics.median(samples)


print("case representation" if args.representation
      else "case engine net_user_instructions" if args.instructions
      else "case engine main_cpu_ms" if args.resident_cpu
      else "case engine median_ms peak_rss_KiB")

with tempfile.TemporaryDirectory() as work:
    file, report = Path(work) / "bench.pl", Path(work) / "rss"
    if args.prepare:
        gate = Path(work) / "gate.pl"
        os.mkfifo(gate)
        file.write_text(":- include('gate.pl').\n:- include('source.pl').\n")
        cases = [
            ("ancestor", ancestor, "once(ancestor(alice,X))", "bob"),
            ("database", program, f"edge({n-1},X),item(key(k,pair(0,X)),X)", str(n)),
        ]
    if args.case:
        unknown = set(args.case) - {case for case, _, goal, _ in cases
                                   if goal or not (args.instructions or args.resident or args.resident_cpu
                                                   or args.representation)}
        if unknown:
            parser.error("unknown case for this mode: " + ", ".join(sorted(unknown)))
        cases = [case for case in cases if case[0] in args.case]
    for case, source, goal, expected in cases:
        request, ready = ".", "ready"
        if args.direct:
            request, ready = goal + ".\n", "true ;\nfalse."
            expected = "".join(f"X = {v} ;\n" for v in expected) + "false."
            query = top
        elif args.prepare:
            (Path(work) / "source.pl").write_text(source)
            query = f"write(ready),nl,flush_output,{goal},write(X),nl,halt"
        elif args.resident or args.resident_cpu or args.instructions or args.representation:
            if not goal:
                continue
            source += f"\nsample(X) :- {goal}.\n" + """
serve :- write(ready), nl, flush_output, ask.
ask :- get_code(C),
    ( C = -1 -> halt
    ; once(sample(X)), write(X), nl, flush_output, ask ).
"""
            query = "serve"
        else:
            query = f"{goal},write(X),nl,halt" if goal else "halt"
        if not args.prepare:
            file.write_text(source)
        options = ["--repl"] if args.direct else ["--query", query + "."]
        engines = [
            ("cetta", [args.cetta.resolve(), "--lang", "prolog", *options, file]),
            ("swipl", [args.swipl, "-q", "-f", "none", "-s", file, "-g", query, "-t", "halt"]),
        ]
        if args.reference:
            engines.insert(1, ("reference", [args.reference.resolve(), *engines[0][1][1:]]))
        if args.representation:
            representation(case, engines[0][1], expected, request, ready)
            continue
        if args.instructions:
            for engine, cmd in engines:
                instructions = resident_instructions(cmd, expected, report, request, ready)
                print(case, engine, f"{instructions:.0f}")
            continue
        if args.resident or args.resident_cpu:
            resident(case, engines, expected, report, request, ready)
            continue
        rows = {engine: [] for engine, _ in engines}
        for i in range(args.runs + 1):
            for engine, cmd in engines[::(-1 if i % 2 else 1)]:
                result = (prepare(cmd, expected, report, gate) if args.prepare
                          else measure(cmd, expected, report))
                if i:
                    rows[engine].append(result)
        for engine, data in rows.items():
            ms, rss = map(statistics.median, zip(*data))
            print(case, engine, f"{ms:.3f}", rss)
