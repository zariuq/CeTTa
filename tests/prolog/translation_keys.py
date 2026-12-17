"""Observations used by PeTTa's translator and Space predicates."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

# Equal class numbers mean that the keys differ by a renaming. Include
# sharing, open tails and different finite presentations of one cycle.
keys = [
    (0, "X = tag"), (1, 'X = "tag"'), (2, "X = 1"), (3, "X = 1.0"),
    (4, "X = 0.0"), (5, "X = -0.0"), (6, "var(X)"),
    (7, "X = k(A,A)"), (7, "X = k(B,B)"), (8, "X = k(_,_)"),
    (9, "X = [a|_]"), (10, "X = [a]"), (11, "X = [a|X]"),
    (11, "X = [a,a|X]"), (12, "X = k(X,_)"), (12, "X = k(k(X,A),A)"),
    (13, "X = k(k(X,_),_)"), (14, "X = k(_,X)"),
    (15, "X = k(a,b)"), (16, "X = k(b,a)"),
]
# Every probe publishes a value for both truth outcomes. An exception,
# lost answer or failed import cannot satisfy a negative control.
probes = [
    (1, "k(A,B) =@= k(B,A), var(A), var(B), A \\== B"),
    (1, "k(A,B) =@= k(C,A), A \\== B, B \\== C, C \\== A"),
    (0, "k(A,A) =@= k(A,_)"),
    (1, "T = k(A,[B,A]), copy_term(T,U), T =@= U, T \\== U, A \\== B"),
    (1, "subsumes_term(['Empty',_],['Empty',x])"),
    (0, "subsumes_term(['Empty',_],[_,x])"),
    (1, "subsumes_term(k(A,A),k(B,B)), A \\== B, var(A), var(B)"),
    (0, "subsumes_term(k(A,A),k(_,_))"),
    (1, "term_variables(k(B,A,B,C),Vars), Vars == [B,A,C]"),
    (1, "T = k(T,A,B), term_variables(T,V), V == [A,B], cyclic_term(T)"),
    (1, "pair(U,U)=pair(X,[box,X]), \\+cyclic_term(ok), cyclic_term(X)"),
    (0, "pair(U,U)=pair(X,[box,X]), \\+cyclic_term(X)"),
    (0, "unify_with_occurs_check(pair(U,U),pair(X,[box,X]))"),
    (1, "T = k(A,B), T =.. [k,B,A], A == B"),
    (1, "functor(T,k,2), T =.. [k,A,B], var(A), var(B), A \\== B"),
    (1, "is_list([a,_]), \\+is_list([a|_]), \\+is_list([x|y])"),
    (0, "L=[a|L], is_list(L)"),
    (1, "memberchk(A,[x,y]), A == x"),
    (1, "findall(A,member(A,[x,x,y]),[x,x,y])"),
    (1, "forall(member(A,[b,c]),atom(A)), var(A)"),
    (0, "forall(member(A,[b,1]),atom(A))"),
    (1, "keysort([b-1,a-3,b-2],[a-3,b-1,b-2])"),
    (1, "sort([b,a,b,a],[a,b])"),
    (1, "findall(X,(member(X,[a,b]),call(!)),[a,b])"),
    (1, "catch((X=lost,throw(k(X))),k(Y),(var(X),Y==lost))"),
    (1, "assertz(pk_row(a)),assertz(pk_row(b)),"
        "findall(A,(pk_row(A),(A==a->retract(pk_row(b)),assertz(pk_row(c));true)),[a,b]),"
        "findall(A,clause(pk_row(A),true),[a,c])"),
]

program = ":- dynamic(pk_row/1).\n"
expected = []
for i, (_, body) in enumerate(keys):
    program += f"pk_key({i},X) :- {body}.\n"
for i, (cls, _) in enumerate(keys):
    for j, (other, _) in enumerate(keys):
        program += (f"pk_test({len(expected)},R) :- pk_key({i},A), pk_key({j},B), "
                    "(A =@= B -> (A \\=@= B -> R=2 ; R=1) ; A \\=@= B -> R=0 ; R=2).\n")
        expected.append(int(cls == other))
for answer, body in probes:
    program += f"pk_test({len(expected)},R) :- (({body}) -> R=1 ; R=0).\n"
    expected.append(answer)


def verify(cmd, **kwargs):
    run = subprocess.run(cmd, check=True, capture_output=True, text=True, timeout=30, **kwargs)
    outputs = run.stdout.splitlines()
    if run.stderr or len(outputs) != len(expected):
        raise SystemExit(f"expected {len(expected)} results, got {len(outputs)}, {run.stderr}")
    for i, (value, wanted) in enumerate(zip(outputs, expected)):
        if value != (str(wanted) if sys.argv[1] == "--swipl" else f"({wanted})"):
            raise SystemExit(f"case {i} expected {wanted}, got {value!r} in "
                             f"{program.splitlines()[1 + len(keys) + i]}")


with tempfile.TemporaryDirectory() as work:
    rule = Path(work) / "keys.pl"
    rule.write_text(program)
    if sys.argv[1] == "--swipl":
        verify(["swipl", "-q", "-f", "none", "-s", rule, "-g",
                f"forall(between(0,{len(expected)-1},I),"
                "(findall(R,pk_test(I,R),[V]),writeln(V)))", "-t", "halt"])
    else:
        source = Path(work) / "keys.metta"
        source.write_text("!(import! &self (library lib_import))\n"
                          f'!(import_prolog_functions_from_file "{rule.as_posix()}" (pk_test))\n' +
                          "".join(f"!(println! (collapse (pk_test {i})))\n" for i in range(len(expected))))
        for setting in "01":
            verify([Path(sys.argv[1]).resolve(), "--lang", "petta", "--profile", "extended",
                    "--no-results", source], env=dict(os.environ, CETTA_PETTA_SEARCH_MACHINE=setting))
print(f"PASS: {len(keys)**2} translation key pairs and {len(probes)} PeTTa predicate controls")
