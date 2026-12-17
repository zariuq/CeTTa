"""Compare ordered REPL answers and errors with an earlier native CeTTa."""
import argparse
from itertools import chain, product
from pathlib import Path
import random
import re
import subprocess

PROGRAM = """
pick(a). pick(b). pick(b). pair(a,b). pair(a,c). pair(b,d). same(X,X). echo(X,X).
row(k,a,b). row(k,a,b). row(k,b,a). row(k,h(x),d).
row(k,U,U). row(k,X,C) :- pick(X),C=h(X). row(k,c,X). row(k,last,z).
row(j,U,U). row(j,a,b). row(j,A,B) :- A=f(B).
pairs(K,P) :- row(K,A,B), P=p(A,B).
cross(K,P) :- row(K,A,B), pick(B), P=p(A,B).
closed(K,P) :- row(K,A,B), !, P=p(A,B).
lengths(K,P) :- row(K,A,B), atom(A), atom_length(A,N), P=p(N,B).
parts(K,P) :- row(K,A,B), (var(A)->A=f(B);true), P=p(A,B).
ordered(K,P) :- row(K,A,B), (A @< B->P=p(A,B);P=p(B,A)).
repeated(K,P) :- row(K,A,A), P=p(A,A).
eval_one(A,X) :- X is A.
eval_two(A,B,X) :- X is A+B.
"""
# No generated query writes the delimiter. A query may fail, throw, or
# print several answers. Both streams need their own boundary.
BOUNDARY = "write('END'),nl,write(user_error,'END'),nl(user_error).\n"
ENV = (
    "true", "A=a", "A=B", "B=f(A)", "A=g(U,V)", "A=f(A)", "A=[X|A]",
    "A=g(A,B,C,h(C,B))", "A=g(X,A),B=g(Y,B)", "A=Y,B=X", "A=[A]",
    "A=[X,Y]", "A=f(B),B=g(A,U)", "A=g(A,X,X),B=g(B,X,Y)",
    "A=f(B,A),B=h(A,C)", "A=f(X,A),B=f(X,A)", "A=[a,b|T]", "B=K,T=A",
)


def batches():
    terms = ("a", "b", "A", "B", "U", "X", "Y", "f(X)", "f(Y)", "f(a)",
             "g(A,B)", "g(Y,A)", "h(X,X)", "h(X,Y)", "[X|A]", "[A,B,X]",
             "[B|B]", "1", "1.0", "0", "-0.0", "0.0", "[]")
    yield "subsumption", [f"{env},subsumes_term({a},{b})"
                          for env, a, b in product(ENV, terms, terms)]
    operations = (
        "term_variables(A,T)", "copy_term(A,T)", "acyclic_term(A)", "ground(A)",
        "arg(1,A,T)", "arg(2,A,T)", "arg(0,A,T)", "arg(4,A,T)", "arg(-1,A,T)",
        "functor(A,N,R)", "A=..L", "functor(A,F,N),A=..L",
        "copy_term(A,T),term_variables(T,R)", "term_variables(A,[U|V])",
        "term_variables(A,[U|U])", "term_variables(A,[A|T])", "term_variables(A,[X,Y])",
        "copy_term(A,T),T=..L", "arg(4,A,T),term_variables(T,L)", "A=..[X|B]",
        "copy_term(A,Y),X==B", "term_variables(A,A)",
        "term_variables(A,T),copy_term(A,Y),term_variables(Y,S)",
        "arg(1,A,T),T=..L", "arg(1,A,T),T==A",
        "copy_term(A,X),arg(1,X,Y),acyclic_term(Y)", "A=..[f,B|Y]",
        "call(arg,1,A,T)", "call(functor,A,N,R)", "call(ground,A)", "call(copy_term,A,T)",
        "call(acyclic_term,A)", "call(term_variables,A,T)", "call(subsumes_term,A,X)",
    )
    yield "structures", [f"{env},{op}" for env, op in product(ENV, operations)]
    rng = random.Random(32997)
    values = ("a", "1", "1.0", "[]", "-1", "0", "3", "65536", "U", "foo",
              "[U]", "[f|T]", "[U,V]", "f(a)", "[a,Y,X]", "[a,b,c|T]", "[3,1]",
              "[1]", "[f,A,X]", "[U|t]", "[[a]]", "[[a],b]", "A", "B", "[x|A]", "Z")
    inputs = []
    for _ in range(4800):
        env = rng.choice(ENV)
        a, b, c = (rng.choice(values) for _ in range(3))
        op = rng.choice([f"{a} =.. {b}", f"arg({a},{b},{c})", f"functor({a},{b},{c})",
                         f"term_variables({a},{b})", f"copy_term({a},{b})"])
        inputs.append(f"{env},{op}")
    yield "arguments", inputs
    controls = ("pick(X)", "pair(X,Y)", "true", "false", "fail", "!", "call(!)",
                "call(pick,X)", "call(pair(X),Y)", "call((pick(Y),!))", "(pick(Y),!)",
                "(fail;X=y)", "var(X)", "X=Y", r"\+ (X=a,fail)", "atom(X)", "write(z)",
                "atom_length(a,N)", "(pick(X)->Y=first;Y=last)", "(call(pick,X),!)",
                "(X=a;X=b)", "(X=ok;fail)", "X=f(X)", "G=pick(X),call(G)",
                "catch(throw(t),E,E=t)", "X=1")
    yield "control", [",".join(f"({q})" for q in rng.choices(controls, k=3))
                      for _ in range(4500)]
    extended = ENV + ("T=[a,b,c|T]", "A=f(X,B),X=U,U=c,B=z(A)",
                      "A=f(X,B),X=U,U=g(B),B=z(A)", "A=f(B,C),B=t(C,A),C=v(A,B)")
    actions = (
        "X=a", "Y=Z", "X=Y", "var(Y)", "call(pick,X)", "pick(U)", "call(=(A),B)",
        "call(=,X,Y)", *controls[9:], r"A\==B", "A==B", "A=f(B)", "A=X", "B=X",
        "A=Y", "copy_term(A,T)", "copy_term([X|A],T)", "copy_term(A,A)",
        "term_variables(A,T)", "A=..T", "arg(1,A,T)", "arg(2,A,T)", "functor(A,T,N)",
        "acyclic_term(A)", "ground(A)", "subsumes_term(A,B)", "writeq(A)", "writeq(B)",
        "X@<Y", "X@<A", "G=..[pick,Y],call(G)", "T=f(A),copy_term(T,L)", "A=..[g,X,Y]",
        "A=..[f,B|Y]", "call(arg,1,A,T)", "(true;fail)", "B=..[f,A,X]", "arg(1,B,T)",
        r"\+false", r"B\=f(B)", "B=f(A)", "A=B",
    )
    rng.seed(932251)
    yield "mixed", [f"{rng.choice(extended)},({a}),({b})"
                    for a, b in (rng.choices(actions, k=2) for _ in range(12000))]
    goals = ("X", "Y", "Z", "a", "f(X,Y)", "fail", "pick(A)", "!", "call(!)",
             "atom_length(B,N)", "(fail,1)", "(X= !,Y=X)", "true", "(X=ok,!)", "1", "(fail;X=ok)")
    before = ("X= !", "Z= !", "Y= !", "G=pick(X)", "true", "pick(X)")
    yield "meta", [f"{a},call(({b},{c}))" for a, b, c in product(before, goals, goals)]
    calls = ("pairs", "cross", "closed", "lengths", "parts", "ordered", "repeated")
    keys = ("k", "j", "absent", "K")
    answers = ("P", "p(U,U)", "p(a,X)", "p(X,b)", "p(f(X),X)", "p(_,_)")
    suffixes = ("true", "!", "call(!)", "P=p(Y,Y)", "term_variables(P,V)", "var(K)",
                "(fail;true)", "copy_term(P,S)", "ground(P)", "atom_length(a,N)")
    yield "rule alternatives", [f"{pred}({k},{a}),{end}"
                                for pred, k, a, end in product(calls, keys, answers, suffixes)]
    yield from arithmetic_queries()
    yield from scope_queries()


def scope_queries():
    # A caller may still have answers when the protected computation
    # fails, throws, commits, or returns several groups of solutions.
    contexts = ("true", "pick(K)", "K=M", "K=a", "K=g(M,K)", "M=f(K,M)")
    generators = (
        "pick(X)", "pair(K,X)", "pick(X),!", "pick(X),call(!)", "X=K", "X=f(K,X)",
        "pick(X),K=M", "pick(X),fail", "pick(X),write(X)", "pick(X),throw(tag(X,K))",
        "X=a;throw(tag(X,K))", "pick(X),Y is 1/0", "call(pair,K,X)", "false",
        "K^pair(K,X)", "findall(A,pair(K,A),X)", "bagof(A,pair(K,A),X)",
        "catch((pick(X),throw(tag(X,K))),tag(V,K),X=V)",
    )
    endings = ("true", "!", "call(!)", "term_variables(R,V)", "var(K)", "R=[a|T]",
               "copy_term(R,C)", "(fail;R=K)")
    queries = []
    collectors = ("findall", "bagof", "setof")
    for before, gen, collect, end in product(contexts, generators, collectors, endings):
        group = f"{collect}(p(K,X,X),({gen}),R)"
        queries.append(f"{before},catch({group},E,R=error(E)),{end}")
        queries.append(f"{before},{collect}(X,catch(({gen}),tag(Y,K),X=Y),R),{end}")
    yield "collection scopes", queries
    # Exercise the same keys without an enclosing handler, including
    # variables shared with the template.
    patterns = ("X", "K-X", "t(A,B,X,X,U)", "[K,A|X]")
    generators = (
        "pair(K,X)", "pick(X),K=g(X,A)", "pick(X),K=g(T,T)", "K^pair(K,X)",
        "K=f(X),X=g(K,U)", "X=K;X=A;X=B", "X=A,K=B;X=B,K=A",
        "X=f(X,b);X=f(X,a);X=f(X,b)", "X=f(X,a),K=X;X=f(X,b),K=X",
        "pick(X),atom_length(X,K)", "pick(X),!", "pick(X),call(!)",
        "K=a,X=A;K=b,X=B;K=a,X=A", "K^bagof(A,pair(K,A),X)",
    )
    yield "direct collections", [
        f"{env},{collect}({pattern},({gen}),R),term_variables(R,V)"
        for env, collect, pattern, gen in product(ENV, collectors, patterns, generators)
    ]
    # When a pair of cycles repeats before its second fields differ,
    # ordering and subsequent unification must follow the same back edge.
    yield "cyclic group observations", [
        "A=f(f(A,1),0),B=f(B,0),setof(V,(V=A;V=B;V=f(A,2)),L)",
        "A=f(f(A,1),0),B=f(f(B,0),1),bagof(V,((Y=z,K=A,V=0);(Y=z,K=B,V=1)),L)",
        "X=f(Y,U),Y=f(X,Y),bagof(A,(K=f(A,B),X=K),[X|R]),K=X",
    ]
    catchers = ("E", "tag(Y,K)", "tag(Y,Y)", "error(_,_)")
    recovery = ("fail", "!", "pick(R)", "R=seen(X,Y,K)", "throw(second)")
    yield "handler scopes", [
        f"{before},catch(catch(({gen}),{pattern},({recover})),Outer,R=outer(Outer))"
        for before, gen, pattern, recover in product(contexts, generators, catchers, recovery)
    ]



def arithmetic_queries():
    # Exercise every arithmetic operation through a direct expression,
    # an expression carried in a clause slot, and a constructed call.
    environments = (
        "A=2,B=3", "A=T", "A=f(B),B=g(A)", "A=1.0,B=0", "A=1,B=0.0",
        "A=1,B=A+1", "A=B,B=T", "A=2+T,B=T*4,T=3", "A=1.0e300,B=9",
        "A=1+A,B=2", "A=abs(B),B= -2", "A=1.0,B=wrap(T)", "A= -1.5,B= -2.0",
        "A= -9223372036854775808,B= -1", "A=9007199254740993,B=9007199254740992.0",
        "A=9223372036854775807,B=1", "A= -0.0,B=0.0", "A= -1,B=9007199254740993",
    )
    unary = ("+", "-", "abs", "sign", "\\", "float", "float_integer_part",
             "float_fractional_part", "ceiling", "round", "floor", "truncate",
             "sin", "cos", "exp", "log", "atan", "asin", "acos", "sqrt", "tan")
    binary = ("+", "-", "*", "/", "//", "rem", "mod", "div", "**", "^",
              "max", "min", "atan2", "<<", ">>", "/\\", "\\/", "xor")
    expressions = ["A", "B", "pi", "T", "sqrt(A+B)", "bad(A)", "A+B*A"]
    expressions += [f"{op}({arg})" for op, arg in product(unary, ("A", "B", "A+B"))]
    expressions += [f"{op}({args})" for op, args in product(binary, ("A,B", "B,A", "T,A"))]
    for name, template in (("direct", "X is ({})"), ("clause", "eval_one(({}),X)"),
                           ("call", "call(is,X,({}))"), ("target", "A is ({})")):
        yield f"arithmetic {name}", [f"{env},{template.format(expr)}"
                                     for env, expr in product(environments, expressions)]
    comparisons = ("=:=", "=\\=", "=<", "<", ">", ">=")
    values = ("A", "B", "T", "A+B", "B-A", "0", "1.0")
    yield "numeric comparisons", [f"{env},({a}) {op} ({b})"
                                  for env, a, op, b in product(environments, values, comparisons, values)]
    calls = ("Y is X+A", "Y is B+X", "eval_two(B,X,Y)", "A<X", "B=:=X")
    yield "arithmetic retries", [f"{env},(X=1;X=2),({goal};Y=ok)"
                                 for env, goal in product(environments, calls)]


def handler_queries():
    source = PROGRAM + """
expose(A,B,R) :- catch((X=A,throw(tag(A,B))),tag(K,L),var(X)),R=out(K,L).
alias(A,B,R) :- catch((X=V,X=A),_,fail),R=out(X,V,B).
rethrow(A,B,R) :- catch(catch(throw(tag(A,B)),other,fail),tag(K,L),R=out(K,L)).
equal(A,B,R) :- catch(throw(tag(A,B)),tag(K,K),R=out(K)).
recovered(A,B,R) :- catch((X=broken,throw(tag(A,U,U))),tag(K,L,M),
                           (var(X),L==M,L\\==U)),R=out(K,L,M,B).
after(A,B,R) :- catch((X is A+1,throw(tag(X))),tag(K),var(X)), T is K+1, R=out(B,T).
choose(A,B,R) :- catch((pick(X), (X==b->throw(tag(A));true)),tag(K),var(X)),
                 R=out(A,B,K,X).
names(A,B,R) :- (catch((pick(Y),throw(tag(B,V))),tag(_,_),T=U);U=extra),
                write(Y),R=out(A,B,Y,T,U).
error_item(A,B,R) :- catch(catch(throw(tag(X,A)),tag(X,Y),true),outer(U,V),true),
                     atom_length(Y,2),R=out(A,B,U,V).
"""
    inputs = ("a", "1", "3.5", "A", "B", "X", "f(X,Y)", "[A|B]")
    suffixes = ("true", "write(R)", "term_variables(R,V)", "copy_term(R,C)")
    queries = []
    for env, name, a in product(ENV, ("expose", "alias", "rethrow", "equal", "recovered",
                                     "after", "choose", "names", "error_item"), inputs):
        call = f"{name}({a},A,R)"
        queries.append(f"{env},findall(R,{call},List)")
        for tail in suffixes:
            queries.append(f"{env},catch(({call},{tail}),E,Seen=E)")
    yield "compiled handlers", queries, source
    chars = ("a", "'λ'", "'😀'", "''", r"'a\x0\b'", "0", "A", "X", "f(A)", "[]")
    lists = ("A", "X", "Y", "[]", "0", "1", "97", "-1", "55296", "1114112", "[a|A]",
             "[X|X]", "[Y,Y]", "[97,0,98]", "[A]", "[0|T]", "[aa,A]", "[0|x]")
    yield "character operations", [
        f"{env},catch({op}({a},{b}),E,Seen=E)"
        for env, op, a, b in product(("true", "A=[A]", "A=[Y|A],Y=X", "X=97"),
                                      ("atom_length", "atom_codes", "atom_chars", "char_code"),
                                      chars, lists)
    ], PROGRAM

    atoms = ("''", "a", "'aλ'", r"'a\x0\b'", "'😀'", "A", "B", "X", "Y", "1", "f(X)")
    yield "atomic splits", [
        f"{env},findall(X-Y,atom_concat({a},{b},{c}),List)"
        for env, a, b, c in product(("true", "X=Y", "A=X,B=Y"), atoms, atoms, atoms)
    ], PROGRAM
    source = PROGRAM + """
show(X,Y):- (Z=W;true),write(Z-W),X=Z,Y=W.
shared(R):-catch(throw(tag(A,A)),tag(X,Y),true),write(Y),R=out(X,Y).
age(R):-catch(throw(tag(U)),tag(A),write(K)),U=K,R=out(A,K,U).
quoted(R):-catch((Z=broken,write(Z),throw(done)),done,(var(Z),write(kept))),R=Z.
names(R):- (catch((pick(Y),throw(tag(Y,V))),tag(_,_),T=U);U=extra),
           write(Y),R=out(Y,T,U).
"""
    yield "names across observations", [
        f"{env},({call}),({tail})"
        for env, call, tail in product(
            ("true", "X=Y", "A=f(B),B=g(A,U)", "X=Y,Y=T"),
            ("show(A,B)", "shared(X)", "age(X)", "quoted(X)", "findall(R,names(R),X)",
             "writeq(f(A,X,Y))", "write_term(A-Y,[variable_names(['AA'=A])])"),
            ("true", "write(A-X-Y)", "copy_term(A-X-Y,R)", "term_variables(X-Y,T)"))
    ], source



def clause_queries():
    # A head can observe an argument directly, match some of its fields,
    # construct a missing argument or identify an earlier variable.
    heads = ("A", "B", "C", "a", "b", "0", "0.0", "-0.0", "1", "1.0", r"'pi\x0\k'",
             "f(A)", "f(B)", "f(a)", "f(1)", "g(A,A)", "g(A,B)", "g(B,A)", "g(A,f(B))",
             "[]", "[A]", "[A|B]", "[x,y|B]", "[A,A]", "h(A,B,C)", "k(f(A),g(B,C))")
    args = ("X", "Y", "U", "a", "b", "0", "0.0", "1", "1.0", r"'pi\x0\k'",
            "f(X)", "f(Y)", "f(a)", "g(X,X)", "g(X,Y)", "g(Y,X)", "g(X,f(Y))",
            "[]", "[X]", "[X|Y]", "[x,y|Y]", "[X,X]", "h(X,Y,U)", "k(f(X),g(Y,U))")
    env = ("true", "X=1", "X=Y", "X=f(Y)", "Y=g(X,U)", "X=f(X)", "Y=g(X,Y)",
           "X=f(Y),Y=g(X,U)", "X=[U|X]", "X=g(X,U),Y=g(Y,U)", "X=1+2", "Y=0.0",
           "X=f(Y),U=Y", "X=U,U=Y")
    bodies = ("true", "A=B", "O=out(A,B,C)", "A=f(B),B=g(A,U), O=pair(A,U)", "O=[A,B|C]",
              "copy_term(f(A,B,C),O)", "(A=a;B=b), O=p(A,B)", "(A=1->O=B;O=C)",
              "(B=f(A),!,O=A;O=bad)", "var(A),A=[C|B]", "A==B", "A @< B",
              "(A @< B->O=x;O=y)", "term_variables(g(A,B,C),O)", "subsumes_term(A,B)",
              "arg(1,A,B),O=C", "acyclic_term(A)", "A is B+1", "O is A+B",
              "N is 2+3,M is N*N,O=v(N,M)", "A is B+1, D is A+1,O=D",
              "atom_length(a,N), O=q(A,B,N)", "catch(throw(ball(C)),ball(Z),O=Z)",
              r"\+ A=B", "(B=C,fail;O=k(B,C))", "O=..[p,A,B,C]", "A=f(A),O=A",
              "A=f(B), B=g(A,C),copy_term(A,O)")
    tails = ("true", "X=Y", "X @< Y", "copy_term(X-Y,V)", "term_variables(X-Y-O,Vars)",
             "atom_length(a,N)", "ground(O)", "var(Y)", "call(=,X,O)")
    rng = random.Random(310374)
    for batch in range(3):
        clauses = []
        for k in range(120):
            for _ in range(5):
                a, b, c = rng.choices(heads, k=3)
                clauses.append(f"r{k}({a},{b},{c},O) :- {rng.choice(bodies)}.")
        queries = []
        for i in range(12000):
            a, b, c = rng.choices(args, k=3)
            if i % 6 == 0:
                a, b, c = "X", "Y", "U"
            q = f"r{rng.randrange(120)}({a},{b},{c},O)"
            if i % 5 == 1:
                q = f"call({q})"
            queries.append(f"{rng.choice(env)},{q},({rng.choice(tails)})")
        yield f"clause batch {batch}", queries, "\n".join(clauses)


def rename(line):
    # Source names remain exact. Only fresh printed identifiers vary.
    names = {}
    return re.sub(r"_G[0-9]+", lambda m: "?" + str(names.setdefault(m.group(), len(names))), line)


def observations(exe, profile, queries, source=None):
    text = "".join(f"{query}.\n{BOUNDARY}" for query in queries)
    run = subprocess.run([exe, "--lang", "prolog", "--profile", profile, "--repl", "-e",
                          PROGRAM if source is None else source],
                         input=text, capture_output=True, timeout=60, text=True, check=True)
    answers = run.stdout.split("END\ntrue ;\nfalse.\n")
    errors = run.stderr.split("END\n")
    if len(answers) != len(queries) + 1 or len(errors) != len(answers) or answers[-1] or errors[-1]:
        raise ValueError(f"{exe.name} lost a query boundary")
    for query, out, err in zip(queries, answers[:-1], errors[:-1], strict=True):
        if "syntax_error" in err:
            raise ValueError(f"{exe.name} rejected {query!r} with {err!r}")
        yield tuple(rename(line) for line in out.splitlines(keepends=True)), rename(err)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("--reference", type=Path, required=True)
    args = parser.parse_args()
    if args.cetta.samefile(args.reference):
        parser.error("the reference must be an independent build")
    for profile in ("iso", "iso-strict"):
        common = ((name, queries, PROGRAM) for name, queries in batches())
        for name, queries, source in chain(common, handler_queries(), clause_queries()):
            old = observations(args.reference.resolve(), profile, queries, source)
            new = observations(args.cetta.resolve(), profile, queries, source)
            for query, left, right in zip(queries, old, new, strict=True):
                if left != right:
                    raise SystemExit(f"{profile} {name} {query} expected {left!r}, got {right!r}")
            print(f"PASS: {profile} {len(queries)} {name} queries", flush=True)


if __name__ == "__main__":
    main()
