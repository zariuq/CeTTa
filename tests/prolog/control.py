"""Compare the ordered control fragment with the native ISO machine."""
from pathlib import Path
import subprocess
import sys
import tempfile

exe = Path(sys.argv[1]).resolve()
rules = (Path(__file__).parent / "control.tcalc").read_text()


def run(*opts):
    result = subprocess.run([exe, *opts], capture_output=True, text=True, timeout=15)
    if result.returncode or result.stderr:
        raise AssertionError((opts, result.returncode, result.stdout, result.stderr))
    return result.stdout


def transform(path, state, ticks):
    path.write_text(rules + "\n" + "(Tick)\n" * ticks + state + "\n")
    output = run("--lang", "tcalc", str(path))
    outcomes = [line[9:-1] for line in output.splitlines() if line.startswith("(outcome ")]
    if len(outcomes) != 1 or "(finished true)" not in output or "(solver scoped-pattern)" not in output:
        raise AssertionError(output)
    # The multiset printer orders spare ticks after Done but before
    # Uncaught. Only outer ticks are fuel. A thrown value is data.
    state = outcomes[0]
    while state.startswith("(Tick) "):
        state = state.removeprefix("(Tick) ")
        ticks -= 1
    while state.endswith(" (Tick)"):
        state = state.removesuffix(" (Tick)")
        ticks -= 1
    if ticks < 0:
        raise AssertionError(output)
    return state


def choice(goals):
    result = goals[-1]
    for goal in reversed(goals[:-1]):
        result = f"(Or {goal} {result})"
    return result


def call(body, arg="unit", cont="(v. (Yield v))"):
    return f"(Call (x. (k. {body})) {arg} {cont})"


def pick(cont):
    return call(choice([f"(@apply k {v})" for v in ("a", "b", "b")]), cont=cont)


def guard(test, yes, no):
    return f"(Guard (pass. {test}) (won. {yes}) {no})"


def catch_by(body, match, recovery="(@apply resume v)", cont="(got. (Yield got))"):
    return (f"(CatchBy (returning. {body}) (ball. (hit. {match})) "
            f"(v. (resume. {recovery})) {cont})")


def examples():
    yield "pick(X)", pick("(v. (Yield v))"), ["a", "b", "b"]
    yield "pick(X),!", pick("(v. (Cut (Yield v)))"), ["a"]
    local = call("(Cut (@apply k x))", "v")
    yield "pick(X),call(!)", pick(f"(v. {local})"), ["a", "b", "b"]
    yield "pick(X),!, (true;true)", pick("(v. (Cut (Or (Yield v) (Yield v))))"), ["a", "a"]
    yield "(first(X);X=c)", f"(Or {call(pick('(v. (Cut (@apply k v)))'))} (Yield c))", ["a", "c"]
    yield "pick(X),X=b", pick("(v. (Unify v b (Yield v)))"), ["b", "b"]
    yield "pick(X),X=z", pick("(v. (Unify v z (Yield v)))"), []
    yield "(X=a,fail;X=b)", "(Or (Bind a (x. Fail)) (Bind b (x. (Yield x))))", ["b"]
    yield "rel(a,X)", call("(Bind x (z. (Unify (Pair x z) (Pair a a) (@apply k z))))", "a"), ["a"]
    yield "rel(b,X)", call("(Bind x (z. (Unify (Pair x z) (Pair a a) (@apply k z))))", "b"), []
    yield "again(X)", call("(Bind a (x. (@apply k x)))", "b"), ["a"]
    first = pick("(z. (@apply pass z))")
    yield "once(pick(X))", guard(first, "(Yield won)", "Fail"), ["a"]
    yield "(pick(X)->true;X=z)", guard(first, "(Yield won)", "(Yield z)"), ["a"]
    yield "(pick(X)->fail;X=z)", guard(first, "Fail", "(Yield z)"), []
    yield "(pick(X)->(true;true);fail)", guard(
        first, "(Or (Yield won) (Yield won))", "Fail"), ["a", "a"]
    yield "((!,fail)->X=a;X=b)", guard("(Cut Fail)", "(Yield a)", "(Yield b)"), ["b"]
    yield "((X=old,fail)->X=bad;X=new)", guard(
        "(Bind old (x. Fail))", "(Yield bad)", "(Bind new (x. (Yield x)))"), ["new"]
    for query, test, yes, no, expected in (
        ("pick(X),once(!)", "(Cut (@apply pass v))", "(Yield won)", "Fail", ["a","b","b"]),
        (r"pick(X),\+(X=a)", "(Unify v a (@apply pass unit))", "Fail", "(Yield v)", ["b","b"]),
        (r"pick(X),\+((!,fail))", "(Cut Fail)", "Fail", "(Yield v)", ["a","b","b"]),
        ("pick(X),(true->!;fail)", "(@apply pass v)", "(Cut (Yield won))", "Fail", ["a"]),
        ("pick(X),(fail->fail;!)", "Fail", "Fail", "(Cut (Yield v))", ["a"]),
    ):
        yield query, pick(f"(v. {guard(test, yes, no)})"), expected
    handler = "(ex. (resume. (@apply resume ex)))"
    throwing = guard("(Throw b)", "(@apply out bad)", "(@apply out wrong)")
    yield "catch((throw(b)->X=bad;X=wrong),b,X=b)", (
        f"(Catch (out. {throwing}) b {handler} (v. (Yield v)))"), ["b"]
    capture = f"(Catch (k. (Or (@apply k a) (Throw b))) b {handler} (v. (Yield v)))"
    yield "catch((X=a;throw(b)),b,X=b)", capture, ["a", "b"]
    nested = f"(Catch (k. (Or (Throw b) (@apply k c))) z {handler} (v. (@apply out v)))"
    yield "catch(catch((throw(b);X=c),z,X=z),b,X=b)", (
        f"(Catch (out. {nested}) b {handler} (v. (Yield v)))"), ["b"]
    yield "catch((X=old,throw(b)),b,X=ok)", (
        "(Catch (k. (Bind old (x. (Throw b)))) b (ex. (k. (@apply k ok))) (v. (Yield v)))"), ["ok"]
    # Neither the protected goal nor recovery may commit the caller.
    inside = pick("(v. (Cut (@apply k v)))")
    yield "catch((pick(X),!),z,X=z)", (
        f"(Catch (k. {inside}) z {handler} (v. (Yield v)))"), ["a"]
    cut = f"(Catch (k. (Cut (@apply k v))) z {handler} (x. (Yield x)))"
    yield "pick(X),catch(!,z,X=z)", pick(f"(v. {cut})"), ["a", "b", "b"]
    recover = "(ex. (resume. (Cut (@apply resume v))))"
    cut = f"(Catch (k. (Throw z)) z {recover} (x. (Yield x)))"
    yield "pick(X),catch(throw(z),z,!)", pick(f"(v. {cut})"), ["a", "b", "b"]
    # Successful return and a rethrow in recovery both leave the inner trap.
    inner = f"(Catch (k. (@apply k unit)) b {handler} (v. (Throw b)))"
    yield "catch((catch(true,b,X=bad),throw(b)),b,X=b)", (
        f"(Catch (out. {inner}) b {handler} (v. (Yield v)))"), ["b"]
    inner = "(Catch (k. (Throw a)) a (ex. (resume. (Throw b))) (x. (@apply out x)))"
    yield "catch(catch(throw(a),a,throw(b)),b,X=b)", (
        f"(Catch (out. {inner}) b {handler} (v. (Yield v)))"), ["b"]
    twice = "(ex. (resume. (Or (@apply resume ex) (@apply resume ex))))"
    yield "catch((throw(b);X=c),b,(X=b;X=b))", (
        f"(Catch (k. (Or (Throw b) (@apply k c))) b {twice} (v. (Yield v)))"), ["b", "b"]

    any_ball = "(@apply hit ball)"
    second = "(Parts pair ball (l. (r. (@apply hit r))))"
    equal = "(Parts pair ball (l. (r. (Unify l r (@apply hit l)))))"
    subject = "(Throw (pair a b))"
    yield "catch(throw(a),Y,X=Y)", catch_by("(Throw a)", any_ball), ["a"]
    yield "catch(throw(pair(a,b)),pair(_,X),true)", catch_by(subject, second), ["b"]
    yield "catch(throw(pair(a,a)),pair(X,X),true)", catch_by("(Throw (pair a a))", equal), ["a"]
    yield "catch((X=old,throw(pair(a,b))),pair(_,X),true)", catch_by(
        f"(Bind old (x. {subject}))", second), ["b"]
    yield "catch((X=before;throw(pair(a,b))),pair(_,X),true)", catch_by(
        f"(Or (@apply returning before) {subject})", second), ["before", "b"]
    yield "catch(throw(pair(a,b)),pair(U,V),(X=U;X=V))", catch_by(
        subject, "(Parts pair ball (l. (r. (@apply hit (pair l r)))))",
        "(Parts pair v (u. (w. (Or (@apply resume u) (@apply resume w)))))"), ["a", "b"]
    nested_match = ("(Parts packet ball (tag. (p. (Unify tag err "
                    "(Parts pair p (l. (r. (Unify l r (@apply hit r)))))))))")
    yield "catch(throw(packet(err,pair(b,b))),packet(err,pair(X,X)),true)", catch_by(
        "(Throw (packet err (pair b b)))", nested_match), ["b"]
    # A failed match discards partial bindings and the protected retries.
    # Matching commits to recovery even if recovery then fails.
    for pattern, matcher, value in (("pair(Y,Y)", equal, ["b"]),
                                    ("other(Y,_)", "(Parts other ball (l. (r. (@apply hit l))))", ["b"]),
                                    ("pair(Y,_)", "(Parts pair ball (l. (r. (@apply hit l))))", [])):
        inner = catch_by(f"(Or {subject} (@apply returning wrong))", matcher, "Fail",
                         "(x. (@apply returning x))")
        yield (f"catch(catch((throw(pair(a,b));X=wrong),{pattern},fail),pair(_,X),true)",
               catch_by(inner, second), value)
    yield "pick(Y),catch(throw(pair(Y,Y)),pair(X,X),!)", pick(
        f"(v. {catch_by('(Throw (pair v v))', equal, '(Cut (@apply resume v))')})"), ["a","b","b"]
    inner = catch_by(subject, second, "(Throw (pair v c))", "(x. (@apply returning x))")
    yield "catch(catch(throw(pair(a,b)),pair(_,Y),throw(pair(Y,c))),pair(_,X),true)", (
        catch_by(inner, second)), ["c"]


source = ("pick(a). pick(b). pick(b). first(X) :- pick(X),!. "
          "rel(T,X) :- X=T, pair(T,X)=pair(a,a). again(X) :- X=a.")
count = stops = 0
with tempfile.TemporaryDirectory() as work:
    path = Path(work) / "control.tcalc"
    for goal, body, expected in examples():
        state = f"(Run {body} End End Top None)"
        final = "None"
        for value in expected:
            final = f"(Answer {value} {final})"
        final = f"(Done {final})"
        query = f"findall(X,({goal}),L),writeq(L),halt."
        for profile in ("iso", "iso-strict"):
            result = run("--lang", "prolog", "--profile", profile, "--query", query, "-e", source)
            assert result == "[" + ",".join(expected) + "]", (goal, result)
        actual = transform(path, state, 40)
        assert actual == final, (goal, actual, final)
        used = 0
        while state.startswith("(Run "):
            assert transform(path, state, 0) == state, (goal, state)
            state = transform(path, state, 1)
            used += 1
            stops += 1
            if used > 40:
                raise AssertionError((goal, state))
        assert state == final, (goal, state, final)
        count += 1
    assert transform(path, "(Run (Throw ball) End End Top None)", 1) == "(Uncaught ball None)"
    assert transform(path, "(Run (Throw (Tick)) End End Top None)", 3) == "(Uncaught (Tick) None)"
    missed = catch_by("(Throw (pair a b))", "(Parts pair ball (l. (r. (Unify l r (@apply hit l)))))")
    assert transform(path, f"(Run {missed} End End Top None)", 40) == "(Uncaught (pair a b) None)"
print(f"PASS: {count} higher-order Transform / Prolog traces, {stops} pause and resume boundaries")
