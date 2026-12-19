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
    return outcomes[0].removesuffix(" (Tick)" * outcomes[0].count(" (Tick)"))


def choice(goals):
    result = goals[-1]
    for goal in reversed(goals[:-1]):
        result = f"(Or {goal} {result})"
    return result


def call(body, arg="unit", cont="(v. (Yield v))"):
    return f"(Call (x. (k. {body})) {arg} {cont})"


def pick(cont):
    return call(choice([f"(@apply k {v})" for v in ("a", "b", "b")]), cont=cont)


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
    handler = "(ex. (resume. (@apply resume ex)))"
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
        while state.startswith("(Run "):
            assert transform(path, state, 0) == state, (goal, state)
            state = transform(path, state, 1)
            stops += 1
            if stops > 1000:
                raise AssertionError((goal, state))
        assert state == final, (goal, state, final)
        count += 1
    assert transform(path, "(Run (Throw ball) End End Top None)", 1) == "(Uncaught ball None)"
print(f"PASS: {count} higher-order Transform / Prolog traces, {stops} pause and resume boundaries")
