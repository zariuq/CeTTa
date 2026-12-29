import argparse
from itertools import count
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from relay_theories import compile_views
from check_contextual_checkers import judge

sys.path.insert(0, str(ROOT / "tests/tcalc"))
from transform_program import compile_module


def run(binary, src):
    with TemporaryDirectory() as work:
        source = Path(work) / "model.metta"
        source.write_text(src)
        p = subprocess.run([binary, "--lang", "relay", "--quiet", source],
                           cwd=ROOT, capture_output=True, text=True, timeout=90, check=True)
    if p.stderr:
        raise AssertionError(p.stderr[:500])
    return p.stdout.splitlines()


def check(binary, src, *expected):
    rows = run(binary, src)
    if rows != ["[" + x + "]" for x in expected]:
        raise AssertionError((rows, expected))


def transport(binary):
    path = Path("langdef/relay/ModelObservations.module")
    code = compile_views(binary, [("T", path, "Example")])["T"]
    top = f"""!(import! &self theory)
!(bind! &code {code})
"""
    worlds = '("Original") ("Image") ("Smaller")'
    push = '("Push" ("Image") ("Push" ("Original") ("Here")))'
    pull = '("Pull" ("Image") ("Pull" ("Smaller") ("Here")))'
    ctx = '(z. ("M" z z))'
    proof = f'(x. (y. ("Cong" {ctx} x y {push})))'
    send = f'(send {push} {worlds} ("A") ("B") ("A") ("B"))'
    reflect = f'(reflect {pull} {worlds} ("A") ("B"))'
    uniform = f'(uniform {worlds} {ctx} {proof})'
    def dispatch(q):
        return f'!(theory:inquire T &code (quote {q}) Check 5000000)\n'

    bad = [send.replace(push, pull), reflect.replace(pull, push),
           uniform.replace("x y", "x x"), send.replace(worlds, '("Original") ("Smaller") ("Image")')]
    questions = [send, reflect, uniform, *bad]
    # Exercise the ordinary executable separately from article reconstruction.
    # Rule labels identify the source for people. Firing must be independent
    # of those labels, even for a hypothesis below two binders.
    with TemporaryDirectory() as work:
        image = Path(work) / "Example.tcalc"
        program = compile_module(binary, Path(work), path, "Example")
        numbers = count()
        indexed, changed = re.subn(r'(?m)^\(transform "(?:[^"\\]|\\.)*"',
                                   lambda _: f'(transform "r{next(numbers)}"', program)
        assert changed == program.count("(transform ") > 0
        for text in (program, indexed):
            image.write_text(text)
            for i, q in enumerate(questions):
                result = judge(binary, image, f"(goal {q} (@ (accepted)))\n", 5000000)
                assert result is (i < 3), (q, result)

    check(binary, top + "".join(map(dispatch, questions)),
          *(["(Checked T)"] * 3 + ["(NotDerived T)"] * len(bad)))
    # Replay across processes with the goal independently supplied.
    receipt, = run(binary, top + f"""
!(let (Evidence T $q $proof $fields)
   (theory:inquire T &code (quote {send}) Explain 5000000) $proof)""")
    if not receipt.startswith("[(ByProof T "):
        raise AssertionError(receipt)
    wrong = send[:-6] + '("A"))'
    check(binary, top + f"""
!(bind! &proof (quote {receipt[1:-1]}))
!(theory:review-in T &code (quote {send}) &proof 5000000 Check)
!(theory:review-in T &code (quote {wrong}) &proof 5000000 Check)""",
          "(Checked T)", "(Rejected article)")


def readings(binary):
    source = (ROOT / "examples/relay/model_reading.metta").read_text()
    check(binary, source + """
!(bind! &given (quote ((Line (Resolve 0 0 1 0) (Contextual 0 ((Pos (q a))))))))
!(bind! &imported (reading:from-prefix &q &given 10 3000000))
!(reading:replay &q &imported 3000000)
!(reading:from-prefix &q (quote ((Line (Resolve 0 0 1 0) (Contextual 0 ((Neg (q a))))))) 10 3000000)
!(reading:start (reading:ask v1 &s &r () (In &no) (quote (Pos (q a)))) 0 0)
!(reading:ask v1 &s &r () Entails (quote (Pos (q $x))))
!(reading:ask v1 &s &r &r Entails (quote (Pos (q a))))
!(reading:replay &left (Evidence &left (Table False 1)) 0)
!(reading:resume &next &hold 10 0)
!(reading:revise &next &proof (0 1))
!(let (Revision () $pending) (reading:revise &q &proof (0 1))
    (reading:replay &q (reading:resume &q $pending 0 3000000) 3000000))
""",
          "(Checked Superposition)", "(Rejected stale)",
          "(Unsettled ((Missing 3 (0)) (Missing 5 (3))))",
          "(Checked (InModel True))", "(Rejected stale)", "(Checked (InModel False))",
          "(Checked Superposition)", "(Rejected prefix)",
          "(Rejected (Falsified 1 2))", "(Rejected observation)", "(Rejected assumptions)",
          "(Rejected table)", "(Rejected stale)", "(Rejected correspondence)", "(Checked Superposition)")
    image = (ROOT / "examples/relay/finite_image.metta").read_text()
    check(binary, image, "(Checked (InModel False))", "(Checked (InModel True))",
          "(Rejected stale)")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description="Check resumable observations and HO map rules")
    cli.add_argument("--binary", default="./cetta")
    args = cli.parse_args()
    readings(args.binary)
    transport(args.binary)
    print("PASS: model readings, revision, receipt scope and higher-order transport")
