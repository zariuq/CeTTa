"""Project proof output away, replay each witness, and vary the receiving claim."""
import argparse
import base64
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from guest_derivations import display, forms
from transform_program import ROOT, check_program


def run(cmd, limit=90):
    result = subprocess.run(cmd, text=True, cwd=ROOT, capture_output=True, timeout=limit)
    assert not result.returncode and not result.stderr, (result.stderr[:500], result.stdout[:500])
    return result.stdout


def compile_all(binary, work):
    calls = ("compile-transform", "compile-recording", "compile-with-proofs")
    pages = tuple(dict.fromkeys(row[0] for row in CASES))
    source = "tests/tcalc/modules/gslt/LocalFacts.module"
    paths = {}
    for lang in ("petta", "he"):
        driver = ['!(import! &self "lib/tcalc_gslt_proofs.metta")']
        for page in pages:
            for call in calls:
                dest = work / f"{page}-{lang}-{call}.tcalc"
                paths[page, lang, call] = dest
                driver.append(f'''!(case (gslt:{call} "{source}" "{page}" LNil)
   (((Compiled $rules $n $text) (fs:write {json.dumps(str(dest))} $text))
    ($why (Failed {page} {call} $why))))''')
        result = run([binary, "--lang", lang, "-e", "\n".join(driver)])
        assert "Failed" not in result, result[:500]
    images = {}
    for page in pages:
        for call in calls:
            image = paths[page, "petta", call]
            assert image.read_bytes() == paths[page, "he", call].read_bytes()
            check_program(image.read_text(), source, page)
            images[page, call] = image
        assert 'proof:' not in images[page, calls[0]].read_text()
    return images


def execute(binary, image, job, profile="budget=60000"):
    req = ('!(transform:outcomes (str:concat (document:text &image) '
           + json.dumps(job + "\n") + ') ' + json.dumps(profile) + ')')
    result = run([binary, "--lang", "relay", "--quiet", "--relay-text", "image", image, "-e", req])
    [trace] = forms(result.strip()[1:-1])
    summary = trace[-1]
    assert summary[0] == "explored", (job, str(summary)[:90])
    rows = [r[1] for r in trace if r[0] in ("outcome", "selected") and len(r) == 2
            and isinstance(r[1], tuple) and r[1][:1] == ("answer",)]
    return rows, summary


def finished(binary, image, job):
    rows, summary = execute(binary, image, job)
    assert ("finished", "true") in summary and ("cycle", "false") in summary, (job, summary)
    return rows


def alpha(term, names=()):
    if not isinstance(term, tuple):
        return ("index", names.index(term)) if term in names else term
    if len(term) == 2 and isinstance(term[0], str) and term[0].endswith("."):
        return ("binder", alpha(term[1], (term[0][:-1], *names)))
    return tuple(alpha(t, names) for t in term)


# An input, its expected set of outputs and an independent negative claim.
# Each output is a tuple of ports. An empty tuple means the judgment has no outputs.
CASES = (
    ("PureBinder", 'has ("Lam" ("Nat") (x. x))',
     ['("Pi" ("Nat") (y. ("Nat")))'], '("Pi" ("Nat") (y. ("Bool")))'),
    ("PureBinder", 'has ("Lam" ("Nat") (x. ("Lam" ("Bool") (y. x))))',
     ['("Pi" ("Nat") (z. ("Pi" ("Bool") (w. ("Nat")))))'],
     '("Pi" ("Nat") (z. ("Pi" ("Bool") (w. ("Bool")))))'),
    ("HigherFact", 'test ("Box" ("A") (x. x))',
     ['("Box" ("A") (z. z))'], '("Box" ("A") (x. ("A")))'),
    ("ScopeChoice", 'both ("A")', ['("Pair" ("A") ("B"))'], '("Pair" ("A") ("A"))'),
    ("ScopeChoice", 'choice ("A")', ['("A")', '("B")'], '("Pair" ("A") ("B"))'),
    ("ScopeChoice", 'leak ("A")', [], '("Pair" ("A") ("A"))'),
    ("NoAssumption", 'ok ("A")', [''], None),
    ("Groups", 'admit ("Tokens")', [''], None),
    ("Groups", 'admit ("Tokens" ("A"))', [''], None),
    ("Groups", 'admit ("Tokens" ("B"))', [], None),
    ("Groups", 'admit ("Tokens" ("A") ("B"))', [], None),
    ("Groups", 'eq ("Open" ("Tokens")) ("Closed" ("Tokens"))', ['("Here")'], '("There")'),
    ("Groups", 'eq ("Open" ("Tokens" ("A"))) ("Closed" ("Tokens" ("A")))', [], '("Here")'),
)


def relay_value(binary, request):
    line = run([binary, "--lang", "relay", "--quiet", "-e", f"!{request}"]).strip()
    assert line.startswith("[") and line.endswith("]"), line[:160]
    [value] = forms(line[1:-1])
    return value


def pack(binary, value):
    data = relay_value(binary, f"(transform:pack (quote {display(value)}))")
    assert isinstance(data, str), data
    wire = base64.b64decode(json.loads(data), validate=True)
    assert wire.startswith(b"QDAG0001TCTERM01")
    return data


def unpack(binary, data, bound=65536):
    return relay_value(binary, f"(transform:unpack {data} {bound})")


def transported(binary, value):
    # The writer and reader run in different processes. No token, local id
    # or open session from discovery can give the reader a proof.
    restored = unpack(binary, pack(binary, value))
    assert alpha(restored) == alpha(value), (restored, value)
    return restored


def check_ports(binary, qdag):
    [value] = forms('(item (x. (y. x)) (a. (b. a)) "abc" 23)')
    data = pack(binary, value)
    size = len(display(value).encode())
    assert unpack(binary, data, size) == value
    bad = bytearray(base64.b64decode(json.loads(data)))
    bad[-1] ^= 1
    damaged = json.dumps(base64.b64encode(bad).decode())
    for text, bound in ((data, size - 1), (damaged, size), ('"!"', size), (data, 0), (data, 2**62)):
        result = unpack(binary, text, bound)
        assert result[0] == "Error", result
    for form in ("(x. (y. ^2))", "(bad $unknown)"):
        result = relay_value(binary, f"(transform:pack (quote {form}))")
        assert result[0] == "Error", result
    for mode in ("--deep", "--shared"):
        # Valid native values, one too deep and one too wide when unfolded.
        wire = subprocess.check_output([qdag, mode], timeout=10)
        text = json.dumps(base64.b64encode(wire).decode())
        result = unpack(binary, text)
        assert result[0] == "Error", result
    print("PASS: Q-DAG cross-session sharing, labels, frame integrity and display limits")


def check(binary, work, qdag):
    if qdag:
        check_ports(binary, qdag)
    images = compile_all(binary, work)
    total = 0
    for page, inputs, outputs, wrong in CASES:
        plain, record, checker = (images[page, role] for role in
                                  ("compile-transform", "compile-recording", "compile-with-proofs"))
        tail = "" if wrong is None else " $out"
        job = f"(goal ({inputs}{tail}) (@ (answer{tail})))"
        record_job = f"(goal ({inputs} $p{tail}) (@ (answer $p{tail})))"
        expected = Counter(alpha(forms(f"(answer {o})")[0]) for o in outputs)
        assert Counter(map(alpha, finished(binary, plain, job))) == expected
        rows = finished(binary, record, record_job)
        assert Counter(alpha(("answer", *r[2:])) for r in rows) == expected
        head, args = inputs.split(" ", 1)
        for row in rows:
            proof = display(transported(binary, row[1]) if qdag else row[1])
            if page == "Groups" and '"A"' in args:
                # A forged record that consistently renames the entire
                # claim must still fail at the local permission check.
                forged = proof.replace('"A"', '"B"')
                assert forged != proof
                changed = args.replace('"A"', '"B"')
                assert not finished(binary, checker, f"(goal ({head} {forged} {changed}) (@ (answer)))")
                total += 1
            for output in [*outputs, *([wrong] if wrong else [])]:
                claim = f"(goal ({head} {proof} {args} {output}) (@ (answer)))"
                want = alpha(row[2:]) == alpha(tuple(forms(output)))
                assert finished(binary, checker, claim) == ([("answer",)] if want else []), claim
                total += 1
        if qdag and outputs:
            for output in [*outputs, *([wrong] if wrong else [])]:
                result = run([qdag, record, checker, record_job, f"({inputs} {output})"])
                assert result.strip() == f"checked {int(output in outputs)} of {len(rows)}", result
        for image, query in ((plain, job), (record, record_job)):
            answer, summary = execute(binary, image, query, "budget=1")
            assert not answer and ("finished", "false") in summary, summary
    print(f"PASS: {len(CASES)} searches with and without recording, {total} proof/claim pairs")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    cli.add_argument("--qdag", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as work:
        check(args.binary.resolve(), Path(work), args.qdag.resolve() if args.qdag else None)
