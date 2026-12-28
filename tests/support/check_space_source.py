"""An immutable run and a mutable suffix must answer as one occurrence store."""
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile


def run(args, *, data=None, env=None, ok=True):
    p = subprocess.run(args, input=data, capture_output=True, env=env, timeout=90)
    if (p.returncode == 0) != ok or p.returncode < 0:
        raise AssertionError((p.args, p.returncode, p.stdout[-500:], p.stderr[-500:]))
    return p.stdout


def exercise(binary, packer, check, work):
    def write(name, data, *order):
        path = work / name
        run([packer, path, *order], data=data)
        return path

    edge = b"edge\tx\nedge\ty\nedge\tx\n"
    image = write("sparse.sf", b"unrelated\tkey\n" * 8192 + edge, "0,1")
    sys.stdout.buffer.write(run([check, image]))
    bad = work / "truncated.sf"
    bad.write_bytes(image.read_bytes()[:-1])
    run([packer, bad, "1,1"], data=edge, ok=False)
    for path in (bad, write("equation.sf", b"=\tf\tx\n"), write("type.sf", b":\tf\tNat\n")):
        out = run([binary, "--lang", "petta", "--space-file", "facts", path,
                   "-e", "!(unreachable)"], ok=False)
        assert not out
    for extra in [["--space-file", "facts", image], ["--space-file", "self", image]]:
        run([binary, "--lang", "he", "--space-file", "facts", image,
             *extra, "-e", "!(unreachable)"], ok=False)
    source = b"""!(import! &self (library lib_transform))
!(bind! &dst (new-space))
"""
    rows = [("edge", "x"), ("next", "x", "red"), ("edge", "y"), ("next", "y", "blue"),
            ("edge", "x"), ("pick", "x", "x"), ("pick", "x", "y"), ("pair", "x", "y")]
    raw = b"".join(("\t".join(row) + "\n").encode() for row in rows)
    program = work / "query.metta"
    manual = work / "resident.metta"
    actions = b"""!(rows (collapse (get-atoms &facts)))
!(picked (collapse (match &facts (pick $z $z) $z)))
!(edges (collapse (match &facts (edge $x) $x)))
!(joined (collapse (match &facts (, (edge $x) (next $x $y)) (pair $x $y))))
!(selection (collapse (transform &facts (, (read (edge $x)) (read (next $x $y))) (out $x $y))))
!(take-one (collapse (transform &facts (once (take (edge x))) (got x) &dst)))
!(after (collapse (match &facts (edge $x) $x)))
!(other (collapse (get-atoms &dst)))
!(add-atom &facts (edge z))
!(replace (collapse (transform &facts (once (take (edge x))) (edge x) &facts)))
!(local (collapse (match &facts (edge $x) $x)))
!(remove-atom &facts (edge x))
!(none-left (collapse (match &facts (edge x) yes)))
!(add-atom &facts (edge x))
!(remaining (collapse (match &facts (edge $x) $x)))
!(final (collapse (get-atoms &facts)))
"""
    program.write_bytes(source + actions)
    populate = b"!(bind! &facts (new-space))\n" + b"".join(
        ("!(add-atom &facts (" + " ".join(row) + "))\n").encode() for row in rows)
    manual.write_bytes(source + populate + actions)
    ordered = work / "ordered.metta"
    ordered.write_bytes(manual.read_bytes().replace(b"&facts (new-space)", b"&facts (new-space queue)"))
    facts = [write("head.sf", raw), write("two.sf", raw, "0,1", "2,1"),
             write("other.sf", raw, "2", "1,2,0"), write("no-head.sf", raw, "5")]
    before = [f.read_bytes() for f in facts]
    empty = write("empty.sf", b"")
    symbols = write("symbols.sf", b"sym\t1\nsym\t$x\nsym\t=\nsym\t:\nsym\t(a)\n")
    # The resident atom bag may enumerate a join by its other leg and
    # compact an erasure by moving its last element. Compare those three
    # bags by multiplicity. For the file require the precise FIFO traces
    # of a resident queue, including the order left by every erasure.
    def bags(observation):
        return re.sub(rb"\((joined|selection|final) \(((?:\([^()]*\) *)+)\)\)",
                      lambda m: m[1] + b":" + b" ".join(sorted(re.findall(rb"\([^()]*\)", m[2]))),
                      observation)

    tested = 0
    for lang in ["petta", "he"]:
        lanes = ["stable", "extended"] if lang == "petta" else ["he", "he-dtt", "he-compat", "extended"]
        for lane in lanes:
            cmd = [binary, "--lang", lang]
            if lane != "stable":
                cmd.extend(["--profile", lane])
            for checked in [False, True]:
                env = dict(os.environ, CETTA_CHECK="transform.tcalc=" + ("checked" if checked else "fast"),
                           CETTA_GC="1", CETTA_GC_BUDGET_MB="1")
                expected = run([*cmd, manual], env=env)
                expected = expected[expected.index(b"(rows "):]
                assert b"(picked (x))" in expected and b"(other ((got x)))" in expected, expected
                reference = run([binary, "--lang", lang, "--profile", "extended", ordered], env=env)
                reference = reference[reference.index(b"(rows "):]
                assert bags(reference) == bags(expected), (cmd, expected, reference)
                for path in facts:
                    result = run([*cmd, "--space-file", "facts", path, program], env=env)
                    result = result[result.index(b"(rows "):]
                    assert reference == result, (lang, lane, checked, path.name, reference, result)
                    tested += 1
            mixed = run([*cmd, "--space-file", "facts", symbols, "--space-file", "fresh", empty,
                         "-e", """!(mixed (collapse (match &facts (sym 1) numeric))
                              (collapse (match &facts (sym "1") string))
                              (collapse (match &facts (sym (a)) nested))
                              (collapse (get-atoms &fresh)))"""])
            assert b"(mixed () () () ())" in mixed, (cmd, mixed)
    assert before == [f.read_bytes() for f in facts]
    print(f"PASS: {tested} mapped and resident queries agree on joins, multiplicity, edits and transfer")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        exercise(*(Path(a).resolve() for a in sys.argv[1:]), Path(work))
