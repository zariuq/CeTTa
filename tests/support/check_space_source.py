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


def columns(binary, packer, work):
    """Compare complete tuples with one valuation per row, retaining copies."""
    from itertools import product

    alphabet = ("a", "aa", "b")
    base = [("m", *xs) for xs in product(alphabet, repeat=4)]
    base.extend([("m", "a", "aa", "aa"), ("m", "a", "aa", "aa", "a", "b"),
                 ("m", "m", "a", "a", "m"), ("other", "other", "z", "z", "other")])
    for width in (63, 64, 65):
        base.extend([("wide", *("a" for _ in range(width - 2)), tail) for tail in ("a", "aa")])
    patterns = [("m", *xs) for xs in product(("$x", "$y", "$z", "a"), repeat=4)]
    patterns.extend([("$z", "$z", "$y", "$y", "$z"), ("missing", "$x", "$x"),
                     ("m", "$x", "$x", "$x"), ("m", "$x", "aa", "aa", "$x")])
    for width in (63, 64, 65):
        patterns.append(("wide", "$x", *(f"$v{i}" for i in range(width - 3)), "$x"))

    def agrees(query, row):
        if len(query) != len(row):
            return False
        env = {}
        for k, s in zip(query, row):
            if (env.setdefault(k, s) if k.startswith("$") else k) != s:
                return False
        return True

    commands = work / "linked.metta"
    ask = "".join("!(let $r (collapse (match &facts (" + " ".join(query)
                  + ") yes)) (size-atom $r))\n" for query in patterns)
    total = 0
    for mode in ("sf1", "mork", "resident"):
        rows = [r for r in base if mode != "mork" or len(r) <= 63]
        if mode != "mork":
            rows += [rows[0], rows[0], rows[15]]
        if mode == "resident":
            args = []
            populate = "!(bind! &facts (new-space))\n" + "".join(
                "!(add-atom &facts (" + " ".join(r) + "))\n" for r in rows)
        else:
            image = work / ("linked." + mode)
            raw = "".join("\t".join(r) + "\n" for r in rows).encode()
            run([packer, "--mork-set", image] if mode == "mork" else
                [packer, image, "2,1", "0,1,2,3", "4,0"], data=raw)
            args = ["--space-file", "facts", image]
            populate = ""
        extra = [("m", "a", "aa", "aa", "a"), ("m", "a", "aa", "b", "a")]
        commands.write_text(populate + "!(begin-count)\n" + ask + "".join(
            "!(add-atom &facts (" + " ".join(r) + "))\n" for r in extra)
            + "!(after-add)\n" + ask)
        for lang in ("he", "petta"):
            result = run([binary, "--lang", lang, *args, commands]).decode().splitlines()
            for title, visible in (("begin-count", rows), ("after-add", rows + extra)):
                label = f"[({title})]" if lang == "he" else f"({title})"
                start = result.index(label) + 1
                for i, query in enumerate(patterns):
                    n = sum(agrees(query, row) for row in visible)
                    expect = f"[{n}]" if lang == "he" else str(n)
                    assert result[start + i] == expect, (lang, mode, title, query, result[start + i], expect)
                    total += 1
    print(f"PASS: {total} repeated-variable and independent counts match one assignment per row")


def nested_numbers(binary, work):
    """The record key is strict. The aggregate observes the dialect at every leaf."""
    facts = [("1.0", "a a"), ("1", "a a"), ("1.0", "b c"), ("-0.0", "a a"),
             ("0.0", "b c"), ("-0.0", "a a"), ("1.0", "a a"),
             ("9007199254740993", "a a"), ("9007199254740992.0", "a a")]
    # The counts are PeTTa, HE, HE with mixed numbers rounded to double.
    probes = [("1", "$x $x", (1, 3, 3)), ("1", "$x $y", (1, 4, 4)),
              ("1.0", "$x $x", (2, 3, 3)), ("1", "a a", (1, 3, 3)),
              ("0.0", "$x $x", (0, 2, 2)), ("0.0", "a a", (0, 2, 2)),
              ("-0.0", "$x $y", (2, 3, 3)),
              ("9007199254740993", "$x $x", (1, 1, 2)),
              ("9007199254740992.0", "a a", (1, 1, 2))]
    programs = work / "numbers.metta"
    ask = []
    for value, rest, _ in probes:
        matches = f"(collapse (match &facts (m (t (number {value})) {rest}) yes))"
        ask.append(f"!(let $r {matches} (size-atom $r))")
        ask.append(f"!{matches}")
    cases = 0
    for extra in (0, 1024):
        programs.write_text("!(bind! &facts (new-space))\n" + "".join(
            f"!(add-atom &facts (m (t (number {value})) {rest}))\n" for value, rest in facts)
            + "".join(f"!(add-atom &facts (other (k {i}) x x))\n" for i in range(extra))
            + "\n".join(ask * 2) + "\n")
        for lang, column in (("petta", 0), ("he", 1), ("he --profile he-dtt", 1),
                             ("he --profile he-compat", 2)):
            out = run([binary, "--lang", *lang.split(), programs]).decode().splitlines()
            start = len(out) - 2 * len(ask)
            assert start >= 0
            for i, (value, rest, counts) in enumerate(probes * 2):
                count = counts[column]
                answers = "(" + " ".join(["yes"] * count) + ")"
                expected = [str(count), answers]
                if column:
                    expected = [f"[{s}]" for s in expected]
                actual = out[start + 2*i:start + 2*i + 2]
                assert actual == expected, (lang, extra, i, value, rest, actual, expected)
                cases += 1
    print(f"PASS: {cases} nested numeric counts agree with the listed answers and dialect")


def intersections(binary, packer, work):
    """Count complete choices of physical occurrences with one assignment."""
    from itertools import product

    # These three spellings end just before, at and after a word boundary.
    a, b, c = ("segment", "segmentA", "segmentAB")
    records = [
        ("hop", a, b), ("hop", a, c), ("hop", b, b), ("hop", b, c),
        ("hop", c, a), ("hop", c, b), ("hop", a), ("hop", a, b, c),
        ("mark", b), ("mark", c), ("check", a, c, c), ("check", b, c, a),
        ("check", c, b, b), ("hop", "z" * 63, a),
    ]
    edges = [("hop", "$x", "$y"), ("hop", "$y", "$x"), ("hop", "$x", "$x"),
             ("hop", "$y", "$z"), ("hop", "$a", "$b"), ("hop", "$x", a),
             ("check", "$x", "$p", "$p"), ("mark", "$y")]
    queries = list(product(edges, repeat=2)) + [
        (edges[0], edges[3], ("hop", "$z", "$x")),       # cycle
        (edges[0], edges[3], ("hop", "$z", "$a"), ("mark", "$a")),
        (edges[0], edges[7], ("absent", "$x")),
        (("hop", "$x", "$y"), ("check", "$y", "$z", "$z"), ("mark", "$z")),
        (("hop", a, b), ("hop", c, "$b")),             # no shared key
        (("$h", "$x", "$y"), ("$h", "$y", "$x")),
    ]

    def count(query, facts, env):
        if not query:
            return 1
        total = 0
        head, *rest = query
        for fact in facts:
            if len(fact) != len(head):
                continue
            extended = env.copy()
            if all((extended.setdefault(v, field) if v.startswith("$") else v) == field
                   for v, field in zip(head, fact)):
                total += count(rest, facts, extended)
        return total

    def form(fields):
        return "(" + " ".join(fields) + ")"

    def questions(cases):
        return "".join(
            "!(let $r (collapse (match &facts (, " + " ".join(map(form, q)) +
            ") yes)) (size-atom $r))\n" for q in cases)
    erased = ("hop", b, c)
    additions = [("hop", b, a), ("hop", a, b), ("hop", c, "local"),
                 ("hop", "local", c), ("mark", "local")]
    commands = work / "intersection.metta"
    tested = 0
    for mode in ("sf", "act"):
        rows = records + ([("hop", a, b), ("mark", c)] if mode == "sf" else [])
        width = 64 if mode == "sf" else 63
        # The last requested column can be bit 63. Its value may only
        # appear in a later leg. A longer SF1 row has the same prefix.
        rows.extend(("chain", *("pad",) * (width-2), last) for last in (a, b, c))
        if mode == "sf":
            rows.append(("chain", *("pad",) * (width-2), c, a))
        long_row = ("chain", *("$p",) * (width-2), "$x")
        free_row = ("chain", *(f"$v{i}" for i in range(width-2)), "$x")
        selected = queries + [(long_row, ("mark", "$x")), (free_row, edges[0])]
        ask = questions(selected)
        commands.write_text("!(initial)\n" + ask + "!(remove-atom &facts " + form(erased) + ")\n" +
                            "!(removed)\n" + ask +
                            "".join("!(add-atom &facts " + form(row) + ")\n" for row in additions) +
                            "!(extended)\n" + ask)
        later = [x for x in rows if x != erased]
        image = work / ("intersection." + mode)
        args = [image, "0,1", "2,1"] if mode == "sf" else ["--mork-set", image]
        run([packer, *args], data="".join("\t".join(row) + "\n" for row in rows).encode())
        for lang, opts in (("petta", []), ("he", []), ("he", ["--profile", "he-compat"]),
                           ("he", ["--profile", "he-dtt"])):
            results = run([binary, "--lang", lang, *opts, "--space-file", "facts", image,
                           commands]).decode().splitlines()
            for title, current in (("initial", rows), ("removed", later), ("extended", later + additions)):
                start = results.index(f"[({title})]" if lang == "he" else f"({title})") + 1
                for i, query in enumerate(selected):
                    n = count(query, current, {})
                    answer = f"[{n}]" if lang == "he" else str(n)
                    assert results[start + i] == answer, (
                        lang, opts, mode, title, query, results[start + i], answer)
                    tested += 1
    print(f"PASS: {tested} intersections of file and workspace occurrences match simultaneous assignments")


def exercise(binary, packer, check, work):
    columns(binary, packer, work)
    intersections(binary, packer, work)
    nested_numbers(binary, work)
    def write(name, data, *order):
        path = work / name
        run([packer, path, *order], data=data)
        return path

    edge = b"edge\tx\nedge\ty\nedge\tx\n"
    image = write("sparse.sf", b"unrelated\tkey\n" * 8192 + edge, "0,1")
    linked = b"m\ta\tb\tb\ta\nm\tb\tb\tb\ta\nm\tb\ta\ta\tb\nm\tb\ta\tb\tb\nm\ta\tb\ta\nm\taa\tb\tb\ta\n"
    sf = write("columns.sf", linked + b"m\ta\tb\tb\ta\n", "0,1", "3,2")
    act = work / "columns.act"
    run([packer, "--mork-set", act], data=linked)
    sys.stdout.buffer.write(run([check, image, sf, act]))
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
