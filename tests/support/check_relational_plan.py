#!/usr/bin/env python3
"""Check indexed counts through dialect, effect and continuation boundaries."""
import argparse
import json
import re
from pathlib import Path

from check_chain_aggregation import run
from joins import Factor, declarations, occurrence_join, query


def count_expression(language, pattern, template="1"):
    items = f"(collapse (match &self {pattern} {template}))"
    return f"(let $items {items} (size-atom $items))" if language == "he" \
        else f"(size-atom {items})"


def check_named_support(binary, out):
    # The first and last counts agree. Their witnesses differ.
    example = (Path(__file__).resolve().parents[2] /
               "examples/chaining/tutorial/10-live-support.petta.metta")
    history = ["true"] * 6 + [
        "(counts 6 2)",
        "((checked alix ferry 70 on-time) (checked bo ferry 40 on-time))",
        "true", "(counts 9 3)", "true", "(counts 6 2)",
        "((checked alix ferry 70 on-time) (checked alix train 90 late))",
    ]
    # Multiplicity, aliasing in the caller, a leg supplied as data, and a
    # stored variable that can meet either of the two round objects.
    path = out / "named-petta.metta"
    path.write_text("""!(bind! &s (new-space))
!(add-atom &s (tag a red))
!(add-atom &s (tag a red))
!(add-atom &s (tag a round))
!(add-atom &s (tag b round))
!(add-atom &s (tag b heavy))
!(size-atom (collapse (match &s (, (tag $x red) (tag $y round)) 1)))
!(size-atom (collapse (match &s (, (tag $x red) (tag $x round)) 1)))
!(let $x b (size-atom (collapse (match &s (, (tag $x red) (tag $y round)) 1))))
!(let $x $y (size-atom (collapse (match &s (, (tag $x red) (tag $y round)) 1))))
!(size-atom (collapse (match &s (, (tag $x red) (tag $y round) (tag $y heavy)) 1)))
!(let $p (, (tag $a red) (tag $b round)) (size-atom (collapse (match &s (, $p (tag $j heavy)) 1))))
!(once (match &s (, (tag $x red) (tag $y round)) (picked $x $y)))
!(collapse (match &s (, (tag $x red) (tag $x round)) (evidence $x)))
!(size-atom (collapse (match &s (, (tag $x red) (tag $x round)) (superpose (a b)))))
!(size-atom (collapse (match &s (, (tag $x red) (tag $x round)) (add-atom &s (selected $x)))))
!(collapse (match &s (selected $x) $x))
!(add-atom &s (tag $z red))
!(size-atom (collapse (match &s (, (tag $x red) (tag $y round)) 1)))
!(size-atom (collapse (match &s (, (tag $x red) (tag $x round)) 1)))
""")
    expected = ["true"] * 5 + [
        "4", "2", "0", "2", "2", "4", "(picked a a)", "((evidence a) (evidence a))",
        "4", "2", "(a a)", "true", "6", "4",
    ]
    for program, lines in ((example, history), (path, expected)):
        for reference in (False, True):
            actual = run(binary, "petta", program, reference)
            assert actual.stdout.splitlines() == lines, (program, reference, actual.stdout)
    # A query supplied at entry (above) is distinct from a comma or
    # a whole pattern captured from an earlier row. Only the latter
    # can meet the stored datum, and only after its insertion.
    late = out / "late-pattern.metta"
    late.write_text("""!(bind! &s (new-space))
!(add-atom &s (p a))
!(add-atom &s (p b))
!(add-atom &s (q b))
!(add-atom &s (operator ,))
!(add-atom &s (pattern (, (p z) (q z))))
(= (probe)
   (match &s (, (operator $op) ($op (p $i) (q $j))) (hit $i $j)))
!(size-atom (collapse (match &s (, (operator $op) ($op (p $i) (q $j))) 1)))
!(collapse (probe))
!(size-atom (collapse (match &s (, (pattern $p) $p) 1)))
!(add-atom &s (, (p z) (q z)))
!(size-atom (collapse (match &s (, (operator $op) ($op (p $i) (q $j))) 1)))
!(collapse (probe))
!(size-atom (collapse (match &s (, (pattern $p) $p) 1)))
""")
    for reference in (False, True):
        actual = run(binary, "petta", late, reference)
        assert actual.stdout.splitlines() == ["true"] * 5 + [
            "0", "()", "0", "true", "1", "((hit z z))", "1",
        ], (reference, actual.stdout)
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--output-directory", type=Path, required=True)
    args = parser.parse_args()
    binary = args.binary.resolve()
    out = args.output_directory
    out.mkdir(parents=True, exist_ok=True)
    pairs = ((0, 0), (0, 1), (1, 0), (1, 1)) * 2
    factors = (Factor("r", ("x", "y"), pairs), Factor("s", ("y", "z"), pairs),
               Factor("t", ("z", "x"), pairs))
    expected_count = sum(1 for _ in occurrence_join(factors))
    assert expected_count == 64
    pattern = query(factors)
    records = []
    for language in ("he", "petta"):
        expression = count_expression(language, pattern)
        cases = {
            "root": (f"!{expression}\n", str(expected_count)),
            "field": (f"!(answer {expression})\n", f"(answer {expected_count})"),
            "caller": (f"(= (count-key $x) (answer {expression}))\n"
                       "!(count-key 0)\n!(count-key 9)\n", None),
            "binding": (f"!(let $x 0 (answer {expression}))\n", None),
            "changes": (f"!{expression}\n!(add-atom &self (r 0 0 99))\n"
                        f"!{expression}\n!(remove-atom &self (r 0 0 99))\n!{expression}\n", None),
            "open-fact": ("(r $a $b 99)\n" + f"!{expression}\n", None),
            "whole-variable-atom": ("!(add-atom &self $whole)\n" + f"!{expression}\n", None),
            "whole-variable-batch": ("!(let $atoms ($whole) (add-atoms &self $atoms))\n" +
                                     f"!{expression}\n", None),
            "whole-variable-reduct": ("!(add-reduct &self $whole)\n" + f"!{expression}\n", None),
            "numeric-equality": ("(r 0.0 0 99)\n" + f"!{expression}\n", None),
            "branching": ("(= (two-values) (superpose (1 2)))\n"
                          f"!{count_expression(language, pattern, '(two-values)')}\n", "128"),
            "effects": ("(= (observed $i) (chain (add-atom &self (seen $i)) $_ $i))\n"
                        f"!{count_expression(language, pattern, '(observed 1)')}\n", "64"),
            "witnesses": (f"!(match &self {pattern} (proof $o0 $o1 $o2))\n", None),
            "single-key-star": ("!" + count_expression(language,
                "(, (r $k $a $ra) (r $k $b $rb) (r $k $c $rc))") + "\n", "128"),
            "independent-alias": ("!" + count_expression(language,
                "(, (r $k $k $o) (s $a $b $p) (t $c $d $q))") + "\n", "256"),
            # Four diagonal r occurrences times all eight s occurrences.
            "binary-alias": ("!" + count_expression(language,
                "(, (r $k $k $o) (s $a $b $p))") + "\n", "32"),
            "covering-alias": ("!" + count_expression(language,
                "(, (r $x $x $o) (s $x $z $p) (t $z $x $q))") + "\n", "32"),
        }
        for name, (suffix, expected) in cases.items():
            path = out / f"{name}-{language}.metta"
            path.write_text(declarations(factors) + suffix)
            if language == "petta" and name in ("whole-variable-atom", "whole-variable-batch"):
                # PeTTa adds no bare variable: add-atom and add-atoms raise
                # the reference's (Error instantiation_error _) before they
                # read the space, on either path, so no count ever meets
                # such an atom.
                for reference in (False, True):
                    refused = run(binary, language, path, reference,
                                  allow_incomplete=True)
                    assert refused.returncode != 0 and refused.stdout == "" and \
                        re.search(r"\(Error instantiation_error \$\w+\)\n\Z",
                                  refused.stderr), (name, language, reference, refused)
                records.append({"case": name, "language": language, "refused": True})
                continue
            if language == "petta" and name == "whole-variable-reduct":
                # PeTTa defines add-reduct only by lib_he's equation: without
                # that library the call is data, nothing is added, and the
                # count is the root's on either path.
                for reference in (False, True):
                    data = run(binary, language, path, reference)
                    lines = data.stdout.splitlines()
                    assert len(lines) == 2 and \
                        re.fullmatch(r"\(add-reduct &self \$\w+\)", lines[0]) and \
                        lines[1] == str(expected_count), (name, language, reference, data)
                records.append({"case": name, "language": language, "data": True})
                continue
            actual = run(binary, language, path, False)
            reference = run(binary, language, path, True)
            assert actual.stdout == reference.stdout, (name, language, actual, reference)
            if expected is not None:
                text = f"[{expected}]\n" if language == "he" else f"{expected}\n"
                assert actual.stdout == text, (name, language, text, actual.stdout)
            records.append({"case": name, "language": language, "stdout": actual.stdout})
    # Binary relations, each atom once, dense enough for rows of bits: the
    # counts agree with the reference and with the graph's own.
    edges = sorted({(u, v) for u in range(8) for v in range(8)
                    if (u * 7 + v * 3) % 5 < 2})
    links = sorted({(u, v) for u in range(8) for v in range(8)
                    if (u + 2 * v) % 3 == 0})
    out_edges = {}
    for u, v in edges:
        out_edges.setdefault(u, set()).add(v)
    link_set = set(links)
    dense_cases = {
        "dense-triangle": ("(, (edge $x $y) (edge $y $z) (edge $z $x))",
                           sum(1 for x, y in edges for z in out_edges.get(y, ())
                               if (z, x) in set(edges))),
        "dense-chain": ("(, (edge $x $y) (link $y $z) (edge $z $w))",
                        sum(1 for x, y in edges for y2, z in links if y2 == y
                            for w in out_edges.get(z, ()))),
        "dense-fixed": ("(, (edge 1 $y) (link $y $z) (edge $z $z))",
                        sum(1 for y in out_edges.get(1, ()) for y2, z in links
                            if y2 == y and (z, z) in set(edges))),
    }
    graph = "".join(f"(edge {u} {v})\n" for u, v in edges) + \
        "".join(f"(link {u} {v})\n" for u, v in links)
    for language in ("he", "petta"):
        for name, (pattern, expected) in dense_cases.items():
            path = out / f"{name}-{language}.metta"
            path.write_text(graph + f"!{count_expression(language, pattern)}\n")
            actual = run(binary, language, path, False)
            reference = run(binary, language, path, True)
            text = f"[{expected}]\n" if language == "he" else f"{expected}\n"
            assert actual.stdout == reference.stdout == text, (
                name, language, text, actual.stdout, reference.stdout)
            records.append({"case": name, "language": language, "stdout": actual.stdout})
    named = check_named_support(binary, out)
    records.extend({"case": case} for case in ("live-support", "named-multiplicity", "late-pattern"))
    for purse_path in (out / "field-petta.metta", named):
        for options, settings in [(("--fuel", str(fuel)), None) for fuel in (16, 64, 512)] + [
                ((), {"CETTA_PETTA_MACHINE_TRANSITION_LIMIT": str(limit)}) for limit in (16, 64)]:
            actual = run(binary, "petta", purse_path, False,
                         options=options, settings=settings, allow_incomplete=True)
            reference = run(binary, "petta", purse_path, True,
                            options=options, settings=settings, allow_incomplete=True)
            assert (actual.returncode, actual.stdout) == (reference.returncode, reference.stdout), (
                options, settings, actual, reference)
            records.append({"case": "finite-purse", "file": purse_path.name,
                            "options": options, "settings": settings})
    (out / "results.json").write_text(json.dumps(records, indent=2) + "\n")
    print(f"PASS: {len(records)} relational dialect, continuation and validity controls")


if __name__ == "__main__":
    main()
