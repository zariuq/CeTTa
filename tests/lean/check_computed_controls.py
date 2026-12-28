#!/usr/bin/env python3
"""Exercise the computed modular Lean checker on transferred declaration, axiom,
name, quotient, literal, pair, nested-inductive and telescope controls."""

import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile

from lean_test_support import ROOT, Reader, command, enforce_policy, require


def controls(reader, example):
    source = example.read_bytes()
    lines = source.splitlines(keepends=True)
    require(len(lines) == 26 and b'"thm"' in lines[11], example)
    base = reader.read(source)
    require(base.status == "accepted" and base.declarations == 2
            and base.asked == 2 and not base.axioms and not base.aside, base)
    first = b"".join(lines[:12])
    prefix = reader.read(first)
    require(prefix.status == "accepted" and prefix.declarations == 1
            and prefix.asked == 1 and not prefix.axioms, prefix)
    utf8 = reader.read(source.replace(b'"p"', '"π"'.encode()))
    require(utf8.status == "accepted" and utf8.declarations == 2 and utf8.asked == 2, utf8)

    for label, payload, reason, decls, stop_line in [
        ("duplicate-declaration", first + lines[11], "Twice", 1, 13),
        ("duplicate-name-id", first + b'{"in":4,"str":{"pre":0,"str":"pImpliesP"}}\n'
         + lines[11].replace(b'[1]', b'[4]').replace(b'"name":1', b'"name":4'), "Twice", 1, 14),
        ("duplicate-json-key", first.replace(b'"value":6', b'"value":6,"value":6'), "Form", 0, 12),
        ("unbound-bvar-value", first.replace(b'"value":6', b'"value":1'), "NotClosed", 0, 12),
        ("capture-wrong-bvar", first.replace(b'"body":1,"name":3', b'"body":2,"name":3'),
         "NotAdmitted", 0, 12),
    ]:
        bad = reader.read(payload)
        require((bad.status, bad.reason, bad.declarations, bad.line)
                == ("refused", reason, decls, stop_line), (label, bad))

    # A truncated JSON line without a full object ends with exit 3 and Unread (Unfinished LINE).
    trunc = reader.work / "truncated.ndjson"
    trunc.write_bytes(first + b'{"thm":')
    try:
        p = subprocess.run(command(reader.binary, reader.program, trunc, 10**12, reader.reader),
                           cwd=ROOT, capture_output=True, timeout=60)
        require(p.returncode == 3 and b"(Unread " in p.stdout and b"(Unfinished 13)" in p.stdout,
                (p.returncode, p.stdout, p.stderr))
    finally:
        trunc.unlink(missing_ok=True)

    # Budget cut never fabricates a refusal.
    cut = reader.read(source, work=10)
    require(cut.status == "undecided" and cut.reason == "Limit" and cut.declarations == 0, cut)

    # Removing an inference from the compiled definition causes the dependent declaration to fail.
    for infer_name, decls, stop_line in [
        ("TypeOfLambda", 0, 12),
        ("TypeOfConstant", 1, 26),
        ("Theorem", 0, 12),
    ]:
        omitted = reader.omit(f"(infer {infer_name} ", label=f"omit-{infer_name}")
        bad = reader.read(source, program=omitted)
        require((bad.status, bad.reason, bad.declarations, bad.line)
                == ("refused", "NotAdmitted", decls, stop_line), (infer_name, bad))

    # Open axiom introduction reports the assumed name explicitly; strict client policies reject it.
    axiom = b"".join(lines[:4]) + b'{"axiom":{"name":1,"type":0,"isUnsafe":false,"levelParams":[]}}\n'
    ax_obs = reader.read(axiom)
    require(ax_obs.status == "accepted" and ax_obs.declarations == 1
            and ax_obs.axioms == ('"pImpliesP"',), ax_obs)
    require(enforce_policy(base, "sealed") == (True, "accepted"), base)
    require(enforce_policy(ax_obs, "open") == (True, "accepted"), ax_obs)
    require(not enforce_policy(ax_obs, "sealed")[0], ax_obs)
    require(not enforce_policy(ax_obs, "standard")[0], ax_obs)

    # Keys can be introduced sparsely and out of numerical order; holes, forward refs and duplicates fail.
    sparse = (lines[0] + b'{"in":2000000000,"str":{"pre":0,"str":"A"}}\n'
              b'{"il":2,"succ":0}\n{"il":1,"succ":2}\n{"ie":17,"sort":1}\n'
              b'{"axiom":{"name":2000000000,"type":17,"isUnsafe":false,"levelParams":[]}}\n')
    sp_obs = reader.read(sparse)
    require(sp_obs.status == "accepted" and sp_obs.declarations == 1
            and sp_obs.axioms == ('"A"',), sp_obs)
    require(enforce_policy(sp_obs, "open")[0]
            and not enforce_policy(sp_obs, "standard")[0]
            and not enforce_policy(sp_obs, "sealed")[0], sp_obs)
    for label, payload, reason, stop_line in [
        ("sparse-forward", sparse.replace(b'"succ":0', b'"succ":1'), "Form", 3),
        ("sparse-duplicate", sparse.replace(b'"il":1', b'"il":2'), "Number", 4),
        ("sparse-hole", sparse.replace(b'"type":17', b'"type":16'), "Form", 6),
    ]:
        bad = reader.read(payload)
        require((bad.status, bad.reason, bad.line) == ("refused", reason, stop_line), (label, bad))

    file_chunk_and_early_failure_controls(reader, source, lines)

    require(reader.read(source) == base, "fresh history")
    print("Modular declaration, omission, budget, client-policy, chunk and sparse-key controls passed.", flush=True)


def file_chunk_and_early_failure_controls(reader, source, lines):
    """Exercise 16 KiB file-chunk boundaries, UTF-8 splits, no-newline EOF and early failure."""
    # Complete file without trailing newline is accepted.
    no_nl = reader.read(source.rstrip(b"\n"))
    require(no_nl.status == "accepted" and no_nl.declarations == 2 and no_nl.asked == 2, no_nl)

    # Pad line 1 so line breaks fall before, on, and after checker:whole-lines's 16384-byte chunk edge,
    # plus a >36 KiB single line spanning three chunks.
    header = lines[0].rstrip(b"\n")
    rest = b"".join(lines[1:])
    for target in (16383, 16384, 16385, 36000):
        pad = b" " * max(0, target - len(header) - 1)
        obs = reader.read(header + pad + b"\n" + rest)
        require(obs.status == "accepted" and obs.declarations == 2 and obs.asked == 2,
                (target, obs))

    # Multi-byte UTF-8 characters straddling byte 16384 inside a JSON string name.
    line0_len = len(lines[0])
    for glyph in ("π", "😀"):
        enc = glyph.encode("utf-8")
        prefix_bytes = b'{"in":1,"str":{"pre":0,"str":"'
        suffix_bytes = b'"}}\n'
        # Place the multi-byte glyph so it starts at byte 16383 (straddling 16384).
        pad_len = 16383 - line0_len - len(prefix_bytes)
        require(pad_len > 0, pad_len)
        padded_line1 = prefix_bytes + (b"a" * pad_len) + enc + suffix_bytes
        obs = reader.read(lines[0] + padded_line1 + b"".join(lines[2:]))
        require(obs.status == "accepted" and obs.declarations == 2 and obs.asked == 2,
                (glyph, obs))

    # Early failure in a file: malformed line 13 after declaration 1 stops immediately without
    # failing on a >40 KiB corrupt multi-chunk tail (invalid UTF-8 + broken JSON).
    first = b"".join(lines[:12])
    corrupt_tail = (b'{"broken":' + b"\xff\xfe" + (b"x" * 20000) + b"\n") * 2 + b'{"unclosed":'
    early = reader.read(first + b'{"ie":7,"app":{"fn":999,"arg":2}}\n' + corrupt_tail)
    require((early.status, early.reason, early.declarations, early.line, early.asked)
            == ("refused", "Form", 1, 13, 1), early)


def axiom_controls(reader):
    from check_kernel import forged_axioms

    data = ROOT / "tests/lean/metta_kernel/data"
    for filename, expected_axioms in [
        ("propext", ('"propext"',)),
        ("choice", ('"Classical.choice"',)),
        ("axioms", ('"propext"', '"Classical.choice"', '"Quot.sound"')),
    ]:
        valid = reader.check_file(data / (filename + ".ndjson"))
        require(valid.status == "accepted" and valid.axioms == expected_axioms, (filename, valid))
        require(enforce_policy(valid, "standard") == (True, "accepted"), (filename, valid))
        require(not enforce_policy(valid, "sealed")[0], (filename, valid))

    for name, body in forged_axioms():
        obs = reader.read(body)
        if name == "axiom other":
            require(obs.status == "accepted" and obs.declarations == 1
                    and obs.axioms == ('"other"',), (name, obs))
            require(enforce_policy(obs, "open")[0]
                    and not enforce_policy(obs, "standard")[0]
                    and not enforce_policy(obs, "sealed")[0], (name, obs))
        else:
            require(obs.status == "refused" and obs.reason == "NotAdmitted"
                    and obs.declarations == 0, (name, obs))
    print("Standard axiom signatures, forged-axiom refusals and client policies checked.", flush=True)


def name_controls(reader):
    from check_kernel import PRINTED, anonymous_cases, assumptions, level_lists, name_cases

    safe_cases = [
        *name_cases([(('b',), ()), (('a',), ('a\0b',)), ((5,), (2**64 + 5,)), ((2**63 - 1,), (2**63,))]),
        *anonymous_cases(),
    ]
    for label, data, good in safe_cases:
        obs = reader.read(data)
        expected = "accepted" if good else "refused"
        require(obs.status == expected, (label, expected, obs))

    aside_count = 0
    for label, data, verdict, _, _ in level_lists():
        obs = reader.read(data)
        if label.startswith(("unsafe ", "partial ")):
            # Modular lean_statements quarantines unsafe/partial declarations in aside without asking them;
            # strict client policies refuse non-empty aside.
            require(obs.status == "accepted" and obs.asked == 0 and bool(obs.aside), (label, obs))
            require(not enforce_policy(obs, "sealed")[0]
                    and not enforce_policy(obs, "standard")[0]
                    and not enforce_policy(obs, "open")[0], (label, obs))
            aside_count += 1
        else:
            expected = "accepted" if verdict == "accepted" else "refused"
            require(obs.status == expected, (label, expected, obs))

    ax = reader.read(assumptions(PRINTED))
    require(ax.status == "accepted" and len(ax.axioms) == len(PRINTED), (len(ax.axioms), len(PRINTED)))
    print(f"Names of every kind checked ({len(safe_cases)} name/anon, {aside_count} aside, "
          f"{len(PRINTED)} printed axioms).", flush=True)


def generic_pair_controls(reader):
    import inductive_blocks as b
    from check_kernel import declared_records

    for data in (False, True):
        doc = b.Library().need("Bool", "Eq")
        doc.family("Point", b.TYPE, [("mk", [b.BOOL] if data else [])])
        ty = b.const("Point")
        for i in range(4):
            name = "Pair" + str(i)
            doc.family(name, b.TYPE, [("mk", [ty, ty])])
            ty = b.const(name)
        eq, refl = b.const("Eq", b.ONE), b.const("Eq.refl", b.ONE)
        doc.theorem("equal", b.every(ty, ty, body=lambda x, y: b.call(eq, ty, x, y)),
                    b.fun(ty, ty, body=lambda x, _: b.call(refl, ty, x)))
        export = declared_records(doc)
        answer = reader.read(export)
        if data:
            require(answer.status == "refused" and answer.reason == "NotAdmitted"
                    and answer.line == len(export.splitlines()), answer)
        else:
            require(answer.status == "accepted" and answer.declarations == 8, answer)
            omitted = reader.omit("(infer AtUnits ", label="omit-AtUnits")
            without = reader.read(export, program=omitted)
            require(without.status == "refused" and without.reason == "NotAdmitted"
                    and without.declarations == 7 and without.line == len(export.splitlines()),
                    ("missing AtUnits inference", without))
    print("Repeated projections, data field refusal and missing AtUnits inference checked.", flush=True)


QUOTIENT_EXPECTED = {
    "quot-bad-type": ("refused", "NotAdmitted", 2, 70),
    "quot-bad-type-prefix": ("refused", "NotAdmitted", 2, 70),
    "quot-good-single-near-miss": ("accepted", "", 4, None),
    "quot-partial-implicit-mk": ("accepted", "", 3, None),
    "quot-implicit-then-valid-ctor": ("accepted", "", 4, None),
    "quot-implicit-then-forged-ctor": ("refused", "NotAdmitted", 3, 76),
    "quot-full-four": ("accepted", "", 6, None),
    "quot-reordered-ctor-first": ("accepted", "", 6, None),
    "quot-partial-missing-ctor": ("accepted", "", 5, None),
    "quot-forged-ctor-type": ("refused", "NotAdmitted", 2, 73),
    "quot-forged-lift-levels": ("refused", "Levels", 3, 100),
    "quot-forged-ind-type": ("refused", "NotAdmitted", 4, 121),
    "quot-forged-type-levels": ("refused", "Levels", 1, 65),
    "quot-unbound-level-param": ("refused", "Levels", 1, 65),
    "quot-wrong-name": ("refused", "NoName", 2, 70),
    "quot-unknown-kind": ("refused", "Form", 1, 65),
    "quot-duplicate-type": ("refused", "Declared", 2, 66),
    "quot-duplicate-ctor": ("refused", "Declared", 3, 74),
    "quot-missing-eq": ("refused", "NoName", 0, 5),
    "quot-reserved-name-axiom": ("refused", "Reserved", 1, 65),
    "quot-bogus-eq-axiom": ("refused", "Form", 1, 7),
}


def quotient_controls(reader, timeout, work):
    import quotient_controls as qc

    seen = 0
    for label, lines, old_status, _old_reason, _old_decls, _old_line, _ in qc._cases():
        require(label in QUOTIENT_EXPECTED, f"unexpected quotient case {label}")
        expected = QUOTIENT_EXPECTED[label]
        obs = reader.read(qc._encode(lines), timeout=timeout, work=work)
        require((obs.status == "accepted") == (old_status == "accepted"), (label, obs, old_status))
        require((obs.status, obs.reason, obs.declarations, obs.line) == expected,
                (label, obs, expected))
        seen += 1
    require(seen == len(QUOTIENT_EXPECTED), (seen, len(QUOTIENT_EXPECTED)))
    print(f"All {seen} quotient admission, partial-export and forgery controls passed.", flush=True)


def literal_controls(reader, timeout, work):
    import literal_operations as lo

    data = lo.twice(131)
    obs = reader.read(data, timeout=timeout, work=work)
    require(obs.status == "accepted" and obs.declarations == 5, obs)
    for infer_name in ("GivesSum", "Addition"):
        omitted = reader.omit(f"(infer {infer_name} ", label=f"omit-{infer_name}")
        without = reader.read(data, program=omitted, timeout=timeout, work=500_000)
        require(without.status == "undecided" and without.reason == "Limit"
                and without.declarations == 3, (infer_name, without))

    sym = reader.read(lo.unrelated_literal(), timeout=timeout, work=work)
    require(sym.status == "accepted" and sym.declarations == 3, sym)

    fp_ok = reader.read(lo.first_projection(1), timeout=timeout, work=work)
    require(fp_ok.status == "accepted" and fp_ok.declarations == 4, fp_ok)
    fp_bad = reader.read(lo.first_projection(2), timeout=timeout, work=work)
    require(fp_bad.status == "refused" and fp_bad.reason == "Disproved"
            and fp_bad.declarations == 3, fp_bad)

    for text, codes, second, good in [
        ("", [], None, True),
        ("é€😀", [233, 8364, 128512], None, True),
        ("é", [195, 169], None, False),
        ("a\0b", [97, 0, 98], None, True),
        ("a\0b", [], "a\0c", False),
    ]:
        ans = reader.read(lo.string_case(text, codes, second), timeout=timeout, work=work)
        if good:
            require(ans.status == "accepted" and ans.declarations == 10, (text, ans))
        else:
            require(ans.status == "refused" and ans.reason == "NotAdmitted"
                    and ans.declarations == 9, (text, ans))
    print("Literal families, omitted addition inferences, wrong projection and Unicode controls passed.",
          flush=True)


NESTED_REFUSALS = {
    "extra motive": ("Motives", 3),
    "incorrect copy count": ("Nested", 3),
    "missing recursor": ("Undeclared", 3),
    "incorrect field count": ("Rules", 3),
    "unlisted constructor": ("NotListed", 3),
    "tail instead of first": ("NotAdmitted", 5),
    "local in a container parameter": ("Fields", 2),
    "nonuniform application": ("OtherParameters", 2),
}


def nested_controls(reader, project, timeout, work):
    import nested_inductives as ni

    tools = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=project,
                                         text=True).strip()) / "bin"

    def encode(rows):
        return b"".join(json.dumps(r, separators=(",", ":")).encode() + b"\n" for r in rows)

    for label, rows in ni.examples(project, reader.work / "nested", tools):
        obs = reader.read(encode(rows), timeout=timeout, work=work)
        require(obs.status == "accepted", (label, obs))
        if label == "Rose":
            for clabel, crows, _old in ni.rose_controls(rows):
                reason, decls = NESTED_REFUSALS[clabel]
                bad = reader.read(encode(crows), timeout=timeout, work=work)
                require(bad.status == "refused" and bad.reason == reason
                        and bad.declarations == decls, (clabel, bad))
        if label == "Mutual":
            perm = reader.read(encode(ni.permuted(rows)), timeout=timeout, work=work)
            require(perm.status == "accepted" and perm.declarations == obs.declarations, perm)
        if label == "Uniform":
            for clabel, crows, _old in ni.scope_controls(rows):
                reason, decls = NESTED_REFUSALS[clabel]
                bad = reader.read(encode(crows), timeout=timeout, work=work)
                require(bad.status == "refused" and bad.reason == reason
                        and bad.declarations == decls, (clabel, bad))
    print("Nested inductive families, permuted blocks and refusal controls passed.", flush=True)


TELESCOPE_EXPECTED = {
    ("readLabel", "optional field"): ("accepted", "", 5),
    ("readLabel", "ill-typed default"): ("refused", "NotAdmitted", 3),
    ("readLabel", "annotation in minor alone"): ("refused", "RecursorAnnotation", 3),
    ("readLabel", "annotation in rule alone"): ("refused", "RecursorAnnotation", 3),
    ("readLabel", "unconsumed annotation"): ("refused", "RecursorAnnotation", 3),
    ("readLabel", "wrong bit"): ("refused", "Disproved", 4),
    ("readSelected", "parameter and index"): ("accepted", "", 6),
    ("readBranch", "recursive binder"): ("accepted", "", 5),
    ("readFamily", "computed sort"): ("accepted", "", 5),
    ("readFamily", "unapplied family"): ("refused", "TooFewParameters", 3),
    ("readFamily", "computed non-sort"): ("refused", "HiddenUniverse", 3),
    ("signal", "shared opaque metadata"): ("accepted", "", 2),
    ("signal", "unresolved helper name"): ("refused", "Form", 1),
    ("signal", "ill-typed opaque"): ("refused", "NotAdmitted", 1),
}


def version_controls(reader, timeout, work):
    """Check nested-recursor and byte/string-eta version cases (incl. version/67 and version/72)."""
    from check_kernel import version_cases

    cases = list(version_cases(derivable=True))
    for idx in range(64, 76):
        name, data, valid = cases[idx]
        obs = reader.read(data, timeout=timeout, work=work)
        if valid:
            require(obs.status == "accepted", (idx, name, obs))
        elif idx in (67, 72):
            # The type mismatch must be witnessed at the affected declaration.
            require((obs.status, obs.reason, obs.declarations)
                    == ("refused", "TypeMismatch", {67: 5, 72: 13}[idx]), (idx, name, obs))
        else:
            require(obs.status == "refused", (idx, name, obs))
    print("Version nested-recursor and byte/string-eta controls (64..75, incl. 67 and 72) passed.",
          flush=True)


def telescope_controls(reader, project, timeout, work):
    import inductive_telescope_controls as itc

    tools = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=project,
                                         text=True).strip()) / "bin"

    def encode(rows):
        return b"".join(json.dumps(r, separators=(",", ":")).encode() + b"\n" for r in rows)

    seen = 0
    for root, rows in itc.exports(project, reader.work / "telescopes", tools):
        if root == "readLabel":
            # Separate recursor metadata checks from definitional equality on readLabel.
            for label, mutate, expected_reason in [
                ("extra-minor", lambda rec: rec.__setitem__("numMinors", rec["numMinors"] + 1), "Minors"),
                ("extra-motive", lambda rec: rec.__setitem__("numMotives", rec["numMotives"] + 1), "Motives"),
                ("extra-index", lambda rec: rec.__setitem__("numIndices", rec["numIndices"] + 1), "Indices"),
                ("extra-param", lambda rec: rec.__setitem__("numParams", rec["numParams"] + 1), "Parameters"),
                ("wrong-all", lambda rec: rec.__setitem__("all", []), "All"),
                ("wrong-k", lambda rec: rec.__setitem__("k", True), "NotAdmitted"),
                ("wrong-nfields", lambda rec: rec["rules"][0].__setitem__("nfields", rec["rules"][0]["nfields"] + 1), "Rules"),
            ]:
                mut = deepcopy(rows)
                block = next(r["inductive"] for r in reversed(mut) if "inductive" in r)
                mutate(block["recs"][0])
                obs = reader.read(encode(mut), timeout=timeout, work=work)
                require((obs.status, obs.reason, obs.declarations)
                        == ("refused", expected_reason, 3), (label, obs))

            # Non-defeq domain mutation (Prop instead of Bool) with intact metadata is refused by logic.
            mut = deepcopy(rows)
            block = next(r["inductive"] for r in reversed(mut) if "inductive" in r)
            expr = {r["ie"]: r for r in mut if "ie" in r}
            rec = block["recs"][0]
            prop_id = next(r["ie"] for r in mut if r.get("sort") == 0)
            minor = expr[expr[rec["type"]]["forallE"]["body"]]["forallE"]["type"]
            field = expr[minor]["forallE"]
            rhs = expr[rec["rules"][0]["rhs"]]["lam"]
            minor_rhs = expr[rhs["body"]]["lam"]
            bit = expr[minor_rhs["body"]]["lam"]
            field["type"] = bit["type"] = prop_id
            obs = reader.read(encode(mut), timeout=timeout, work=work)
            require((obs.status, obs.reason, obs.declarations)
                    == ("refused", "NotAdmitted", 3), ("non-defeq-minor-domain", obs))

        for clabel, cdata, _old in itc.cases(root, rows):
            expected = TELESCOPE_EXPECTED[root, clabel]
            obs = reader.read(cdata, timeout=timeout, work=work)
            require((obs.status, obs.reason, obs.declarations) == expected,
                    ((root, clabel), obs, expected))
            seen += 1
    require(seen == len(TELESCOPE_EXPECTED), (seen, len(TELESCOPE_EXPECTED)))
    print(f"All {seen} inductive-telescope controls (+ 6 metadata, 1 k-flag, and 1 non-defeq control) passed.",
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("mettapedia", type=Path)
    parser.add_argument("--program", type=Path, help="precompiled lean.tcalc")
    parser.add_argument("--quotients", action="store_true")
    parser.add_argument("--literals", action="store_true")
    parser.add_argument("--nested", action="store_true")
    parser.add_argument("--telescopes", action="store_true")
    parser.add_argument("--work", type=int, default=10**12)
    parser.add_argument("--timeout", type=float, default=120.0)
    args = parser.parse_args()

    binary = args.binary.resolve(strict=True)
    mettapedia = args.mettapedia.resolve(strict=True)
    project = mettapedia / "lean/mettapedia"
    example = mettapedia / "metta/mm0/lean/arena/013_thmProof.ndjson"

    with tempfile.TemporaryDirectory(prefix="lean-computed-controls-") as td:
        reader = Reader(binary, Path(td), program=args.program, reader="json")
        if args.nested or args.telescopes:
            if args.nested:
                nested_controls(reader, project, args.timeout, args.work)
            if args.telescopes:
                telescope_controls(reader, project, args.timeout, args.work)
            return
        controls(reader, example)
        axiom_controls(reader)
        name_controls(reader)
        generic_pair_controls(reader)
        version_controls(reader, args.timeout, args.work)
        if args.quotients:
            quotient_controls(reader, args.timeout, args.work)
        if args.literals:
            literal_controls(reader, args.timeout, args.work)


if __name__ == "__main__":
    main()
