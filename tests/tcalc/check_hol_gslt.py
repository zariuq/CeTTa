#!/usr/bin/env python3
"""Replay a HOL Light proof in the authored kernel and return it through HOLR."""

import argparse
import json
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

from guest_derivations import compile_source, computed, execute, forms, observe, premise_inputs, render


def hl(tag, *args):
    return ("hl:" + tag, *args)


def sequence(kind, items):
    rest = hl(kind + "nil")
    for item in reversed(items):
        rest = hl(kind + "cons", item, rest)
    return rest


def octets(name):
    return sequence("n", [hl("byte", hl(f"x{b >> 4:x}"), hl(f"x{b & 15:x}")) for b in name.encode("latin-1")])


def ty(t):
    if t[0] == "var":
        return hl("Tyvar", octets(t[1]))
    if t[0] == "op":
        return hl("Tyapp", octets(t[1]), sequence("ty", list(map(ty, t[2]))))
    raise ValueError(t)


def term(t):
    if t[0] in ("var", "const"):
        return hl(t[0].capitalize(), octets(t[1]), ty(t[2]))
    if t[0] in ("app", "abs"):
        return hl("Comb" if t[0] == "app" else "Abs", term(t[1]), term(t[2]))
    raise ValueError(t)


def request(rule, args, previous):
    if rule in ("REFL", "BETA", "ASSUME"):
        return hl(rule, term(args[0])), ()
    if rule in ("TRANS", "MK_COMB", "EQ_MP", "DEDUCT_ANTISYM_RULE"):
        return hl(rule, previous[args[0]], previous[args[1]]), tuple(args)
    if rule == "ABS":
        return hl(rule, term(args[1]), previous[args[0]]), (args[0],)
    if rule in ("INST", "INST_TYPE"):
        prefix, read = ("tmp-", term) if rule == "INST" else ("typ-", ty)
        tail = hl(prefix + "nil")
        for value, key in reversed(args[1]):
            tail = hl(prefix + "cons", read(value), read(key), tail)
        return hl(rule, tail, previous[args[0]]), (args[0],)
    raise ValueError(f"unsupported primitive {rule}")


def elements(xs, tag):
    while xs[0] == "hl:" + tag + "cons":
        yield xs[1:-1]
        xs = xs[-1]
    if xs != hl(tag + "nil"):
        raise ValueError(xs)


def identifier(name):
    return bytes(16 * int(b[1][0][-1], 16) + int(b[2][0][-1], 16) for (b,) in elements(name, "n")).decode(
        "latin-1"
    )


def emit(stream, code, claim, parents, *, existing=None):
    """Use only the checked constructor objects and their original citation order."""

    def typ(t):
        if t[0] == "hl:Tyvar":
            return stream.tyvar(identifier(t[1]))
        assert t[0] == "hl:Tyapp"
        return stream.tyapp(identifier(t[1]), *[typ(x) for (x,) in elements(t[2], "ty")])

    def tm(t):
        if t[0] in ("hl:Var", "hl:Const"):
            fn = stream.var if t[0] == "hl:Var" else stream.const
            return fn(identifier(t[1]), typ(t[2]))
        fn = {"hl:Comb": stream.comb, "hl:Abs": stream.abs}[t[0]]
        return fn(tm(t[1]), tm(t[2]))

    rule = code[0][3:] if code else None
    if existing is not None:
        result = existing
    elif rule in ("REFL", "BETA", "ASSUME"):
        result = {"REFL": stream.refl, "BETA": stream.beta, "ASSUME": stream.assume}[rule](tm(code[1]))
    elif rule in ("TRANS", "MK_COMB", "EQ_MP", "DEDUCT_ANTISYM_RULE"):
        result = {
            "TRANS": stream.trans,
            "MK_COMB": stream.mk_comb,
            "EQ_MP": stream.eq_mp,
            "DEDUCT_ANTISYM_RULE": stream.deduct,
        }[rule](*parents)
    elif rule == "ABS":
        result = stream.abs_rule(tm(code[1]), parents[0])
    else:
        conv, prefix, fn = (
            (typ, "typ-", stream.inst_type) if rule == "INST_TYPE" else (tm, "tmp-", stream.inst)
        )
        result = fn([(conv(v), conv(k)) for v, k in elements(code[1], prefix)], parents[0])
    assert claim[0] == "hl:Sequent"
    stream.expect(result, [tm(h) for (h,) in elements(claim[1], "tm")], tm(claim[2]))
    stream.expect_axioms(result, [])
    return result


def natural(n):
    value = hl("nz")
    for bit in bin(n)[2:] if n else ():
        value = hl("nb" + bit, value)
    return value


def decode(data, wire):
    """The authored replay rules start at decoded HOLR records."""
    names = {code: name for name, code in wire.OPS.items()}
    pos = 40

    def word():
        nonlocal pos
        start, value = pos, 0
        while pos - start < 10:
            b = data[pos]
            pos += 1
            value |= (b & 127) << (7 * (pos - start - 1))
            if b < 128:
                if wire.uv(value) != data[start:pos]:
                    raise ValueError("noncanonical HOLR word")
                return value
        raise ValueError("HOLR word too large")

    def labels():
        return sequence("ids-", [natural(word()) for _ in range(word())])

    if data[:8] != b"HOLRPLY1" or (word(), word()) != (1, 0):
        raise ValueError("unexpected HOLR version")
    policy, mode = word(), word()
    header = hl("header", hl(("open", "standard", "sealed")[policy]), hl(("strict", "probe")[mode]))
    if data[8:40].hex() != wire.PINNED_FUSION_SHA256:
        return hl("decoded", hl("rnil"), hl("header-malformed"), hl("end-malformed", hl("bad-header"))), 0
    records = []
    while data[pos] != wire.OPS["END"]:
        tag = names[data[pos]]
        pos += 1
        if tag == "NAME":
            size = word()
            fields = (octets(data[pos : pos + size].decode("latin-1")),)
            pos += size
        elif tag == "TYAPP":
            fields = (natural(word()), labels())
        elif tag in ("INST", "INST_TYPE"):
            substitutions = [(natural(word()), natural(word())) for _ in range(word())]
            pairs = hl("idp-nil")
            for x, y in reversed(substitutions):
                pairs = hl("idp-cons", x, y, pairs)
            fields = (pairs, natural(word()))
        elif tag in ("EXPECT", "EXPECT_ALPHA", "EXPECT_AXIOMS"):
            fields = (natural(word()), labels())
            if tag != "EXPECT_AXIOMS":
                fields += (natural(word()),)
        else:
            width = {
                "TYVAR": 1,
                "VAR": 2,
                "CONST": 2,
                "COMB": 2,
                "ABS": 2,
                "REFL": 1,
                "TRANS": 2,
                "MK_COMB": 2,
                "ABS_RULE": 2,
                "BETA": 1,
                "ASSUME": 1,
                "EQ_MP": 2,
                "DEDUCT": 2,
                "NEW_TYPE": 2,
                "NEW_CONSTANT": 2,
                "NEW_AXIOM": 1,
                "NEW_DEFINITION": 1,
                "NEW_TYPEDEF": 4,
                "POLICY": 1,
                "LABEL": 2,
                "EMIT": 1,
                "EXPECT_REFUSED": 0,
                "DROP_TYPE": 1,
                "DROP_TERM": 1,
                "DROP_THM": 1,
            }[tag]
            fields = tuple(natural(word()) for _ in range(width))
        if tag == "DEDUCT":
            tag = "DEDUCT_ANTISYM_RULE"
        records.append(("holr:" + tag, *fields))
    checksum = wire.fnv1a(data[:pos])
    pos += 1
    count = word()
    if count != len(records) or len(data) != pos + 8:
        raise ValueError("HOLR length mismatch")
    terminal = (
        hl("end-ok")
        if int.from_bytes(data[pos:], "little") == checksum
        else hl("end-malformed", hl("checksum-mismatch"))
    )
    return hl("decoded", sequence("r", records), header, terminal), count


def numeric(t):
    if t == hl("nz"):
        return 0
    assert t[0] in ("hl:nb0", "hl:nb1")
    return 2 * numeric(t[1]) + int(t[0][-1])


def unpack(t):
    return json.loads(t[0]), *map(unpack, t[1:])


def checked_records(witness):
    """Each run-cons step cites exactly one record with the current replay state."""
    for _, item in premise_inputs(witness, "Step", "hl:step"):
        yield unpack(item)


def reconstruct(records, wire):
    """Issue a fresh stream in the sealed mode and preserve all occurrence numbers."""
    builder = wire.HolrBuilder(policy=2)
    for record in records:
        tag, *operands = record
        op = tag.removeprefix("holr:")
        if op == "DEDUCT_ANTISYM_RULE":
            op = "DEDUCT"
        fields = []
        for term in operands:
            if term[0] in ("hl:nnil", "hl:ncons"):
                data = identifier(term).encode("latin-1")
                fields.append(wire.uv(len(data)) + data)
            elif term[0] in ("hl:ids-nil", "hl:ids-cons", "hl:idp-nil", "hl:idp-cons"):
                items = list(elements(term, term[0][3:7]))
                fields.append(len(items))
                fields.extend(numeric(n) for item in items for n in item)
            else:
                fields.append(numeric(term))
        space = {
            "NAME": "N",
            "TYVAR": "Y",
            "TYAPP": "Y",
            "VAR": "T",
            "CONST": "T",
            "COMB": "T",
            "ABS": "T",
        }.get(op)
        if wire.OPS["REFL"] <= wire.OPS[op] <= wire.OPS["INST"]:
            space = "H"
        builder._rec(op, *fields, space=space)
    return builder


def fixture_replay(binary, program, work, budget, wire):
    fixtures = wire.generate_fixtures(work)
    reasons = {
        "neg_eqmp_mismatch_lhs": "r-eq-mp",
        "neg_eqmp_non_eq": "r-eq-mp",
        "neg_forged_hyp_drop": "r-expect",
        "neg_new_axiom": "r-axiom-policy",
        "neg_new_definition": "r-def-not-closed",
        "neg_bad_checksum": "checksum-mismatch",
        "neg_bad_fusion_sha": "bad-header",
        "neg_expect_axioms_nonempty": "r-expect",
        "neg_dropped_ref": "r-dropped-ref",
    }
    # The stock primitive bridge disallows extensions and probe mode.
    # Sealed HOLR permits type and constant declarations and valid probes.
    permitted = {"neg_new_type", "neg_new_constant", "neg_probe_flag"}
    for name, path in fixtures.items():
        decoded, count = decode(path.read_bytes(), wire)
        expr = render(hl("check", hl("sealed"), decoded))
        result, witness = computed(binary, program, "Verdict", expr, budget)
        [answer] = forms(result)
        tag, *reply = unpack(answer)
        print(name, count, tag, len(witness), "witness bytes", flush=True)
        if name.startswith("pos_"):
            assert tag == "hl:accepted" and numeric(reply[0]) == count
            actual = list(checked_records(witness))
            assert len(actual) == count
            assert actual == [rec for (rec,) in elements(decoded[1], "r")]
            returned = reconstruct(actual, wire)
            addresses = [numeric(r[1]) for r in actual if r[0] == "holr:EMIT"]
            for h, (claim,) in zip(addresses, elements(reply[1], "th"), strict=True):
                emit(returned, None, claim, (), existing=h)
            returned.write(work / (name + "-returned.holr"))
        elif name in permitted:
            assert tag == "hl:accepted" and numeric(reply[0]) == count
        else:
            assert tag in ("hl:refused", "hl:malformed") and reply[-2] == hl(reasons[name])
    return list(fixtures)


def stock(course, hol, work, fixtures):
    pp = f"camlp5r pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I {shlex.quote(str(hol))} pa_j.cmo"
    cc = ["ocamlfind", "ocamlopt", "-package", "zarith,unix", "-I", hol]
    names = []
    for src in [
        course / "HOLLightTierZeroBridge.ml",
        course / "HOLLightBinderPublication.ml",
        Path(__file__).resolve().with_name("hol_returned.ml"),
    ]:
        shutil.copyfile(src, work / src.name)
        opens = ["-open", "Hol_lib"]
        if src.stem == "hol_returned":
            opens += ["-open", "HOLLightTierZeroBridge", "-open", "HOLLightBinderPublication"]
        subprocess.run([*cc, *opens, "-pp", pp, "-c", src.name], cwd=work, check=True)
        names.append(src.stem + ".cmx")
    receiver = work / "hol-replay"
    subprocess.run([*cc, "-linkpkg", hol / "hol_lib.cmxa", *names, "-o", receiver], cwd=work, check=True)
    proc = subprocess.run([receiver, *fixtures], cwd=work, text=True, capture_output=True)
    if proc.returncode or "HOL Light checked" not in proc.stdout:
        raise ValueError((proc.returncode, proc.stderr[-250:], proc.stdout[-200:]))
    print("Stock HOL Light rederived the source sequent and refused its changed claim.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("module", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--hol-light", type=Path)
    parser.add_argument("--discover", action="store_true", help="use ordinary search for every witness")
    parser.add_argument("--budget", type=int, default=4000000000, help="work units per primitive proof")
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    binary, module = args.cetta.resolve(strict=True), args.module.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    project = module.parents[3]
    course = project / "MettaKernel/Curriculum/HOL"
    hol = (args.hol_light or project.parent / "repos/hol-light").resolve()
    program = compile_source(binary, module, work)
    prefix = course / "HOLLightBinderPublication"
    if (
        not (course / "check_tier0_ocaml_bridge.py").is_file()
        or not prefix.with_suffix(".nodes.jsonl").is_file()
    ):
        print("SKIP HOLR readback, missing HOL Light curriculum")
        if args.require_complete:
            raise SystemExit(1)
        return
    sys.path.insert(0, str(course))
    import check_tier0_ocaml_bridge as wire

    records = [json.loads(line) for line in prefix.with_suffix(".nodes.jsonl").read_text().splitlines()]
    [root] = [json.loads(line) for line in prefix.with_suffix(".roots.jsonl").read_text().splitlines()]
    certified, returned = {}, []
    for node in records:
        identifier = node["id"]
        assert identifier not in certified
        rule, entry = node["rule"], node["theorem"]
        code, parents = request(rule, node["arguments"], certified)
        claim = hl("Sequent", sequence("tm", list(map(term, entry["hypotheses"]))), term(entry["conclusion"]))
        kind = "Thm" if rule in ("REFL", "DEDUCT_ANTISYM_RULE", "INST_TYPE") else "KR"
        expected = claim if kind == "Thm" else hl("ok", claim)
        suggest = bool(returned) and not args.discover
        witness = observe(binary, program, kind, render(code), render(expected), args.budget, suggest=suggest)
        print(
            rule,
            "checked",
            len(witness),
            "witness bytes,",
            "with call proposals" if suggest else "ordinary search",
            flush=True,
        )
        certified[identifier] = claim
        returned.append((identifier, code, claim, parents))
    assert root["id"] == returned[-1][0]
    assert root["name"] == "BINDER_PUBLICATION"
    changed = f'(prove "{kind}" {render(code)} ~> {render(returned[0][2])} {witness})'
    assert execute(binary, program, changed, args.budget)[0].startswith("(proof invalid-witness ")
    cut = f'(prove "{kind}" {render(code)} ~> {render(expected)})'
    assert execute(binary, program, cut, 1)[0].startswith("(proof unfinished ")
    for name in ("returned", "wrong"):
        stream = wire.HolrBuilder(policy=2)
        references = {}
        for address, code, claim, parents in returned:
            if name == "wrong" and address == root["id"]:
                claim = returned[0][2]
            references[address] = emit(stream, code, claim, [references[p] for p in parents])
        stream.emit(references[root["id"]])
        stream.write(work / f"{name}.holr")

    fixtures = fixture_replay(binary, program, work, args.budget, wire)
    if (
        not (hol / "hol_lib.cmxa").exists()
        or not (hol / "pa_j.cmo").exists()
        or not shutil.which("ocamlfind")
    ):
        print("SKIP stock HOL Light readback, missing hol_lib.cmxa, pa_j.cmo or ocamlfind")
        if args.require_complete:
            raise SystemExit(1)
        return
    stock(course, hol, work, fixtures)


if __name__ == "__main__":
    main()
