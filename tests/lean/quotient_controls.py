#!/usr/bin/env python3
"""Cross-check authored Lean quotient admission, partial exports, and forged records."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from lean_gslt import Reader, require


def renamed_lifts(data):
    """Keep the quotient package, use sites and proof of tutorial 130 fixed."""
    old = b'"quotLiftReduction"'
    require(data.count(old) == 1, "expected one theorem name in the lift example")
    for name in ("A", "B"):
        yield name, data.replace(old, json.dumps(name).encode())

META = '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}'

# Minimal Eq inductive (matching lean4export 3.1.0), leaving names 0..14, levels 0..2, exprs 0..41.
EQ_PREFIX = [
    META,
    '{"in":1,"str":{"pre":0,"str":"Eq"}}',
    '{"in":2,"str":{"pre":0,"str":"u_1"}}',
    '{"il":1,"param":2}',
    '{"in":3,"str":{"pre":0,"str":"α"}}',
    '{"ie":0,"sort":1}',
    '{"in":4,"str":{"pre":0,"str":"a"}}',
    '{"in":5,"str":{"pre":4,"str":"_@"}}',
    '{"in":6,"str":{"pre":5,"str":"_internal"}}',
    '{"in":7,"str":{"pre":6,"str":"_hyg"}}',
    '{"in":8,"num":{"i":0,"pre":7}}',
    '{"bvar":0,"ie":1}',
    '{"bvar":1,"ie":2}',
    '{"ie":3,"sort":0}',
    '{"forallE":{"binderInfo":"default","body":3,"name":8,"type":2},"ie":4}',
    '{"forallE":{"binderInfo":"default","body":4,"name":8,"type":1},"ie":5}',
    '{"forallE":{"binderInfo":"implicit","body":5,"name":3,"type":0},"ie":6}',
    '{"in":9,"str":{"pre":1,"str":"refl"}}',
    '{"const":{"name":1,"us":[1]},"ie":7}',
    '{"app":{"arg":2,"fn":7},"ie":8}',
    '{"app":{"arg":1,"fn":8},"ie":9}',
    '{"app":{"arg":1,"fn":9},"ie":10}',
    '{"forallE":{"binderInfo":"default","body":10,"name":4,"type":1},"ie":11}',
    '{"forallE":{"binderInfo":"implicit","body":11,"name":3,"type":0},"ie":12}',
    '{"in":10,"str":{"pre":1,"str":"rec"}}',
    '{"in":11,"str":{"pre":0,"str":"u"}}',
    '{"il":2,"param":11}',
    '{"in":12,"str":{"pre":0,"str":"motive"}}',
    '{"in":13,"str":{"pre":0,"str":"t"}}',
    '{"bvar":2,"ie":13}',
    '{"app":{"arg":13,"fn":7},"ie":14}',
    '{"app":{"arg":2,"fn":14},"ie":15}',
    '{"app":{"arg":1,"fn":15},"ie":16}',
    '{"ie":17,"sort":2}',
    '{"forallE":{"binderInfo":"default","body":17,"name":13,"type":16},"ie":18}',
    '{"forallE":{"binderInfo":"default","body":18,"name":8,"type":2},"ie":19}',
    '{"in":14,"str":{"pre":0,"str":"refl"}}',
    '{"app":{"arg":2,"fn":1},"ie":20}',
    '{"const":{"name":9,"us":[1]},"ie":21}',
    '{"app":{"arg":13,"fn":21},"ie":22}',
    '{"app":{"arg":2,"fn":22},"ie":23}',
    '{"app":{"arg":23,"fn":20},"ie":24}',
    '{"bvar":3,"ie":25}',
    '{"bvar":4,"ie":26}',
    '{"app":{"arg":26,"fn":7},"ie":27}',
    '{"app":{"arg":25,"fn":27},"ie":28}',
    '{"app":{"arg":1,"fn":28},"ie":29}',
    '{"app":{"arg":2,"fn":25},"ie":30}',
    '{"app":{"arg":1,"fn":30},"ie":31}',
    '{"forallE":{"binderInfo":"default","body":31,"name":13,"type":29},"ie":32}',
    '{"forallE":{"binderInfo":"implicit","body":32,"name":8,"type":25},"ie":33}',
    '{"forallE":{"binderInfo":"default","body":33,"name":14,"type":24},"ie":34}',
    '{"forallE":{"binderInfo":"implicit","body":34,"name":12,"type":19},"ie":35}',
    '{"forallE":{"binderInfo":"implicit","body":35,"name":8,"type":1},"ie":36}',
    '{"forallE":{"binderInfo":"implicit","body":36,"name":3,"type":0},"ie":37}',
    '{"ie":38,"lam":{"binderInfo":"default","body":1,"name":14,"type":24}}',
    '{"ie":39,"lam":{"binderInfo":"default","body":38,"name":12,"type":19}}',
    '{"ie":40,"lam":{"binderInfo":"default","body":39,"name":8,"type":1}}',
    '{"ie":41,"lam":{"binderInfo":"implicit","body":40,"name":3,"type":0}}',
    '{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[2],"name":9,"numFields":0,"numParams":2,"type":12}],"recs":[{"all":[1],"isUnsafe":false,"k":true,"levelParams":[11,2],"name":10,"numIndices":1,"numMinors":1,"numMotives":1,"numParams":2,"rules":[{"ctor":9,"nfields":0,"rhs":41}],"type":37}],"types":[{"all":[1],"ctors":[9],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[2],"name":1,"numIndices":1,"numNested":0,"numParams":2,"type":6}]}}',
]

# False inductive appended after EQ_PREFIX (names 15..16, exprs 42..46; False is ie 42).
FALSE_DECL = [
    '{"in":15,"str":{"pre":0,"str":"False"}}',
    '{"in":16,"str":{"pre":15,"str":"rec"}}',
    '{"const":{"name":15,"us":[]},"ie":42}',
    '{"forallE":{"binderInfo":"default","body":17,"name":13,"type":42},"ie":43}',
    '{"app":{"arg":1,"fn":2},"ie":44}',
    '{"forallE":{"binderInfo":"default","body":44,"name":13,"type":42},"ie":45}',
    '{"forallE":{"binderInfo":"default","body":45,"name":12,"type":43},"ie":46}',
    '{"inductive":{"ctors":[],"recs":[{"all":[15],"isUnsafe":false,"k":false,"levelParams":[11],"name":16,"numIndices":0,"numMinors":0,"numMotives":1,"numParams":0,"rules":[],"type":46}],"types":[{"all":[15],"ctors":[],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":15,"numIndices":0,"numNested":0,"numParams":0,"type":3}]}}',
]

# Exact reproduction of bad/bugs/quot-bad-type.ndjson (forged Quot : False + inconsistent : False).
QUOT_BAD_TYPE_TAIL = [
    '{"in":17,"str":{"pre":0,"str":"Quot"}}',
    '{"quot":{"kind":"type","levelParams":[11],"name":17,"type":42}}',
    '{"in":18,"str":{"pre":0,"str":"inconsistent"}}',
    '{"const":{"name":17,"us":[0]},"ie":47}',
    '{"thm":{"all":[18],"levelParams":[],"name":18,"type":42,"value":47}}',
]

# Near-miss positive derived from quot-bad-type: same Eq + False + single quot (kind=type)
# with canonical Quot type {α : Sort u} → (α → α → Prop) → Sort u, used in a valid def.
QUOT_GOOD_SINGLE_TAIL = [
    '{"in":17,"str":{"pre":0,"str":"Quot"}}',
    '{"in":18,"str":{"pre":0,"str":"r"}}',
    '{"forallE":{"binderInfo":"default","body":17,"name":18,"type":5},"ie":47}',
    '{"forallE":{"binderInfo":"implicit","body":47,"name":3,"type":17},"ie":48}',
    '{"quot":{"kind":"type","levelParams":[11],"name":17,"type":48}}',
    '{"in":19,"str":{"pre":0,"str":"quotType"}}',
    '{"const":{"name":17,"us":[2]},"ie":49}',
    '{"def":{"all":[19],"hints":"opaque","levelParams":[11],"name":19,"safety":"safe","type":48,"value":49}}',
]

# Canonical four-record quotient definitions (matching tutorial 126_quotMkType) after EQ_PREFIX.
QUOT_TYPE_SYNTAX = [
    '{"in":15,"str":{"pre":0,"str":"Quot"}}',
    '{"in":16,"str":{"pre":0,"str":"r"}}',
    '{"forallE":{"binderInfo":"default","body":17,"name":16,"type":5},"ie":42}',
    '{"forallE":{"binderInfo":"implicit","body":42,"name":3,"type":17},"ie":43}',
]
QUOT_TYPE_DECL = '{"quot":{"kind":"type","levelParams":[11],"name":15,"type":43}}'

QUOT_CTOR_SYNTAX = [
    '{"in":17,"str":{"pre":15,"str":"mk"}}',
    '{"const":{"name":15,"us":[2]},"ie":44}',
    '{"app":{"arg":13,"fn":44},"ie":45}',
    '{"app":{"arg":2,"fn":45},"ie":46}',
    '{"forallE":{"binderInfo":"default","body":46,"name":4,"type":2},"ie":47}',
    '{"forallE":{"binderInfo":"default","body":47,"name":16,"type":5},"ie":48}',
    '{"forallE":{"binderInfo":"implicit","body":48,"name":3,"type":17},"ie":49}',
]
QUOT_CTOR_DECL = '{"quot":{"kind":"ctor","levelParams":[11],"name":17,"type":49}}'

QUOT_LIFT_SYNTAX = [
    '{"in":18,"str":{"pre":15,"str":"lift"}}',
    '{"in":19,"str":{"pre":0,"str":"v"}}',
    '{"il":3,"param":19}',
    '{"in":20,"str":{"pre":0,"str":"β"}}',
    '{"ie":50,"sort":3}',
    '{"in":21,"str":{"pre":0,"str":"f"}}',
    '{"forallE":{"binderInfo":"default","body":2,"name":4,"type":13},"ie":51}',
    '{"in":22,"str":{"pre":0,"str":"b"}}',
    '{"app":{"arg":2,"fn":26},"ie":52}',
    '{"app":{"arg":1,"fn":52},"ie":53}',
    '{"const":{"name":1,"us":[3]},"ie":54}',
    '{"app":{"arg":26,"fn":54},"ie":55}',
    '{"app":{"arg":13,"fn":25},"ie":56}',
    '{"app":{"arg":56,"fn":55},"ie":57}',
    '{"app":{"arg":30,"fn":57},"ie":58}',
    '{"forallE":{"binderInfo":"default","body":58,"name":4,"type":53},"ie":59}',
    '{"forallE":{"binderInfo":"default","body":59,"name":22,"type":26},"ie":60}',
    '{"forallE":{"binderInfo":"default","body":60,"name":4,"type":25},"ie":61}',
    '{"app":{"arg":26,"fn":44},"ie":62}',
    '{"app":{"arg":25,"fn":62},"ie":63}',
    '{"forallE":{"binderInfo":"default","body":25,"name":4,"type":63},"ie":64}',
    '{"forallE":{"binderInfo":"default","body":64,"name":4,"type":61},"ie":65}',
    '{"forallE":{"binderInfo":"default","body":65,"name":21,"type":51},"ie":66}',
    '{"forallE":{"binderInfo":"implicit","body":66,"name":20,"type":50},"ie":67}',
    '{"forallE":{"binderInfo":"implicit","body":67,"name":16,"type":5},"ie":68}',
    '{"forallE":{"binderInfo":"implicit","body":68,"name":3,"type":17},"ie":69}',
]
QUOT_LIFT_DECL = '{"quot":{"kind":"lift","levelParams":[11,19],"name":18,"type":69}}'

QUOT_IND_SYNTAX = [
    '{"in":23,"str":{"pre":15,"str":"ind"}}',
    '{"app":{"arg":2,"fn":44},"ie":70}',
    '{"app":{"arg":1,"fn":70},"ie":71}',
    '{"forallE":{"binderInfo":"default","body":3,"name":4,"type":71},"ie":72}',
    '{"in":24,"str":{"pre":0,"str":"mk"}}',
    '{"const":{"name":17,"us":[2]},"ie":73}',
    '{"app":{"arg":25,"fn":73},"ie":74}',
    '{"app":{"arg":13,"fn":74},"ie":75}',
    '{"app":{"arg":1,"fn":75},"ie":76}',
    '{"app":{"arg":76,"fn":2},"ie":77}',
    '{"forallE":{"binderInfo":"default","body":77,"name":4,"type":13},"ie":78}',
    '{"in":25,"str":{"pre":0,"str":"q"}}',
    '{"app":{"arg":25,"fn":44},"ie":79}',
    '{"app":{"arg":13,"fn":79},"ie":80}',
    '{"app":{"arg":1,"fn":13},"ie":81}',
    '{"forallE":{"binderInfo":"default","body":81,"name":25,"type":80},"ie":82}',
    '{"forallE":{"binderInfo":"default","body":82,"name":24,"type":78},"ie":83}',
    '{"forallE":{"binderInfo":"implicit","body":83,"name":20,"type":72},"ie":84}',
    '{"forallE":{"binderInfo":"implicit","body":84,"name":16,"type":5},"ie":85}',
    '{"forallE":{"binderInfo":"implicit","body":85,"name":3,"type":17},"ie":86}',
]
QUOT_IND_DECL = '{"quot":{"kind":"ind","levelParams":[11],"name":23,"type":86}}'

USE_QUOT_MK = [
    '{"const":{"name":17,"us":[2]},"ie":73}',
    '{"in":26,"str":{"pre":0,"str":"quotMkType"}}',
    '{"def":{"all":[26],"hints":"opaque","levelParams":[11],"name":26,"safety":"safe","type":49,"value":73}}',
]


def _encode(lines):
    return ("\n".join(lines) + "\n").encode()


def _find_leanchecker(project, explicit):
    if explicit:
        return Path(explicit)
    lean = shutil.which("lean")
    if not lean:
        return None
    try:
        prefix = subprocess.check_output([lean, "--print-prefix"], cwd=project, text=True).strip()
    except subprocess.SubprocessError:
        return None
    candidate = Path(prefix) / "bin" / "leanchecker"
    return candidate if candidate.is_file() else None


def _cases():
    full_four = (
        EQ_PREFIX
        + QUOT_TYPE_SYNTAX + [QUOT_TYPE_DECL]
        + QUOT_CTOR_SYNTAX + [QUOT_CTOR_DECL]
        + QUOT_LIFT_SYNTAX + [QUOT_LIFT_DECL]
        + QUOT_IND_SYNTAX + [QUOT_IND_DECL]
        + ['{"in":26,"str":{"pre":0,"str":"quotMkType"}}',
           '{"def":{"all":[26],"hints":"opaque","levelParams":[11],"name":26,"safety":"safe","type":49,"value":73}}']
    )

    # 1. Exact bad/bugs/quot-bad-type.ndjson (forged Quot : False + inconsistent : False)
    bad_type = EQ_PREFIX + FALSE_DECL + QUOT_BAD_TYPE_TAIL
    yield "quot-bad-type", bad_type, "refused", "quotient-signature", 2, 70, True

    # 2. Forged Quot : False alone (no inconsistent theorem)
    yield "quot-bad-type-prefix", bad_type[:70], "refused", "quotient-signature", 2, 70, True

    # 3. Valid near-miss positive: single quot (kind=type) with canonical Quot type + def using Quot
    good_single = EQ_PREFIX + FALSE_DECL + QUOT_GOOD_SINGLE_TAIL
    yield "quot-good-single-near-miss", good_single, "accepted", "complete", 4, len(good_single), True

    # 4. Partial export using an implicit, unlisted quotient constant (Quot.mk) later
    implicit_mk = EQ_PREFIX + QUOT_TYPE_SYNTAX + [QUOT_TYPE_DECL] + QUOT_CTOR_SYNTAX + USE_QUOT_MK
    yield "quot-partial-implicit-mk", implicit_mk, "accepted", "complete", 3, len(implicit_mk), True

    # 5. Implicit unlisted Quot.mk followed by a later valid Quot.mk record
    implicit_then_valid_ctor = implicit_mk + [QUOT_CTOR_DECL]
    yield "quot-implicit-then-valid-ctor", implicit_then_valid_ctor, "accepted", "complete", 3, len(implicit_then_valid_ctor), True

    # 6. Implicit unlisted Quot.mk followed by a later FORGED Quot.mk record
    forged_ctor_rec = json.dumps({"quot": {"kind": "ctor", "levelParams": [11], "name": 17, "type": 3}}, separators=(",", ":"))
    implicit_then_forged_ctor = implicit_mk + [forged_ctor_rec]
    yield "quot-implicit-then-forged-ctor", implicit_then_forged_ctor, "refused", "quotient-signature", 3, len(implicit_then_forged_ctor), True

    # 7. Full canonical 4-record export
    yield "quot-full-four", full_four, "accepted", "complete", 3, len(full_four), True

    # 8. Reordered quot records (ctor before type, then lift, ind)
    reordered = (
        EQ_PREFIX
        + QUOT_TYPE_SYNTAX + QUOT_CTOR_SYNTAX
        + [QUOT_CTOR_DECL, QUOT_TYPE_DECL]
        + QUOT_LIFT_SYNTAX + [QUOT_LIFT_DECL]
        + QUOT_IND_SYNTAX + [QUOT_IND_DECL]
        + ['{"in":26,"str":{"pre":0,"str":"quotMkType"}}',
           '{"def":{"all":[26],"hints":"opaque","levelParams":[11],"name":26,"safety":"safe","type":49,"value":73}}']
    )
    yield "quot-reordered-ctor-first", reordered, "accepted", "complete", 3, len(reordered), True

    # 9. Partial type + lift + ind (omitting ctor) while def uses Quot.mk
    missing_ctor = [l for l in full_four if l != QUOT_CTOR_DECL]
    yield "quot-partial-missing-ctor", missing_ctor, "accepted", "complete", 3, len(missing_ctor), True

    # 10. Forged Quot.mk type in full 4-record export
    forged_ctor = [forged_ctor_rec if l == QUOT_CTOR_DECL else l for l in full_four]
    ctor_line = full_four.index(QUOT_CTOR_DECL) + 1
    yield "quot-forged-ctor-type", forged_ctor, "refused", "quotient-signature", 2, ctor_line, True

    # 11. Forged Quot.lift levelParams count (3 instead of 2; all referenced params bound)
    forged_lift_rec = json.dumps({"quot": {"kind": "lift", "levelParams": [11, 19, 2], "name": 18, "type": 69}}, separators=(",", ":"))
    forged_lift = [forged_lift_rec if l == QUOT_LIFT_DECL else l for l in full_four]
    lift_line = full_four.index(QUOT_LIFT_DECL) + 1
    yield "quot-forged-lift-levels", forged_lift, "refused", "quotient-signature", 2, lift_line, True

    # 12. Forged Quot.ind type
    forged_ind_rec = json.dumps({"quot": {"kind": "ind", "levelParams": [11], "name": 23, "type": 3}}, separators=(",", ":"))
    forged_ind = [forged_ind_rec if l == QUOT_IND_DECL else l for l in full_four]
    ind_line = full_four.index(QUOT_IND_DECL) + 1
    yield "quot-forged-ind-type", forged_ind, "refused", "quotient-signature", 2, ind_line, True

    # 13. Forged Quot levelParams count (2 instead of 1; referenced param bound)
    forged_type_lp_rec = json.dumps({"quot": {"kind": "type", "levelParams": [11, 2], "name": 15, "type": 43}}, separators=(",", ":"))
    forged_type_lp = [forged_type_lp_rec if l == QUOT_TYPE_DECL else l for l in full_four]
    type_line = full_four.index(QUOT_TYPE_DECL) + 1
    yield "quot-forged-type-levels", forged_type_lp, "refused", "quotient-signature", 1, type_line, True

    # 14. Missing bound levelParam in Quot type (rejected during term decoding)
    unbound_lp_rec = json.dumps({"quot": {"kind": "type", "levelParams": [], "name": 15, "type": 43}}, separators=(",", ":"))
    unbound_lp = [unbound_lp_rec if l == QUOT_TYPE_DECL else l for l in full_four]
    yield "quot-unbound-level-param", unbound_lp, "rejected", "unbound-level-parameter", 1, type_line, True

    # 14. Wrong name FakeQuot on kind=type + thm referencing FakeQuot
    wrong_name = [l.replace('"str":"Quot"', '"str":"FakeQuot"') for l in bad_type]
    yield "quot-wrong-name", wrong_name, "refused", "quotient-signature", 2, 70, True

    # 16. Unknown quotient kind "bogus"
    bogus_kind = EQ_PREFIX + QUOT_TYPE_SYNTAX + [QUOT_TYPE_DECL.replace('"kind":"type"', '"kind":"bogus"')]
    yield "quot-unknown-kind", bogus_kind, "rejected", "malformed-export", 1, len(bogus_kind), True

    # 16. Duplicate kind=type record
    dup_type = EQ_PREFIX + QUOT_TYPE_SYNTAX + [QUOT_TYPE_DECL, QUOT_TYPE_DECL]
    yield "quot-duplicate-type", dup_type, "rejected", "duplicate-quotient", 2, len(dup_type), True

    # 17. Duplicate kind=ctor record
    dup_ctor = EQ_PREFIX + QUOT_TYPE_SYNTAX + [QUOT_TYPE_DECL] + QUOT_CTOR_SYNTAX + [QUOT_CTOR_DECL, QUOT_CTOR_DECL]
    yield "quot-duplicate-ctor", dup_ctor, "rejected", "duplicate-quotient", 2, len(dup_ctor), True

    # 19. Missing Eq before quot (refused by LeanKernel.module DECL-QUOT -> quot.eqInstalled)
    no_eq = [
        META,
        '{"in":1,"str":{"pre":0,"str":"Quot"}}',
        '{"in":2,"str":{"pre":0,"str":"u"}}',
        '{"ie":0,"sort":0}',
        '{"quot":{"kind":"type","levelParams":[2],"name":1,"type":0}}',
    ]
    yield "quot-missing-eq", no_eq, "refused", "side-condition", 0, len(no_eq), True

    # 20. Reserved quotient name declared as an axiom (refused by LeanKernel.module name.quot)
    prior_quot_ax = EQ_PREFIX + QUOT_TYPE_SYNTAX + [
        '{"axiom":{"isUnsafe":false,"levelParams":[],"name":15,"type":3}}',
        QUOT_TYPE_DECL,
    ]
    yield "quot-reserved-name-axiom", prior_quot_ax, "refused", "side-condition", 1, len(prior_quot_ax) - 1, True

    # 21. Bogus non-inductive Eq axiom before quot (refused by LeanKernel.module quot.eqInstalled)
    bogus_eq = [
        META,
        '{"in":1,"str":{"pre":0,"str":"Eq"}}',
        '{"ie":0,"sort":0}',
        '{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}',
        '{"in":2,"str":{"pre":0,"str":"Quot"}}',
        '{"in":3,"str":{"pre":0,"str":"u"}}',
        '{"quot":{"kind":"type","levelParams":[3],"name":2,"type":0}}',
    ]
    yield "quot-bogus-eq-axiom", bogus_eq, "refused", "side-condition", 1, len(bogus_eq), True


def check_quotients(reader, project, args):
    checker = _find_leanchecker(project, getattr(args, "leanchecker", None))
    fuel = getattr(args, "fuel", 160)
    work = getattr(args, "work", 160000000)
    timeout = getattr(args, "timeout", None)
    for label, lines, status, reason, decls, stop_line, check_stock in _cases():
        data = _encode(lines)
        accepted = status == "accepted"
        if checker and check_stock:
            stock = subprocess.run([checker, "--from-export", "/dev/stdin"],
                                   input=data, capture_output=True)
            out = stock.stdout + stock.stderr
            if accepted:
                require(stock.returncode == 0 and b"accepts the solution" in out,
                        (label, stock.returncode, out[-400:]))
            else:
                require(stock.returncode == 1 and (
                            b"rejects the solution" in out
                            or b"Duplicate declaration:" in out
                            or b"quotInfo invalid" in out
                            or b"Invalid quot" in out
                            or b"uncaught exception:" in out),
                        (label, stock.returncode, out[-400:]))
        obs = reader.read(data, fuel=fuel, work=work, policy="open", timeout=timeout)
        require((obs.status, obs.reason, obs.declarations, obs.line)
                == (status, reason, decls, stop_line),
                (label, obs, (status, reason, decls, stop_line)))
        print("quotient", label, obs.status, obs.reason, obs.declarations, obs.line, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("mettapedia", type=Path)
    parser.add_argument("--leanchecker", type=Path)
    parser.add_argument("--fuel", type=int, default=160)
    parser.add_argument("--work", type=int, default=160000000)
    parser.add_argument("--timeout", type=float)
    args = parser.parse_args()
    metta = args.mettapedia.resolve(strict=True) / "metta"
    with tempfile.TemporaryDirectory() as work:
        reader = Reader(args.binary.resolve(strict=True), metta / "gslt/module", Path(work))
        def read_input(data, *, timeout=None, **kwargs):
            p = subprocess.run(reader.command(**kwargs), input=data, capture_output=True,
                               cwd=ROOT, timeout=timeout)
            from lean_gslt import result
            return result(p.returncode, p.stdout, p.stderr)
        reader.read = read_input
        check_quotients(reader, metta.parent / "lean/mettapedia", args)


if __name__ == "__main__":
    main()
