#!/usr/bin/env python3
"""Exercise HOTG and Dedukti through MeTTa and their live Transform issuers."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
PIN = "60e743ebd42013deea965dbabf3e7292401dea04acec0ab137cdc2a687d24d65"
GRANT = "64ad93d240a001e91d619642c36f7ea8387780b9860b748f282d12bc22d4a677"


def query(bindings, result):
    pairs = "\n".join(f"(${name} ({call}))" for name, call in bindings)
    return f"!(import! &self tcalc)\n!(let* ({pairs}) {result})\n"


def observed(binary, env, lang, program, imports=1, inputs=()):
    cmd = [binary, "--quiet", "--lang", lang, *inputs]
    if isinstance(program, Path):
        cmd.append(program)
    else:
        cmd.extend(["-e", program])
    run = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT, env=env, timeout=600, check=True)
    lines = run.stdout.strip().splitlines()
    if lang == "petta":
        if lines[:imports] != ["true"] * imports:
            raise ValueError(f"{lang}: import failed {lines}")
        lines = lines[imports:]
    if len(lines) != 1:
        raise ValueError(f"{lang}: expected a single answer {lines}")
    answer = lines[0]
    if lang != "petta":
        if not answer.startswith("[") or not answer.endswith("]"):
            raise ValueError(f"{lang}: expected one outcome {answer}")
        answer = answer[1:-1]
    return answer.replace("True", "true").replace("False", "false")


def check(binary, env, lang, program, expected, imports=1, inputs=()):
    answer = observed(binary, env, lang, program, imports, inputs)
    if answer != expected:
        raise AssertionError(f"{lang}: expected {expected!r}, got {answer!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", type=Path, required=True)
    parser.add_argument("--tcalc", type=Path, required=True, help="directory with the guest workers and pinned HOTG fixture")
    parser.add_argument("--transport", choices=("native", "worker"), default="native")
    parser.add_argument("--language", choices=("petta", "he", "prime"), action="append")
    args = parser.parse_args()
    binary, tcalc = args.cetta.resolve(), args.tcalc.resolve()
    sealed = dict(os.environ, TCALC_DK_BIN=str(tcalc/"dk_tcalc"), TCALC_MG_BIN=str(tcalc/"mg_tcalc"))
    for key in ("TCALC_MG_MANIFEST", "TCALC_MG_MANIFEST_SHA256",
                "TCALC_DK_MANIFEST", "TCALC_DK_MANIFEST_SHA256", "TCALC_DK_PROFILE",
                "TCALC_GUEST_TRANSPORT"):
        sealed.pop(key, None)
    if args.transport == "worker":
        sealed["TCALC_GUEST_TRANSPORT"] = "worker"
    else:
        sealed.update(TCALC_MG_BIN="/no-such-tcalc-worker/mg", TCALC_DK_BIN="/no-such-tcalc-worker/dk")
    pinned = dict(sealed, TCALC_MG_BIN=str(tcalc/"mg_manifest.py") if args.transport == "worker" else sealed["TCALC_MG_BIN"],
                  TCALC_MG_MANIFEST=str(tcalc/"mg-controls/live/egal-universe.json"), TCALC_MG_MANIFEST_SHA256=PIN)
    dk = [("s", "dk:tcalc"), ("v", "tcalc:view $s dag"), ("l", "tcalc:view $s flat"), ("f", "tcalc:view $s frames"),
          ("g", "tcalc:node $s EMPTY ()"), ("u", "tcalc:node $s TYPE ()"),
          ("p", "tcalc:infer $v INFER ($g $u)")]
    shared = query(dk + [
        ("other", "dk:tcalc"), ("hotg", "mg:tcalc"), ("otherG", "tcalc:node $other EMPTY ()"),
        ("hg", "tcalc:node $hotg EMPTY ()"), ("otherU", "tcalc:node $other TYPE ()"),
        ("st", "tcalc:reg-set $l 0 $g"), ("su", "tcalc:reg-set $l 1 $u"),
        ("t", "tcalc:reg-infer $l 2 INFER (0 1)"), ("bad", "tcalc:reg-infer $l 2 APPLY (2 2)"),
        ("raw", "tcalc:infer $v INFER (1 2)"), ("alien", "tcalc:infer $v INFER ($otherG $u)"),
        ("wrongGuest", "tcalc:infer $v INFER ($hg $u)"),
        ("unsealed", "tcalc:infer $v APPLY ((Sealed tcalc-guest) $t)"),
        ("mut", 'tcalc:declare $v DECLARE ("intruder" $p)'),
        ("after", 'tcalc:node $s CONST ("intruder")'),
        ("ok", "tcalc:same (tcalc:reg-get $l 2) $t"),
        ("diff", "tcalc:same $p $t"), ("isolated", "tcalc:same $u $otherU"),
        ("_begin", "tcalc:begin $f INFER"), ("_first", "tcalc:cite $f $g"),
        ("premature", "tcalc:return $f"), ("badCite", "tcalc:cite $f $p"), ("_last", "tcalc:cite $f $u"),
        ("retried", "tcalc:return $f"), ("value", "tcalc:inspect $s TERM ($retried)")
    ], "(result $ok $diff $isolated (tcalc:same $value $u) $bad $raw $alien $wrongGuest $unsealed $mut $after $premature $badCite)")
    invalid_operand = '(tcalc:invalid "operand sort or session")'
    shared_answer = (f'(result true false false true (tcalc:invalid "APPLY") {invalid_operand} {invalid_operand} {invalid_operand} {invalid_operand} '
                     '(tcalc:invalid "operation requires the owning session") (tcalc:invalid "CONST") '
                     '(tcalc:invalid "operand count") (tcalc:invalid "unexpected frame operand"))')
    with tempfile.TemporaryDirectory() as work:
        dead = Path(work)/"disconnect"
        dead.write_text('#!/bin/sh\nprintf "READY 1\\n"\nread input\nexit 0\n')
        dead.chmod(0o700)
        for lang in args.language or ("petta", "he", "prime"):
            check(binary, sealed, lang, query([("s", "dk:tcalc")], "(tcalc:node $s Unregistered ())"),
                  "(tcalc:node (Sealed tcalc-guest) Unregistered ())")
            check(binary, sealed, lang, Path("examples/tcalc_dedukti.metta"),
                  "(dedukti-identity (has-type-A true) (result-register true) (premises true))")
            check(binary, sealed, lang, Path("examples/tcalc_dedukti_conversion.metta"),
                  "(dedukti-rewrite (staged-only true) (converted true) (preserved-input true) (ordered-premises true) (second-install invalid))")
            check(binary, sealed, lang, Path("examples/tcalc_hotg.metta"),
                  "(hotg-universe-identity (checks true) (specialized-from true) (axiom-support ()))")
            check(binary, pinned, lang, Path("examples/tcalc_hotg_universe.metta"),
                  "(hotg-universe (checked true) (cited-grant true) (specialized-law true))")
            check(binary, sealed, lang, query([("s", "mg:tcalc")], f'(tcalc:inspect $s NAMED ("{GRANT}"))'),
                  '(tcalc:invalid "NAMED")')
            check(binary, dict(pinned, TCALC_MG_MANIFEST_SHA256="0"*64), lang,
                  "!(import! &self tcalc)\n!(mg:tcalc)",
                  '(tcalc:invalid "initial guest theory")' if args.transport == "native" else
                  '(tcalc:interrupted "cannot open Megalodon/HOTG")')
            check(binary, sealed, lang, Path("examples/tcalc_hotg_theory.metta"),
                  "(checked-source (same-occurrence true) (parent true) (axiom-support ()) "
                  "(published true) (same-proposition true))", imports=2)
            foreign = '(tcalc:invalid "the theorem belongs to another Megalodon theory")'
            separate = '(tcalc:invalid "expected a view of the receiving Megalodon theory")'
            check(binary, sealed, lang, Path("tests/tcalc/guest_theory_authority.metta"),
                  f"(authority {foreign} {separate} {foreign})", imports=2)
            check(binary, sealed, lang, shared, shared_answer)
            check(binary, dict(sealed, TCALC_DK_BIN=str(dead), TCALC_GUEST_TRANSPORT="worker"), lang,
                  query([("s", "dk:tcalc"), ("a", "tcalc:node $s EMPTY ()")], "(dropped $a (tcalc:node $s KIND ()))"),
                  '(dropped (tcalc:interrupted "guest worker disconnected") (tcalc:interrupted "guest worker disconnected"))')
            print(f"{lang}: guest sessions, mixed views, scope, sealed handles, declarations, rewrites and authority passed")


if __name__ == "__main__":
    main()
