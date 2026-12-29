#!/usr/bin/env python3
"""Adversarial differential tests for native/lean/lean_ndjson.c.

Verifies exact verdict, reason, line, attempted name, declaration count,
proof/type hashes, input SHA-256, and compact (.leanb) agreement across:
  - seekable files and non-seekable pipes (stdin)
  - canonical, reversed/permuted key order, whitespace/CRLF, and escaped-key JSON
  - all lean4export 3.1.0 and 3.2.0 record kinds (entries + declarations)
  - sparse & 64-bit odd IDs (up to INT64_MAX) and non-monotonic DAG ordering
  - mdata chains and late cross-block references surviving multiple GC passes
  - bounded term retention on seekable files for canonical, reordered, sparse, and mdata
  - deliberate malformed JSON, schema errors, duplicate keys, unknown fields,
    version transitions, and interactive open-pipe refusal.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def encode_rows(rows, *, sep=(",", ":"), newline=b"\n"):
    return b"".join(json.dumps(r, separators=sep, ensure_ascii=False).encode("utf-8") + newline for r in rows)


def reverse_keys(obj):
    if isinstance(obj, dict):
        return {k: reverse_keys(v) for k, v in reversed(list(obj.items()))}
    if isinstance(obj, list):
        return [reverse_keys(x) for x in obj]
    return obj


def rotate_keys(obj, shift=1):
    if isinstance(obj, dict):
        items = list(obj.items())
        if len(items) > 1:
            k = shift % len(items)
            items = items[k:] + items[:k]
        return {k: rotate_keys(v, shift + 1) for k, v in items}
    if isinstance(obj, list):
        return [rotate_keys(x, shift) for x in obj]
    return obj


def escape_first_key_char(line: bytes) -> bytes:
    """Replace the first ASCII letter of JSON object keys with \\u00XX."""
    s = line.decode("utf-8")
    out = []
    i = 0
    n = len(s)
    while i < n:
        if s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                if s[j] == "\\":
                    j += 2
                else:
                    j += 1
            k = j + 1
            while k < n and s[k] in " \t\r":
                k += 1
            token = s[i:j + 1]
            if k < n and s[k] == ":" and len(token) >= 3 and token[1].isalpha():
                token = f'"\\u{ord(token[1]):04x}' + token[2:]
            out.append(token)
            i = j + 1
        else:
            out.append(s[i])
            i += 1
    return "".join(out).encode("utf-8")


def run_lean(binary, data: bytes, *, mode: str, extra=(), timeout=30):
    cmd = [binary, "--lang", "lean", "--profile", "open", *extra]
    if mode == "pipe":
        p = subprocess.run([*cmd, "-"], input=data, capture_output=True, timeout=timeout)
    elif mode == "file":
        with tempfile.NamedTemporaryFile(suffix=".ndjson", delete=False) as tf:
            tf.write(data)
            path = Path(tf.name)
        try:
            p = subprocess.run([*cmd, str(path)], capture_output=True, timeout=timeout)
        finally:
            path.unlink(missing_ok=True)
    else:
        raise ValueError(mode)
    return p


def parse_stats(stderr_text: str) -> dict[str, int]:
    m = re.search(r"\(LeanStats ([^)]+)\)", stderr_text)
    if not m:
        raise AssertionError(f"missing LeanStats in stderr: {stderr_text!r}")
    body = m.group(1)
    counts_part = body.split(" max_work_name=", 1)[0]
    return {k: int(v) for k, v in (tok.split("=", 1) for tok in counts_part.split())}


def assert_file_pipe_agree(binary, label: str, data: bytes, *, expected_rc: int,
                           reason_substr: str | None = None,
                           expected_line: int | None = None,
                           expected_attempted: str | None = None,
                           check_explain: bool = True,
                           check_leanb: bool = False):
    pf = run_lean(binary, data, mode="file")
    pp = run_lean(binary, data, mode="pipe")
    if pf.returncode != expected_rc:
        raise AssertionError((label, "file rc", pf.returncode, expected_rc, pf.stdout, pf.stderr))
    if pp.returncode != expected_rc:
        raise AssertionError((label, "pipe rc", pp.returncode, expected_rc, pp.stdout, pp.stderr))
    if pf.stderr != pp.stderr:
        raise AssertionError((label, "file vs pipe stderr mismatch", pf.stderr, pp.stderr))
    if expected_rc == 0:
        if pf.stdout.split()[:2] != pp.stdout.split()[:2]:
            raise AssertionError((label, "file vs pipe stdout mismatch", pf.stdout, pp.stdout))
    if reason_substr is not None:
        if reason_substr.encode() not in pf.stderr:
            raise AssertionError((label, "missing reason", reason_substr, pf.stderr))
    if expected_line is not None:
        want = f"line {expected_line}:".encode()
        if want not in pf.stderr:
            raise AssertionError((label, "wrong line", expected_line, pf.stderr))

    expl_f = None
    if check_explain:
        ef = run_lean(binary, data, mode="file", extra=("--explain",))
        ep = run_lean(binary, data, mode="pipe", extra=("--explain",))
        if ef.returncode != expected_rc or ep.returncode != expected_rc:
            raise AssertionError((label, "explain rc", ef.returncode, ep.returncode, expected_rc, ef.stderr, ep.stderr))
        expl_f = json.loads(ef.stdout)
        expl_p = json.loads(ep.stdout)
        # Drop timing/work noise if any, compare all semantic fields strictly
        for key in ("verdict", "checked", "line", "reason", "attempted", "root",
                    "root_type_hash", "root_proof_hash", "input_sha256", "axioms"):
            if expl_f.get(key) != expl_p.get(key):
                raise AssertionError((label, "explain file vs pipe mismatch on", key, expl_f, expl_p))
        if expected_attempted is not None and expl_f.get("attempted") != expected_attempted:
            raise AssertionError((label, "attempted mismatch", expected_attempted, expl_f))
        if expected_line is not None and expl_f.get("line") != expected_line:
            raise AssertionError((label, "explain line mismatch", expected_line, expl_f))
        if reason_substr is not None and reason_substr not in (expl_f.get("reason") or ""):
            raise AssertionError((label, "explain reason mismatch", reason_substr, expl_f))

    if check_leanb and expected_rc == 0:
        with tempfile.TemporaryDirectory() as td:
            lb = Path(td) / "out.leanb"
            conv = subprocess.run([binary, "--lang", "lean", "--emit-leanb", str(lb), "-"],
                                  input=data, capture_output=True, timeout=30)
            if conv.returncode != 0 or not lb.exists():
                raise AssertionError((label, "emit-leanb failed", conv.returncode, conv.stderr))
            chk = subprocess.run([binary, "--lang", "lean", "--profile", "open", "--explain", str(lb)],
                                 capture_output=True, timeout=30)
            if chk.returncode != 0:
                raise AssertionError((label, "check leanb failed", chk.returncode, chk.stderr))
            expl_b = json.loads(chk.stdout)
            if expl_f is not None:
                for key in ("verdict", "checked", "root", "root_type_hash", "root_proof_hash", "axioms"):
                    if expl_b.get(key) != expl_f.get(key):
                        raise AssertionError((label, "leanb vs ndjson mismatch", key, expl_b, expl_f))
    return expl_f


def build_rich_320_rows():
    """Valid 3.2.0 export exercising all entry kinds & declarations (in/str, in/num big,
    il param/succ/max/imax, ie bvar/sort/const(>8 levels)/app/lam(4 binderInfos)/forallE/
    letE(true/false)/proj/natVal/strVal(ASCII+UTF8+NUL)/byteArrayVal/mdata, axiom/def(3 hints)/
    thm/opaque/inductive)."""
    rows = [
        {"meta": {"exporter": {"name": "lean4export", "version": "3.2.0"},
                  "format": {"version": "3.2.0"},
                  "lean": {"version": "4.38.0-rc1"}}},
        # Names: plain ASCII, Unicode, embedded NUL, small num, huge >64-bit num
        {"in": 1, "str": {"pre": 0, "str": "u"}},
        {"in": 2, "str": {"pre": 0, "str": "v"}},
        {"in": 3, "str": {"pre": 0, "str": "Id"}},
        {"in": 4, "str": {"pre": 0, "str": "α"}},
        {"in": 5, "str": {"pre": 0, "str": "x"}},
        {"in": 6, "str": {"pre": 3, "num": 0}},  # placeholder replaced below
    ]
    rows[-1] = {"in": 6, "num": {"i": 0, "pre": 3}}
    rows.extend([
        {"in": 7, "num": {"i": 99999999999999999999999999999999, "pre": 3}},
        {"in": 8, "str": {"pre": 0, "str": "a\x00b"}},
        {"in": 9, "str": {"pre": 0, "str": "DefAbbrev"}},
        {"in": 10, "str": {"pre": 0, "str": "DefOpaque"}},
        {"in": 11, "str": {"pre": 0, "str": "DefRegular"}},
        {"in": 12, "str": {"pre": 0, "str": "DefWideHint"}},
        {"in": 13, "str": {"pre": 0, "str": "OpDecl"}},
        {"in": 14, "str": {"pre": 0, "str": "AxDecl"}},
        {"in": 15, "str": {"pre": 0, "str": "ThmDecl"}},
        {"in": 16, "str": {"pre": 0, "str": "Box"}},
        {"in": 17, "str": {"pre": 16, "str": "mk"}},
        {"in": 18, "str": {"pre": 16, "str": "rec"}},
        {"in": 19, "str": {"pre": 0, "str": "UseProj"}},
        {"in": 20, "str": {"pre": 0, "str": "WidePoly"}},
        {"in": 21, "str": {"pre": 0, "str": "UseWidePoly"}},
    ])
    # 12 universe parameter names for >8 levels on const
    for i in range(12):
        rows.append({"in": 22 + i, "str": {"pre": 0, "str": f"w{i}"}})

    # Levels: param, succ, max, imax
    rows.extend([
        {"il": 1, "param": 1},
        {"il": 2, "param": 2},
        {"il": 3, "succ": 0},
        {"il": 4, "succ": 1},
        {"il": 5, "max": [1, 2]},
        {"il": 6, "imax": [1, 2]},
    ])
    for i in range(12):
        rows.append({"il": 7 + i, "param": 22 + i})

    # Expressions:
    # 0: Prop = Sort 0
    # 1: Type 0 = Sort 1 (level 3 = succ 0)
    # 2: Sort u (level 1)
    # 3: Sort (succ u) (level 4)
    # 4: bvar 0
    # 5: bvar 1
    rows.extend([
        {"ie": 0, "sort": 0},
        {"ie": 1, "sort": 3},
        {"ie": 2, "sort": 1},
        {"ie": 3, "sort": 4},
        {"bvar": 0, "ie": 4},
        {"bvar": 1, "ie": 5},
        # 6: Pi (x : bvar 0), bvar 1  [actually Pi (x : α), α where α is bvar 0]
        {"forallE": {"binderInfo": "default", "body": 5, "name": 5, "type": 4}, "ie": 6},
        # 7: Pi {α : Sort u}, α -> α
        {"forallE": {"binderInfo": "implicit", "body": 6, "name": 4, "type": 2}, "ie": 7},
        # 8: fun (x : α) => x
        {"ie": 8, "lam": {"binderInfo": "default", "body": 4, "name": 5, "type": 4}},
        # 9: fun {α : Sort u} (x : α) => x
        {"ie": 9, "lam": {"binderInfo": "implicit", "body": 8, "name": 4, "type": 2}},
        # def Id.{u} : {α : Sort u} -> α -> α := fun {α} x => x  (abbrev)
        {"def": {"all": [3], "hints": "abbrev", "levelParams": [1], "name": 3,
                 "safety": "safe", "type": 7, "value": 9}},
        # 10: letE (nondep=false) : let y : Prop := Prop; Prop  (Wait: Prop : Type 0!)
        {"ie": 10, "letE": {"body": 4, "name": 5, "nondep": False, "type": 1, "value": 0}},
        # 11: letE (nondep=true)
        {"ie": 11, "letE": {"body": 4, "name": 5, "nondep": True, "type": 1, "value": 0}},
        # def DefAbbrev : Type 0 := let y := Prop; y
        {"def": {"all": [9], "hints": "abbrev", "levelParams": [], "name": 9,
                 "safety": "safe", "type": 1, "value": 10}},
        # def DefOpaque : Type 0 := let (nondep) y := Prop; y
        {"def": {"all": [10], "hints": "opaque", "levelParams": [], "name": 10,
                 "safety": "safe", "type": 1, "value": 11}},
        # def DefRegular (regular=7) : Type 0 := Prop
        {"def": {"all": [11], "hints": {"regular": 7}, "levelParams": [], "name": 11,
                 "safety": "safe", "type": 1, "value": 0}},
        # def DefWideHint (regular=4294967297 -> mod 2^32 = 1)
        {"def": {"all": [12], "hints": {"regular": 4294967297}, "levelParams": [], "name": 12,
                 "safety": "safe", "type": 1, "value": 0}},
        # opaque OpDecl : Type 0 := Prop
        {"opaque": {"all": [13], "isUnsafe": False, "levelParams": [], "name": 13,
                    "type": 1, "value": 0}},
        # 12: mdata wrapping Prop across blocks + fake keys inside data
        {"ie": 12, "mdata": {"data": {"ie": 999, "type": 999, "nested": [1, True, None, "x"]}, "expr": 0}},
        # 13: strictImplicit & instImplicit lam/forallE
        {"forallE": {"binderInfo": "strictImplicit", "body": 12, "name": 5, "type": 12}, "ie": 13},
        {"ie": 14, "lam": {"binderInfo": "instImplicit", "body": 4, "name": 5, "type": 12}},
        # axiom AxDecl : Prop
        {"axiom": {"isUnsafe": False, "levelParams": [], "name": 14, "type": 0}},
        # 15: const AxDecl
        {"const": {"name": 14, "us": []}, "ie": 15},
        # 16: app (Id.{0} Prop) AxDecl
        {"const": {"name": 3, "us": [0]}, "ie": 16},
        {"app": {"arg": 0, "fn": 16}, "ie": 17},
        {"app": {"arg": 15, "fn": 17}, "ie": 18},
        # thm ThmDecl : Prop := Id.{0} Prop AxDecl  (wait: Id.{0} : {α : Sort 0} -> α -> α; Prop : Sort 1! Use level 3 = Sort 1!)
    ])
    # Fix 16: Id.{1} : {α : Sort 1} -> α -> α; Prop : Sort 1; AxDecl : Prop -> use level 3 (Sort 1)?
    # Wait: Prop : Sort 1, so α = Prop has type Sort 1 = Sort (succ 0), and x : Prop has type α = Prop!
    # Id.{u} has α : Sort u, so for α = Prop : Sort 1 we need u = 1 = level 3 (succ 0)!
    #Wait: Id.{0} has α : Sort 0 = Prop; AxDecl : Prop is an element of α only if α : Prop!
    # Let's make axiom AxP : Prop (14), and axiom AxHP : AxP!
    # Simpler: Id.{1} Prop Prop -> has type Prop? No, Prop : Type 0! So Id.{2} Type 0 Prop : Type 0!
    # Even simpler: axiom P : Prop (name 14, type 0=Prop); axiom hp : P (name 6, type const P);
    # then Id.{0} P hp : P!
    rows = rows[:-5]
    rows.extend([
        {"axiom": {"isUnsafe": False, "levelParams": [], "name": 14, "type": 0}},
        {"const": {"name": 14, "us": []}, "ie": 15},
        {"axiom": {"isUnsafe": False, "levelParams": [], "name": 6, "type": 15}},
        {"const": {"name": 6, "us": []}, "ie": 16},
        {"const": {"name": 3, "us": [0]}, "ie": 17},
        {"app": {"arg": 15, "fn": 17}, "ie": 18},
        {"app": {"arg": 16, "fn": 18}, "ie": 19},
        # mdata wrapping 19
        {"ie": 20, "mdata": {"data": {"tag": "proof", "value": 999}, "expr": 19}},
        {"thm": {"all": [15], "levelParams": [], "name": 15, "type": 15, "value": 20}},
        # WidePoly with 12 universe parameters -> tests const with >8 levels!
        {"axiom": {"isUnsafe": False, "levelParams": list(range(22, 34)), "name": 20, "type": 15}},
        {"const": {"name": 20, "us": list(range(7, 19))}, "ie": 21},
        {"thm": {"all": [21], "levelParams": list(range(22, 34)), "name": 21, "type": 15, "value": 21}},
        # Unused literal entries (natVal, strVal plain + unicode + NUL, byteArrayVal) — reader must validate & accept!
        {"ie": 22, "natVal": "0"},
        {"ie": 23, "natVal": "123456789012345678901234567890"},
        {"ie": 24, "strVal": "plainAscii"},
        {"ie": 25, "strVal": "λ\x00\n\"\\"},
        {"ie": 26, "byteArrayVal": ""},
        {"ie": 27, "byteArrayVal": "00ff0a"},
        # Name with huge number component & embedded NUL used as axiom name
        {"axiom": {"isUnsafe": False, "levelParams": [], "name": 7, "type": 15}},
        {"axiom": {"isUnsafe": False, "levelParams": [], "name": 8, "type": 15}},
    ])
    return rows


def test_rich_representations(binary):
    rows = build_rich_320_rows()
    canon = encode_rows(rows)
    rev = encode_rows([reverse_keys(r) for r in rows])
    rot = encode_rows([rotate_keys(r, 1) for r in rows])
    ws = b"".join(
        b"  \t" + json.dumps(rotate_keys(r, 2), separators=(" , ", " : "), ensure_ascii=False).encode("utf-8") + b" \t\r\n"
        for r in rows
    )
    esc = b"".join(escape_first_key_char(json.dumps(r, separators=(",", ":"), ensure_ascii=False).encode("utf-8")) + b"\n" for r in rows)

    ref = assert_file_pipe_agree(binary, "rich canonical", canon, expected_rc=0, check_leanb=True)
    for label, payload in (("rich reversed keys", rev), ("rich rotated keys", rot),
                           ("rich whitespace CRLF", ws), ("rich escaped keys", esc)):
        got = assert_file_pipe_agree(binary, label, payload, expected_rc=0, check_leanb=True)
        for key in ("verdict", "checked", "root", "root_type_hash", "root_proof_hash", "axioms"):
            if got.get(key) != ref.get(key):
                raise AssertionError((label, "semantic mismatch vs canonical", key, got, ref))
    print("PASS rich 3.2.0 export: canonical, reversed, rotated, whitespace/CRLF, escaped keys (file/pipe/explain/leanb)")


def test_sparse_and_64bit_ids(binary):
    rows = build_rich_320_rows()
    # Remap in, il, ie IDs with sparse gaps, 64-bit >2^32, INT64_MAX, and non-monotonic order!
    BIG = (1 << 33) + 7
    HUGE = (1 << 63) - 1  # INT64_MAX

    in_map = {0: 0}
    il_map = {0: 0}
    ie_map = {}

    def map_in(k): return in_map[k]
    def map_il(k): return il_map[k]
    def map_ie(k): return ie_map[k]

    # Pre-assign quirky sparse 64-bit IDs (some descending, one INT64_MAX)
    in_ids = [r["in"] for r in rows if "in" in r]
    il_ids = [r["il"] for r in rows if "il" in r]
    ie_ids = [r["ie"] for r in rows if "ie" in r]
    for idx, k in enumerate(in_ids):
        in_map[k] = HUGE if idx == 2 else (BIG + 10000 - idx * 3 if idx >= 4 else k + 10)
    for idx, k in enumerate(il_ids):
        il_map[k] = HUGE - 1 if idx == 1 else (BIG + idx * 17 + 5)
    for idx, k in enumerate(ie_ids):
        ie_map[k] = HUGE if idx == 5 else (BIG + 50000 - idx * 11 if idx >= 3 else k + 7)

    def remap(r):
        if "meta" in r:
            return r
        if "in" in r:
            d = {"in": map_in(r["in"])}
            if "str" in r:
                d["str"] = {"pre": map_in(r["str"]["pre"]), "str": r["str"]["str"]}
            else:
                d["num"] = {"pre": map_in(r["num"]["pre"]), "i": r["num"]["i"]}
            return d
        if "il" in r:
            d = {"il": map_il(r["il"])}
            if "param" in r: d["param"] = map_in(r["param"])
            elif "succ" in r: d["succ"] = map_il(r["succ"])
            elif "max" in r: d["max"] = [map_il(x) for x in r["max"]]
            elif "imax" in r: d["imax"] = [map_il(x) for x in r["imax"]]
            return d
        if "ie" in r:
            d = {"ie": map_ie(r["ie"])}
            if "bvar" in r: d["bvar"] = r["bvar"]
            elif "sort" in r: d["sort"] = map_il(r["sort"])
            elif "const" in r: d["const"] = {"name": map_in(r["const"]["name"]), "us": [map_il(x) for x in r["const"]["us"]]}
            elif "app" in r: d["app"] = {"fn": map_ie(r["app"]["fn"]), "arg": map_ie(r["app"]["arg"])}
            elif "lam" in r:
                v = r["lam"]
                d["lam"] = {"name": map_in(v["name"]), "type": map_ie(v["type"]), "body": map_ie(v["body"]), "binderInfo": v["binderInfo"]}
            elif "forallE" in r:
                v = r["forallE"]
                d["forallE"] = {"name": map_in(v["name"]), "type": map_ie(v["type"]), "body": map_ie(v["body"]), "binderInfo": v["binderInfo"]}
            elif "letE" in r:
                v = r["letE"]
                d["letE"] = {"name": map_in(v["name"]), "type": map_ie(v["type"]), "value": map_ie(v["value"]), "body": map_ie(v["body"]), "nondep": v["nondep"]}
            elif "proj" in r:
                v = r["proj"]
                d["proj"] = {"typeName": map_in(v["typeName"]), "idx": v["idx"], "struct": map_ie(v["struct"])}
            elif "mdata" in r:
                d["mdata"] = {"data": r["mdata"]["data"], "expr": map_ie(r["mdata"]["expr"])}
            elif "natVal" in r: d["natVal"] = r["natVal"]
            elif "strVal" in r: d["strVal"] = r["strVal"]
            elif "byteArrayVal" in r: d["byteArrayVal"] = r["byteArrayVal"]
            return d
        kind, body = next(iter(r.items()))
        b = dict(body)
        b["name"] = map_in(b["name"])
        b["levelParams"] = [map_in(x) for x in b["levelParams"]]
        b["type"] = map_ie(b["type"])
        if "value" in b: b["value"] = map_ie(b["value"])
        if "all" in b: b["all"] = [map_in(x) for x in b["all"]]
        return {kind: b}

    ref = assert_file_pipe_agree(binary, "sparse ref", encode_rows(rows), expected_rc=0)
    sparse_rows = [remap(r) for r in rows]
    for label, transform in (("sparse 64-bit canonical", lambda x: x),
                             ("sparse 64-bit reversed", reverse_keys)):
        got = assert_file_pipe_agree(binary, label, encode_rows([transform(r) for r in sparse_rows]),
                                     expected_rc=0, check_leanb=True)
        for key in ("verdict", "checked", "root", "root_type_hash", "root_proof_hash"):
            if got.get(key) != ref.get(key):
                raise AssertionError((label, key, got, ref))
    print("PASS sparse & 64-bit odd IDs (up to INT64_MAX, non-monotonic, reversed keys, file/pipe/leanb)")


def test_late_use_after_gc_and_bounded_liveness(binary):
    """Build ~360k DISTINCT block-local exprs across 900 blocks to force GC passes,
    with an early expression (and mdata alias) cited only in the very last block.
    Check acceptance AND bounded final `terms` on seekable files for canonical,
    reordered, sparse-64bit, and mdata variants!"""
    def make_doc(*, mode: str):
        lines = [
            b'{"meta":{"format":{"version":"3.2.0"},"lean":{"version":"4.38.0-rc1"}}}\n',
            b'{"in":1,"str":{"pre":0,"str":"P"}}\n',
            b'{"in":2,"str":{"pre":0,"str":"hp"}}\n',
            b'{"in":3,"str":{"pre":0,"str":"idA"}}\n',
            b'{"in":4,"str":{"pre":0,"str":"idB"}}\n',
            b'{"in":5,"str":{"pre":0,"str":"x"}}\n',
            b'{"ie":0,"sort":0}\n',
            b'{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}\n',
            b'{"const":{"name":1,"us":[]},"ie":1}\n',
            b'{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}\n',
            b'{"const":{"name":2,"us":[]},"ie":2}\n',
            b'{"bvar":0,"ie":3}\n',
            b'{"forallE":{"binderInfo":"default","body":1,"name":5,"type":1},"ie":4}\n',
            b'{"ie":5,"lam":{"binderInfo":"default","body":3,"name":5,"type":1}}\n',
            b'{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":4,"value":5}}\n',
            b'{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":4,"value":5}}\n',
            b'{"const":{"name":3,"us":[]},"ie":6}\n',
            b'{"const":{"name":4,"us":[]},"ie":7}\n',
        ]
        # Early expression ie=8 (or mdata ie=9) cited ONLY at the final theorem!
        early_ref = 8
        lines.append(b'{"app":{"arg":2,"fn":6},"ie":8}\n')
        next_ie = 9
        if mode == "mdata":
            lines.append(b'{"ie":9,"mdata":{"data":{"ie":999,"type":999,"fn":999},"expr":8}}\n')
            early_ref = 9
            next_ie = 10
        next_in = 6
        # Create 900 blocks * ~400 DISTINCT block-local apps = ~360,000 UNIQUE exprs!
        # Encode block index b in 10 bits of (idA/idB) apps at the base of the chain so
        # hash-consing never merges chains across blocks, guaranteeing GC triggers!
        gap_applied = False
        for b in range(900):
            nid = next_in
            next_in += 1
            lines.append(f'{{"in":{nid},"str":{{"pre":0,"str":"t{b}"}}}}\n'.encode())
            if mode == "sparse" and b == 2 and not gap_applied:
                next_ie = (1 << 33) + 100
                gap_applied = True
            cur = 2  # hp : P
            for bit in range(10):
                fn = 7 if ((b >> bit) & 1) else 6
                eid = next_ie
                next_ie += 1
                if mode == "reordered":
                    lines.append(f'{{"ie":{eid},"app":{{"fn":{fn},"arg":{cur}}}}}\n'.encode())
                else:
                    lines.append(f'{{"app":{{"arg":{cur},"fn":{fn}}},"ie":{eid}}}\n'.encode())
                cur = eid
            for _ in range(390):
                eid = next_ie
                next_ie += 1
                if mode == "reordered":
                    lines.append(f'{{"ie":{eid},"app":{{"fn":6,"arg":{cur}}}}}\n'.encode())
                else:
                    lines.append(f'{{"app":{{"arg":{cur},"fn":6}},"ie":{eid}}}\n'.encode())
                cur = eid
            if mode == "reordered":
                lines.append(f'{{"thm":{{"value":{cur},"type":1,"name":{nid},"levelParams":[],"all":[{nid}]}}}}\n'.encode())
            else:
                lines.append(f'{{"thm":{{"all":[{nid}],"levelParams":[],"name":{nid},"type":1,"value":{cur}}}}}\n'.encode())
        # Final theorem cites early_ref (created 900 blocks ago, before GC!)
        final_n = next_in
        lines.append(f'{{"in":{final_n},"str":{{"pre":0,"str":"finalLate"}}}}\n'.encode())
        lines.append(f'{{"thm":{{"all":[{final_n}],"levelParams":[],"name":{final_n},"type":1,"value":{early_ref}}}}}\n'.encode())
        return b"".join(lines)

    for mode in ("canonical", "reordered", "sparse", "mdata"):
        data = make_doc(mode=mode)
        pf = run_lean(binary, data, mode="file", extra=("--emit-runtime-stats",), timeout=60)
        pp = run_lean(binary, data, mode="pipe", extra=("--emit-runtime-stats",), timeout=60)
        if pf.returncode != 0 or pp.returncode != 0:
            raise AssertionError((mode, pf.returncode, pp.returncode, pf.stderr, pp.stderr))
        st_f = parse_stats(pf.stderr.decode())
        st_p = parse_stats(pp.stderr.decode())
        if st_f["declarations"] != 905 or st_p["declarations"] != 905:
            raise AssertionError((mode, "decl count", st_f, st_p))
        if st_f["collections"] < 1:
            raise AssertionError((mode, "test failed to trigger GC!", st_f))
        # On seekable file, liveness MUST forget the ~360k block-local apps!
        # Without liveness, pipe keeps >350,000 terms; with liveness, file keeps <200,000!
        if st_f["terms"] > 200000:
            raise AssertionError((mode, "seekable liveness failed to bound terms!", st_f, st_p))
        print(f"PASS late-use-after-GC [{mode}]: file terms={st_f['terms']} (gc={st_f['collections']}) vs pipe terms={st_p['terms']}")


def test_malformed_and_diagnostics(binary):
    base = [
        {"meta": {"format": {"version": "3.2.0"}, "lean": {"version": "4.38.0-rc1"}}},
        {"in": 1, "str": {"pre": 0, "str": "P"}},
        {"in": 2, "str": {"pre": 0, "str": "hp"}},
        {"ie": 0, "sort": 0},
        {"axiom": {"isUnsafe": False, "levelParams": [], "name": 1, "type": 0}},
        {"const": {"name": 1, "us": []}, "ie": 1},
    ]
    prefix = encode_rows(base)

    # (label, raw_bytes, expected_rc, reason_substr, expected_line, expected_attempted)
    cases = [
        ("leading zero ie", prefix + b'{"ie":01,"sort":0}\n', 1, "malformed JSON", 7, None),
        ("leading zero bvar", prefix + b'{"bvar":00,"ie":2}\n', 1, "malformed JSON", 7, None),
        ("leading zero ref", prefix + b'{"app":{"arg":00,"fn":1},"ie":2}\n', 1, "malformed JSON", 7, None),
        ("float id", prefix + b'{"ie":2.0,"sort":0}\n', 1, "malformed export", 7, None),
        ("exp id", prefix + b'{"ie":2e0,"sort":0}\n', 1, "malformed export", 7, None),
        ("exp ref", prefix + b'{"app":{"arg":1e0,"fn":1},"ie":2}\n', 1, "unknown or forward reference", 7, None),
        ("negative id", prefix + b'{"ie":-2,"sort":0}\n', 1, "malformed export", 7, None),
        ("negative ref", prefix + b'{"app":{"arg":-1,"fn":1},"ie":2}\n', 1, "unknown or forward reference", 7, None),
        ("int64_max+1 ie", prefix + b'{"ie":9223372036854775808,"sort":0}\n', 1, "malformed export", 7, None),
        ("bvar UINT32_MAX", prefix + b'{"bvar":4294967295,"ie":2}\n', 1, "malformed export", 7, None),
        ("trailing garbage", prefix + b'{"bvar":0,"ie":2} x\n', 1, "malformed JSON", 7, None),
        ("trailing comma", prefix + b'{"bvar":0,"ie":2,}\n', 1, "malformed JSON", 7, None),
        ("raw NUL in str", prefix + b'{"in":3,"str":{"pre":0,"str":"a\x00b"}}\n', 1, "malformed JSON", 7, None),
        ("invalid UTF-8", prefix + b'{"in":3,"str":{"pre":0,"str":"\xff"}}\n', 1, "malformed JSON", 7, None),
        ("overlong UTF-8", prefix + b'{"in":3,"str":{"pre":0,"str":"\xc0\xaf"}}\n', 1, "malformed JSON", 7, None),
        ("unpaired surrogate", prefix + b'{"in":3,"str":{"pre":0,"str":"\\ud800"}}\n', 1, "malformed JSON", 7, None),
        ("dup key in app", prefix + b'{"app":{"arg":1,"fn":1,"arg":1},"ie":2}\n', 1, "malformed export", 7, None),
        ("dup key in ie", prefix + b'{"ie":2,"ie":2,"sort":0}\n', 1, "malformed export", 7, None),
        ("dup key in thm", prefix + b'{"thm":{"all":[2],"levelParams":[],"name":2,"type":1,"value":1,"value":1}}\n', 1, "malformed export", 7, None),
        ("unknown field app", prefix + b'{"app":{"arg":1,"fn":1,"extra":0},"ie":2}\n', 2, "unknown field", 7, None),
        ("unknown field thm", prefix + b'{"thm":{"all":[2],"levelParams":[],"name":2,"type":1,"value":1,"extra":0}}\n', 2, "unknown field", 7, None),
        ("unknown field def", prefix + b'{"def":{"all":[2],"hints":"abbrev","levelParams":[],"name":2,"safety":"safe","type":1,"value":1,"extra":0}}\n', 2, "unknown field", 7, None),
        ("missing field def", prefix + b'{"def":{"all":[2],"hints":"abbrev","name":2,"safety":"safe","type":1,"value":1}}\n', 1, "malformed export", 7, None),
        ("bad binderInfo", prefix + b'{"ie":2,"lam":{"binderInfo":"other","body":1,"name":1,"type":1}}\n', 1, "malformed export", 7, None),
        ("bad safety", prefix + b'{"def":{"all":[2],"hints":"abbrev","levelParams":[],"name":2,"safety":"bogus","type":1,"value":1}}\n', 1, "malformed export", 7, None),
        ("bad hints", prefix + b'{"def":{"all":[2],"hints":"bogus","levelParams":[],"name":2,"safety":"safe","type":1,"value":1}}\n', 1, "malformed export", 7, None),
        ("bad hints obj", prefix + b'{"def":{"all":[2],"hints":{"regular":1,"extra":2},"levelParams":[],"name":2,"safety":"safe","type":1,"value":1}}\n', 2, "unknown field", 7, None),
        ("opaque missing isUnsafe in 3.2", prefix + b'{"opaque":{"all":[2],"levelParams":[],"name":2,"type":1,"value":1}}\n', 1, "malformed export", 7, None),
        ("dup ie ID", prefix + b'{"ie":1,"sort":0}\n', 1, "malformed export", 7, None),
        ("self ref ie", prefix + b'{"app":{"arg":2,"fn":1},"ie":2}\n', 1, "unknown or forward reference", 7, None),
        ("forward ref ie", prefix + b'{"app":{"arg":99,"fn":1},"ie":2}\n', 1, "unknown or forward reference", 7, None),
        ("bad thm value sets attempted (canon)",
         prefix + b'{"thm":{"all":[2],"levelParams":[],"name":2,"type":1,"value":999}}\n',
         1, "unknown or forward reference", 7, "hp"),
        ("bad thm value sets attempted (reordered)",
         prefix + b'{"thm":{"value":999,"type":1,"name":2,"levelParams":[],"all":[2]}}\n',
         1, "unknown or forward reference", 7, "hp"),
        ("unsupported header + eof",
         b'{"meta":{"format":{"version":"9.9.9"}}}\n', 2, "export version", 1, None),
        ("unsupported header + record",
         b'{"meta":{"format":{"version":"9.9.9"}}}\n{"ie":0,"sort":0}\n', 2, "export version", 1, None),
        ("unsupported header + second header",
         b'{"meta":{"format":{"version":"9.9.9"}}}\n{"meta":{"format":{"version":"3.2.0"}}}\n',
         1, "malformed export", 2, None),
    ]
    for label, data, rc, reason, line, attempted in cases:
        assert_file_pipe_agree(binary, label, data, expected_rc=rc,
                               reason_substr=reason, expected_line=line,
                               expected_attempted=attempted)

    # Interactive open pipe: must refuse bad reference immediately without EOF!
    with subprocess.Popen([binary, "--lang", "lean", "--profile", "open", "--explain", "-"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          bufsize=0) as p:
        try:
            p.stdin.write(prefix + b'{"ie":2,"app":{"fn":999,"arg":1}}\n')
            rc = p.wait(timeout=15)
            out = json.loads(p.stdout.read())
            if rc != 1 or out.get("checked") != 1 or out.get("line") != 7:
                raise AssertionError(("open pipe interactive refusal", rc, out))
        finally:
            if p.poll() is None:
                p.kill()
    print(f"PASS {len(cases)} malformed/diagnostic controls + interactive open pipe")


def make_oracle_bytes(data: bytes) -> bytes:
    """Prepend a single ASCII space to every non-empty line so the canonical fast
    path is bypassed and 100% of lines execute via cetta_json_direct_v1_parse."""
    out = bytearray()
    for line in data.splitlines(keepends=True):
        if line in (b"\n", b"\r\n"):
            out.extend(line)
        else:
            out.extend(b" ")
            out.extend(line)
    return bytes(out)


def assert_matches_oracle(binary, label: str, data: bytes):
    """Assert exact verdict, exit code, reason, line, attempted, and root-hash
    parity between raw file, raw true pipe, and the leading-space JSON oracle."""
    oracle = make_oracle_bytes(data)
    pf = run_lean(binary, data, mode="file", extra=("--explain",))
    pp = run_lean(binary, data, mode="pipe", extra=("--explain",))
    po = run_lean(binary, oracle, mode="file", extra=("--explain",))
    if not (pf.returncode == pp.returncode == po.returncode):
        raise AssertionError((label, "rc mismatch vs oracle",
                              pf.returncode, pp.returncode, po.returncode,
                              pf.stdout, pp.stdout, po.stdout,
                              pf.stderr, pp.stderr, po.stderr))
    if pf.stdout and pp.stdout and po.stdout:
        jf = json.loads(pf.stdout)
        jp = json.loads(pp.stdout)
        jo = json.loads(po.stdout)
        for k in ("verdict", "line", "checked", "decl_count", "root",
                  "root_type_hash", "root_proof_hash", "reason", "attempted"):
            if not (jf.get(k) == jp.get(k) == jo.get(k)):
                raise AssertionError((label, f"field {k!r} mismatch vs oracle", jf, jp, jo))
        if jf.get("verdict") == "accepted":
            expected_sha = hashlib.sha256(data).hexdigest()
            if not (jf.get("input_sha256") == jp.get("input_sha256") == expected_sha):
                raise AssertionError((label, "input_sha256 mismatch", expected_sha, jf, jp))


def test_last_short_read(binary):
    """The final read may start with a complete record and end without LF."""
    prefix = encode_rows([
        {"meta": {"format": {"version": "3.2.0"}, "lean": {"version": "4.38.0-rc1"}}},
        {"in": 1, "str": {"pre": 0, "str": "x"}},
        {"ie": 0, "sort": 0},
        {"axiom": {"isUnsafe": False, "levelParams": [], "name": 1, "type": 0}},
    ])
    fill = b'{"bvar":0,"ie":1}'
    pad = 262144 - len(fill) - len(prefix) - 1
    base = prefix + fill + b" " * pad + b"\n"
    assert len(base) == 262144
    seen = 0
    for row in (b'{"app":{"arg":0,"fn":1},"ie":2}',
                b'{"ie":2,"lam":{"binderInfo":"default","body":1,"name":1,"type":0}}',
                b'{"forallE":{"binderInfo":"strictImplicit","body":1,"name":1,"type":0},"ie":2}'):
        for ending in (b"", b"\r", b"\n", b"\r\n"):
            data = base + row + ending
            assert_matches_oracle(binary, f"last row {row[:11]!r} {ending!r}", data)
            checked = run_lean(binary, data, mode="file", extra=("--explain",))
            assert checked.returncode == 0 and json.loads(checked.stdout)["checked"] == 1
            seen += 1
    print(f"PASS {seen} short final reads aligned at the input boundary")


def test_truncation_sweep_and_buffer_boundaries(binary):
    """Test every byte-length truncation across all canonical fast-path forms
    AND shift canonical lines across the 256 KiB READ_SIZE / 128 B guard boundary."""
    prefix = encode_rows([
        {"meta": {"format": {"version": "3.2.0"}, "lean": {"version": "4.38.0-rc1"}}},
        {"in": 1, "str": {"pre": 0, "str": "P"}},
        {"in": 2, "str": {"pre": 0, "str": "idP"}},
        {"in": 3, "str": {"pre": 0, "str": "x"}},
        {"in": 4, "str": {"pre": 0, "str": "hp"}},
        {"il": 1, "param": 3},
        {"ie": 0, "sort": 0},
        {"axiom": {"isUnsafe": False, "levelParams": [], "name": 1, "type": 0}},
        {"const": {"name": 1, "us": []}, "ie": 1},
        {"axiom": {"isUnsafe": False, "levelParams": [], "name": 4, "type": 1}},
        {"const": {"name": 4, "us": []}, "ie": 2},
        {"forallE": {"binderInfo": "default", "body": 1, "name": 3, "type": 1}, "ie": 3},
        {"axiom": {"isUnsafe": False, "levelParams": [], "name": 2, "type": 3}},
        {"const": {"name": 2, "us": []}, "ie": 4},
        {"bvar": 0, "ie": 5},
    ])
    canonical_lines = [
        ("param", b'{"il":2,"param":1}\n'),
        ("succ", b'{"il":2,"succ":1}\n'),
        ("max", b'{"il":2,"max":[0,1]}\n'),
        ("imax", b'{"il":9223372036854775807,"imax":[1,0]}\n'),
        ("app", b'{"app":{"arg":2,"fn":4},"ie":6}\n'),
        ("lam", b'{"ie":6,"lam":{"binderInfo":"strictImplicit","body":5,"name":3,"type":1}}\n'),
        ("forallE", b'{"forallE":{"binderInfo":"instImplicit","body":1,"name":3,"type":1},"ie":6}\n'),
        ("in_str", b'{"in":5,"str":{"pre":1,"str":"hello_world"}}\n'),
        ("in_num", b'{"in":5,"num":{"i":123456789012345678901234567890,"pre":1}}\n'),
        ("const", b'{"const":{"name":1,"us":[0,1]},"ie":6}\n'),
        ("letE", b'{"ie":6,"letE":{"body":5,"name":3,"nondep":false,"type":1,"value":2}}\n'),
        ("thm", b'{"thm":{"all":[5],"levelParams":[],"name":5,"type":1,"value":2}}\n'),
        ("def", b'{"def":{"all":[5],"hints":{"regular":42},"levelParams":[],"name":5,"safety":"safe","type":1,"value":2}}\n'),
    ]
    # Add name 5 for thm/def prefix
    prefix_n5 = prefix + b'{"in":5,"str":{"pre":0,"str":"d5"}}\n'
    trunc_checks = 0
    for kind, line in canonical_lines:
        base = prefix_n5 if kind in ("thm", "def") else prefix
        # Every single byte prefix 1..len(line) plus CRLF split (\r without \n)
        for cut in range(1, len(line) + 1):
            sample = base + line[:cut]
            assert_matches_oracle(binary, f"trunc[{kind}:{cut}]", sample)
            trunc_checks += 1
        crlf_cut = base + line[:-1] + b"\r"
        assert_matches_oracle(binary, f"trunc[{kind}:cr-only]", crlf_cut)
        trunc_checks += 1

    # Buffer & guard boundary sweep around READ_SIZE=262144 and READ_GUARD=128:
    # Build a valid export whose lines straddle safe_end (262144-128) and 262144.
    pad_lines = [prefix]
    next_ie = 6
    target_bytes = 262144 - 160
    cur_len = len(prefix)
    while cur_len < target_bytes:
        l = f'{{"app":{{"arg":2,"fn":4}},"ie":{next_ie}}}\n'.encode()
        pad_lines.append(l)
        cur_len += len(l)
        next_ie += 1
    base_pad = b"".join(pad_lines)
    boundary_checks = 0
    for extra_len in (0, 1, 7, 15, 29, 31, 32, 33, 60, 63, 64, 95, 110, 120, 127, 128, 129, 140, 159, 160, 161, 175):
        # Adjust exact offset using a valid in:str padding entry before the boundary records
        s_pad = "a" * extra_len
        chunk = bytearray(base_pad)
        chunk.extend(f'{{"in":5,"str":{{"pre":0,"str":"{s_pad}"}}}}\n'.encode())
        # Put a maximum across the boundary independently of the other shapes.
        level = b'{"il":9223372036854775807,"imax":[1,0]}\r\n'
        assert_matches_oracle(binary, f"level-boundary[+{extra_len}]", bytes(chunk) + level)
        boundary_checks += 1
        # Place all key canonical shapes right across safe_end and 262144
        chunk.extend(f'{{"app":{{"arg":2,"fn":4}},"ie":{next_ie}}}\n'.encode())
        chunk.extend(f'{{"ie":{next_ie+1},"lam":{{"binderInfo":"strictImplicit","body":5,"name":3,"type":1}}}}\n'.encode())
        chunk.extend(f'{{"forallE":{{"binderInfo":"instImplicit","body":1,"name":3,"type":1}},"ie":{next_ie+2}}}\n'.encode())
        chunk.extend(f'{{"in":6,"str":{{"pre":0,"str":"boundaryThm"}}}}\n'.encode())
        chunk.extend(f'{{"thm":{{"all":[6],"levelParams":[],"name":6,"type":1,"value":{next_ie}}}}}\n'.encode())
        data = bytes(chunk)
        assert_matches_oracle(binary, f"boundary[+{extra_len}]", data)
        # Also test non-newline-terminated EOF right past 262144
        assert_matches_oracle(binary, f"boundary-noeol[+{extra_len}]", data[:-1])
        boundary_checks += 2
    print(f"PASS truncation sweep ({trunc_checks} byte cuts) + 256KiB/128B guard boundary ({boundary_checks} cases)")


def test_rich_mutation_and_utf8_integer_parity(binary):
    """Exhaustive mutation parity, integer boundary/overflow matrix, and bad UTF-8
    / escape / control-char controls against the leading-space JSON oracle."""
    prefix = encode_rows([
        {"meta": {"format": {"version": "3.2.0"}, "lean": {"version": "4.38.0-rc1"}}},
        {"in": 1, "str": {"pre": 0, "str": "P"}},
        {"in": 2, "str": {"pre": 0, "str": "hp"}},
        {"in": 3, "str": {"pre": 0, "str": "x"}},
        {"in": 4, "str": {"pre": 0, "str": "d"}},
        {"ie": 0, "sort": 0},
        {"axiom": {"isUnsafe": False, "levelParams": [], "name": 1, "type": 0}},
        {"const": {"name": 1, "us": []}, "ie": 1},
        {"axiom": {"isUnsafe": False, "levelParams": [], "name": 2, "type": 1}},
        {"const": {"name": 2, "us": []}, "ie": 2},
        {"bvar": 0, "ie": 3},
    ])

    mutations = [
        # Integer boundary / overflow matrix on scan_u32_fast (1..11+ digits) and scan_u63
        ("param-forward", b'{"il":1,"param":5}\n'),
        ("level-duplicate", b'{"il":0,"succ":0}\n'),
        ("level-overflow", b'{"il":9223372036854775808,"succ":0}\n'),
        ("level-trailing", b'{"il":1,"succ":0}{}\n'),
        ("max-leading-zero", b'{"il":1,"max":[00,0]}\n'),
        ("max-repeated-key", b'{"il":1,"max":[0,0],"max":[0,0]}\n'),
        ("max-long", b'{"il":1,"max":[0,0,1]}\n'),
        ("imax-short", b'{"il":1,"imax":[0]}\n'),
        ("imax-right-forward", b'{"il":1,"imax":[0,1]}\n'),
        ("imax-no-terminator", b'{"il":1,"imax":[0,0]}'),
        ("id=9", b'{"ie":9,"sort":0}\n'),
        ("id=10", b'{"ie":10,"sort":0}\n'),
        ("id=999", b'{"ie":999,"sort":0}\n'),
        ("id=1000", b'{"ie":1000,"sort":0}\n'),
        ("id=9999", b'{"ie":9999,"sort":0}\n'),
        ("id=10000", b'{"ie":10000,"sort":0}\n'),
        ("id=9999999", b'{"ie":9999999,"sort":0}\n'),
        ("id=10000000", b'{"ie":10000000,"sort":0}\n'),
        ("id=99999999", b'{"ie":99999999,"sort":0}\n'),
        ("id=100000000", b'{"ie":100000000,"sort":0}\n'),
        ("id=4294967294", b'{"ie":4294967294,"sort":0}\n'),
        ("id=UINT32_MAX", b'{"ie":4294967295,"sort":0}\n'),
        ("id=UINT32_MAX+1", b'{"ie":4294967296,"sort":0}\n'),
        ("id=42949672950", b'{"ie":42949672950,"sort":0}\n'),
        ("id=INT64_MAX", b'{"ie":9223372036854775807,"sort":0}\n'),
        ("id=INT64_MAX+1", b'{"ie":9223372036854775808,"sort":0}\n'),
        ("id=UINT64_MAX", b'{"ie":18446744073709551615,"sort":0}\n'),
        ("id=2^64", b'{"ie":18446744073709551616,"sort":0}\n'),
        ("id=-0", b'{"ie":-0,"sort":0}\n'),
        ("id=-1", b'{"ie":-1,"sort":0}\n'),
        ("id=00", b'{"ie":00,"sort":0}\n'),
        ("id=01", b'{"ie":01,"sort":0}\n'),
        ("app_id_u32max", b'{"app":{"arg":2,"fn":2},"ie":4294967295}\n'),
        ("app_id_u32max+1", b'{"app":{"arg":2,"fn":2},"ie":4294967296}\n'),
        ("app_ref_u32max+1", b'{"app":{"arg":4294967296,"fn":2},"ie":4}\n'),
        ("app_digit_8_2_fallback", b'{"app":{"arg":2,"fn":2},"ie":8282}\n'),
        ("app_8digits_89", b'{"app":{"arg":2,"fn":2},"ie":89123456}\n'),
        ("in_num_zero", b'{"in":5,"num":{"i":0,"pre":1}}\n'),
        ("in_num_lead0", b'{"in":5,"num":{"i":01,"pre":1}}\n'),
        ("in_num_neg", b'{"in":5,"num":{"i":-5,"pre":1}}\n'),
        ("in_num_2_64", b'{"in":5,"num":{"i":18446744073709551616,"pre":1}}\n'),
        ("in_num_1e5", b'{"in":5,"num":{"i":1e5,"pre":1}}\n'),
        # def hints.regular > UINT64_MAX (mod 2^32 parity!)
        ("def_regular_0", b'{"def":{"all":[4],"hints":{"regular":0},"levelParams":[],"name":4,"safety":"safe","type":1,"value":2}}\n'),
        ("def_regular_lead0", b'{"def":{"all":[4],"hints":{"regular":01},"levelParams":[],"name":4,"safety":"safe","type":1,"value":2}}\n'),
        ("def_regular_neg", b'{"def":{"all":[4],"hints":{"regular":-1},"levelParams":[],"name":4,"safety":"safe","type":1,"value":2}}\n'),
        ("def_regular_2_64+7", b'{"def":{"all":[4],"hints":{"regular":18446744073709551623},"levelParams":[],"name":4,"safety":"safe","type":1,"value":2}}\n'),
        ("def_regular_10_40", b'{"def":{"all":[4],"hints":{"regular":10000000000000000000000000000000000000007},"levelParams":[],"name":4,"safety":"safe","type":1,"value":2}}\n'),
        ("def_hints_abbrev", b'{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":1,"value":2}}\n'),
        ("def_hints_opaque", b'{"def":{"all":[4],"hints":"opaque","levelParams":[],"name":4,"safety":"safe","type":1,"value":2}}\n'),
        ("def_unsafe", b'{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"unsafe","type":1,"value":2}}\n'),
        ("def_partial", b'{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"partial","type":1,"value":2}}\n'),
        # Canonical mutations (trailing spaces, extra/missing/dup keys, bad values)
        ("app_extra_key", b'{"app":{"arg":2,"fn":2,"z":1},"ie":4}\n'),
        ("app_missing_fn", b'{"app":{"arg":2},"ie":4}\n'),
        ("app_str_arg", b'{"app":{"arg":"2","fn":2},"ie":4}\n'),
        ("app_trail_sp", b'{"app":{"arg":2,"fn":2},"ie":4}   \n'),
        ("lam_bad_bi", b'{"ie":4,"lam":{"binderInfo":"defaultX","body":3,"name":3,"type":1}}\n'),
        ("lam_extra", b'{"ie":4,"lam":{"binderInfo":"default","body":3,"name":3,"type":1,"x":0}}\n'),
        ("forallE_bad_bi", b'{"forallE":{"binderInfo":"imp","body":1,"name":3,"type":1},"ie":4}\n'),
        ("letE_nondep_str", b'{"ie":4,"letE":{"body":3,"name":3,"nondep":"true","type":1,"value":2}}\n'),
        ("letE_nondep_true", b'{"ie":4,"letE":{"body":3,"name":3,"nondep":true,"type":1,"value":2}}\n'),
        ("const_us_bad", b'{"const":{"name":1,"us":[0,] },"ie":4}\n'),
        ("const_us_fwd", b'{"const":{"name":1,"us":[99]},"ie":4}\n'),
        ("thm_bad_all", b'{"thm":{"all":[999],"levelParams":[],"name":4,"type":1,"value":2}}\n'),
        ("thm_bad_lp", b'{"thm":{"all":[4],"levelParams":[999],"name":4,"type":1,"value":2}}\n'),
        ("thm_bad_type", b'{"thm":{"all":[4],"levelParams":[],"name":4,"type":999,"value":2}}\n'),
        ("thm_bad_val", b'{"thm":{"all":[4],"levelParams":[],"name":4,"type":1,"value":999}}\n'),
        ("def_bad_all", b'{"def":{"all":[999],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":1,"value":2}}\n'),
        ("def_bad_val", b'{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":1,"value":999}}\n'),
        ("mdata_bad_data_arr", b'{"ie":4,"mdata":{"data":[1,2],"expr":2}}\n'),
        ("mdata_bad_data_str", b'{"ie":4,"mdata":{"data":"x","expr":2}}\n'),
        ("mdata_extra_key", b'{"ie":4,"mdata":{"data":{},"expr":2,"z":1}}\n'),
        # Bad UTF-8, unescaped control bytes < 0x20, invalid escapes, lone surrogates
        ("utf8_cont", b'{"in":5,"str":{"pre":0,"str":"\x80"}}\n'),
        ("utf8_overlong2", b'{"in":5,"str":{"pre":0,"str":"\xc0\xaf"}}\n'),
        ("utf8_overlong3", b'{"in":5,"str":{"pre":0,"str":"\xe0\x80\xaf"}}\n'),
        ("utf8_surrogate", b'{"in":5,"str":{"pre":0,"str":"\xed\xa0\x80"}}\n'),
        ("utf8_gt_10ffff", b'{"in":5,"str":{"pre":0,"str":"\xf4\x90\x80\x80"}}\n'),
        ("utf8_ff", b'{"in":5,"str":{"pre":0,"str":"\xff"}}\n'),
        ("utf8_trunc2", b'{"in":5,"str":{"pre":0,"str":"\xc2"}}\n'),
        ("utf8_trunc3", b'{"in":5,"str":{"pre":0,"str":"\xe2\x82"}}\n'),
        ("utf8_trunc4", b'{"in":5,"str":{"pre":0,"str":"\xf0\x9f\x98"}}\n'),
        ("ctrl_01", b'{"in":5,"str":{"pre":0,"str":"a\x01b"}}\n'),
        ("ctrl_08", b'{"in":5,"str":{"pre":0,"str":"a\x08b"}}\n'),
        ("ctrl_09_tab", b'{"in":5,"str":{"pre":0,"str":"a\tb"}}\n'),
        ("ctrl_1f", b'{"in":5,"str":{"pre":0,"str":"a\x1fb"}}\n'),
        ("esc_bad_x", b'{"in":5,"str":{"pre":0,"str":"\\x41"}}\n'),
        ("esc_short_u", b'{"in":5,"str":{"pre":0,"str":"\\u123"}}\n'),
        ("esc_nonhex_u", b'{"in":5,"str":{"pre":0,"str":"\\u123g"}}\n'),
        ("esc_hi_surr", b'{"in":5,"str":{"pre":0,"str":"\\ud800"}}\n'),
        ("esc_lo_surr", b'{"in":5,"str":{"pre":0,"str":"\\udc00"}}\n'),
        ("esc_rev_surr", b'{"in":5,"str":{"pre":0,"str":"\\udc00\\ud800"}}\n'),
        ("esc_valid_pair", b'{"in":5,"str":{"pre":0,"str":"\\ud83d\\ude00"}}\n'),
        ("utf8_valid_emoji", b'{"in":5,"str":{"pre":0,"str":"\xf0\x9f\x98\x80"}}\n'),
        ("strVal_bad_utf8", b'{"ie":4,"strVal":"\xff"}\n'),
        ("strVal_ctrl", b'{"ie":4,"strVal":"a\x01b"}\n'),
    ]
    for label, tail in mutations:
        assert_matches_oracle(binary, f"mut[{label}]", prefix + tail)
    print(f"PASS rich mutation, integer-boundary & UTF-8/escape oracle parity ({len(mutations)} cases)")


def test_ranked_boundaries(binary):
    """Keep distinct proof and type references on both sides of each 64-bit cut."""
    for sparse in (False, True):
        # The first sparse ID is large. Later small IDs must still be newer.
        def number(i):
            return ((1 << 43) + i if i % 2 == 0 else i) if sparse else i

        rows = [{"meta": {"format": {"version": "3.2.0"}, "lean": {"version": "4.38.0-rc1"}}}]
        for i, name in enumerate(("P", "Q", "hp", "hq"), 1):
            rows.append({"in": i, "str": {"pre": 0, "str": name}})
        rows.append({"ie": number(0), "sort": 0})
        for i, ty in ((1, 0), (2, 0), (3, 1), (4, 2)):
            rows.append({"axiom": {"isUnsafe": False, "levelParams": [], "name": i, "type": number(ty)}})
            rows.append({"const": {"name": i, "us": []}, "ie": number(i)})

        key = 5

        def prove(ty, index):
            nonlocal key
            rows.append({"in": key, "str": {"pre": 0, "str": f"result{key}"}})
            rows.append({"thm": {"all": [key], "levelParams": [], "name": key,
                                  "type": number(ty), "value": number(index)}})
            key += 1

        for i in range(5, 325):
            rows.append({"const": {"name": 3 + i % 2, "us": []}, "ie": number(i)})
            if i in (62, 63, 64, 127, 192, 256, 324):
                prove(1 + i % 2, i)
        for i in (321, 129, 128, 127, 126, 65, 64, 63, 62, 64, 65):
            prove(1 + i % 2, i)

        label = f"ranked boundary (sparse={sparse})"
        assert_file_pipe_agree(binary, label, encode_rows(rows), expected_rc=0, check_leanb=True)
        changed = [*rows, {"ie": number(11), "sort": 0}]
        assert_file_pipe_agree(binary, label + " duplicate retired ID", encode_rows(changed),
                               expected_rc=1, expected_line=len(changed))
        prove(2, 64)
        assert_file_pipe_agree(binary, label + " adjacent proof", encode_rows(rows),
                               expected_rc=1, expected_line=len(rows))
    print("PASS retained coordinates at word and declaration boundaries, sparse IDs and refusals")


def test_multi_gc_epochs_and_nested_mdata(binary):
    """Force >= 3 distinct GC epochs (~1.1M distinct block-local expressions in 4
    blocks) with an early expression + 3-deep nested mdata alias chain cited ONLY
    after epoch 3+. Verify collections >= 3 and bounded seekable terms."""
    def make_doc(*, mode: str):
        lines = [
            b'{"meta":{"format":{"version":"3.2.0"},"lean":{"version":"4.38.0-rc1"}}}\n',
            b'{"in":1,"str":{"pre":0,"str":"P"}}\n',
            b'{"in":2,"str":{"pre":0,"str":"hp"}}\n',
            b'{"in":3,"str":{"pre":0,"str":"idA"}}\n',
            b'{"in":4,"str":{"pre":0,"str":"idB"}}\n',
            b'{"in":5,"str":{"pre":0,"str":"x"}}\n',
            b'{"ie":0,"sort":0}\n',
            b'{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}\n',
            b'{"const":{"name":1,"us":[]},"ie":1}\n',
            b'{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}\n',
            b'{"const":{"name":2,"us":[]},"ie":2}\n',
            b'{"forallE":{"binderInfo":"default","body":1,"name":5,"type":1},"ie":3}\n',
            b'{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":3}}\n',
            b'{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":3}}\n',
            b'{"const":{"name":3,"us":[]},"ie":4}\n',
            b'{"const":{"name":4,"us":[]},"ie":5}\n',
            b'{"app":{"arg":2,"fn":4},"ie":6}\n',
        ]
        # 3-deep nested mdata alias chain with fake keys & both key orders!
        if mode == "mdata":
            lines.append(b'{"ie":7,"mdata":{"data":{"ie":999,"expr":999,"mdata":1},"expr":6}}\n')
            lines.append(b'{"mdata":{"expr":7,"data":{"nested":[1,{"expr":888}]}},"ie":8}\n')
            lines.append(b'{"ie":9,"mdata":{"data":{},"expr":8}}\n')
            early_ref = 9
            next_ie = 10
        else:
            early_ref = 6
            next_ie = 7
        next_in = 6
        # 4 blocks, each creating ~275,000 distinct local expressions (> 262,144 GC threshold)
        # while only 1 small theorem stays live per block -> triggers gc >= 3!
        for blk in range(4):
            # Build 275k distinct chains by composing a 19-bit tree/counter prefix
            # First build 512 distinct base terms (9-bit binary encoding of idA/idB)
            bases = []
            for b in range(512):
                cur = 2
                for bit in range(9):
                    fn = 4 if ((b >> bit) & 1) == 0 else 5
                    eid = next_ie
                    if mode == "sparse" and eid >= 100:
                        eid_w = (1 << 33) + eid * 2 + 1
                        cur_w = (1 << 33) + cur * 2 + 1 if cur >= 100 else cur
                        lines.append(f'{{"app":{{"arg":{cur_w},"fn":{fn}}},"ie":{eid_w}}}\n'.encode())
                    elif mode == "reordered":
                        lines.append(f'{{"ie":{eid},"app":{{"fn":{fn},"arg":{cur}}}}}\n'.encode())
                    else:
                        lines.append(f'{{"app":{{"arg":{cur},"fn":{fn}}},"ie":{eid}}}\n'.encode())
                    cur = eid
                    next_ie += 1
                bases.append(cur)
            # Extend each of 512 bases by 530 steps (512 * 530 = 271,360 unique exprs)
            # Tag the step by blk so blocks don't deduplicate across epochs
            fn_blk = 4 if (blk & 1) == 0 else 5
            last_cur = bases[0]
            for base_id in bases:
                cur = base_id
                # Distinguish block with 2-bit tag
                for bbit in range(2):
                    fn = 4 if ((blk >> bbit) & 1) == 0 else 5
                    eid = next_ie
                    if mode == "sparse" and eid >= 100:
                        eid_w = (1 << 33) + eid * 2 + 1
                        cur_w = (1 << 33) + cur * 2 + 1 if cur >= 100 else cur
                        lines.append(f'{{"app":{{"arg":{cur_w},"fn":{fn}}},"ie":{eid_w}}}\n'.encode())
                    elif mode == "reordered":
                        lines.append(f'{{"ie":{eid},"app":{{"fn":{fn},"arg":{cur}}}}}\n'.encode())
                    else:
                        lines.append(f'{{"app":{{"arg":{cur},"fn":{fn}}},"ie":{eid}}}\n'.encode())
                    cur = eid
                    next_ie += 1
                for _ in range(530):
                    eid = next_ie
                    if mode == "sparse" and eid >= 100:
                        eid_w = (1 << 33) + eid * 2 + 1
                        cur_w = (1 << 33) + cur * 2 + 1 if cur >= 100 else cur
                        lines.append(f'{{"app":{{"arg":{cur_w},"fn":{fn_blk}}},"ie":{eid_w}}}\n'.encode())
                    elif mode == "reordered":
                        lines.append(f'{{"ie":{eid},"app":{{"fn":{fn_blk},"arg":{cur}}}}}\n'.encode())
                    else:
                        lines.append(f'{{"app":{{"arg":{cur},"fn":{fn_blk}}},"ie":{eid}}}\n'.encode())
                    cur = eid
                    next_ie += 1
                last_cur = cur
            nm = next_in
            next_in += 1
            val_w = (1 << 33) + last_cur * 2 + 1 if (mode == "sparse" and last_cur >= 100) else last_cur
            lines.append(f'{{"in":{nm},"str":{{"pre":0,"str":"ep{blk}"}}}}\n'.encode())
            lines.append(f'{{"thm":{{"all":[{nm}],"levelParams":[],"name":{nm},"type":1,"value":{val_w}}}}}\n'.encode())
        nm = next_in
        lines.append(f'{{"in":{nm},"str":{{"pre":0,"str":"afterEpochs"}}}}\n'.encode())
        lines.append(f'{{"thm":{{"all":[{nm}],"levelParams":[],"name":{nm},"type":1,"value":{early_ref}}}}}\n'.encode())
        return b"".join(lines)

    for mode in ("canonical", "mdata", "reordered", "sparse"):
        data = make_doc(mode=mode)
        pf = run_lean(binary, data, mode="file", extra=("--emit-runtime-stats",), timeout=120)
        pp = run_lean(binary, data, mode="pipe", extra=("--emit-runtime-stats",), timeout=120)
        if pf.returncode != 0 or pp.returncode != 0:
            raise AssertionError((mode, pf.returncode, pp.returncode, pf.stderr, pp.stderr))
        st_f = parse_stats(pf.stderr.decode())
        st_p = parse_stats(pp.stderr.decode())
        if st_f["collections"] < 3:
            raise AssertionError((mode, "expected >= 3 GC epochs on seekable file", st_f))
        if st_f["terms"] > 10000:
            raise AssertionError((mode, "seekable terms not tightly bounded across epochs", st_f, st_p))
        if st_p["terms"] < 500000:
            raise AssertionError((mode, "pipe unexpectedly small", st_p))
        print(f"PASS multi-GC-epoch [{mode}]: file terms={st_f['terms']} (gc={st_f['collections']}) vs pipe terms={st_p['terms']} (gc={st_p['collections']})")


def test_warm_receipts_explain_and_prefix(binary):
    """Test warm receipts (--emit-mmb / --check-mmb) on 3.1.0 (ProofUses) and 3.2.0,
    --explain SHA-256 parity across file/pipe/oracle/CRLF/-j4, and finite --steps prefix."""
    rich_320 = encode_rows(build_rich_320_rows())
    # Rich 3.1.0 export with both unreferenced (prunable) and referenced theorems
    rows_310 = [
        {"meta": {"format": {"version": "3.1.0"}}},
        {"in": 1, "str": {"pre": 0, "str": "P"}},
        {"in": 2, "str": {"pre": 0, "str": "hp"}},
        {"in": 3, "str": {"pre": 0, "str": "tUnused"}},
        {"in": 4, "str": {"pre": 0, "str": "tUsed"}},
        {"in": 5, "str": {"pre": 0, "str": "tCaller"}},
        {"in": 6, "str": {"pre": 0, "str": "dDef"}},
        {"ie": 0, "sort": 0},
        {"axiom": {"isUnsafe": False, "levelParams": [], "name": 1, "type": 0}},
        {"const": {"name": 1, "us": []}, "ie": 1},
        {"axiom": {"isUnsafe": False, "levelParams": [], "name": 2, "type": 1}},
        {"const": {"name": 2, "us": []}, "ie": 2},
        {"thm": {"all": [3], "levelParams": [], "name": 3, "type": 1, "value": 2}},
        {"thm": {"all": [4], "levelParams": [], "name": 4, "type": 1, "value": 2}},
        {"const": {"name": 4, "us": []}, "ie": 3},
        {"thm": {"all": [5], "levelParams": [], "name": 5, "type": 1, "value": 3}},
        {"def": {"all": [6], "hints": {"regular": 5}, "levelParams": [], "name": 6, "safety": "safe", "type": 1, "value": 2}},
    ]
    data_310 = encode_rows(rows_310)

    # 1. Warm receipts (--emit-mmb -> --check-mmb) on file, pipe, and oracle (3.1.0)
    with tempfile.TemporaryDirectory(prefix="cetta-ndjson-mmb-") as td:
        mmb_file = Path(td) / "out_file.mmb"
        mmb_pipe = Path(td) / "out_pipe.mmb"
        mmb_oracle = Path(td) / "out_oracle.mmb"
        pf = run_lean(binary, data_310, mode="file", extra=("--emit-mmb", str(mmb_file)))
        pp = run_lean(binary, data_310, mode="pipe", extra=("--emit-mmb", str(mmb_pipe)))
        po = run_lean(binary, make_oracle_bytes(data_310), mode="file", extra=("--emit-mmb", str(mmb_oracle)))
        if not (pf.returncode == pp.returncode == po.returncode == 0):
            raise AssertionError(("emit-mmb 3.1.0", pf.returncode, pp.returncode, po.returncode, pf.stderr, pp.stderr, po.stderr))
        if mmb_file.read_bytes() != mmb_pipe.read_bytes() or mmb_file.read_bytes() != mmb_oracle.read_bytes():
            raise AssertionError("emit-mmb bytes differed across file/pipe/oracle")
        # Check warm receipt against seekable file and true pipe
        cf = run_lean(binary, data_310, mode="file", extra=("--check-mmb", str(mmb_file)))
        cp = run_lean(binary, data_310, mode="pipe", extra=("--check-mmb", str(mmb_file)))
        co = run_lean(binary, make_oracle_bytes(data_310), mode="file", extra=("--check-mmb", str(mmb_file)))
        if not (cf.returncode == cp.returncode == co.returncode == 0):
            raise AssertionError(("check-mmb 3.1.0", cf.returncode, cp.returncode, co.returncode, cf.stderr, cp.stderr, co.stderr))

    # 2. --explain + SHA-256 digest + -j 4 + CRLF + no-trailing-newline parity on 3.2.0 & 3.1.0
    for label, data in (("rich_320", rich_320),
                        ("rich_320_crlf", rich_320.replace(b"\n", b"\r\n")),
                        ("rich_320_noeol", rich_320[:-1]),
                        ("data_310", data_310)):
        assert_matches_oracle(binary, f"explain[{label}]", data)
        jf1 = json.loads(run_lean(binary, data, mode="file", extra=("--explain", "-j", "1")).stdout)
        jf4 = json.loads(run_lean(binary, data, mode="file", extra=("--explain", "-j", "4")).stdout)
        jp4 = json.loads(run_lean(binary, data, mode="pipe", extra=("--explain", "-j", "4")).stdout)
        if not (jf1["verdict"] == jf4["verdict"] == jp4["verdict"] == "accepted"):
            raise AssertionError((label, "-j 4 verdict", jf1, jf4, jp4))
        expected_sha = hashlib.sha256(data).hexdigest()
        if not (jf1["input_sha256"] == jf4["input_sha256"] == jp4["input_sha256"] == expected_sha):
            raise AssertionError((label, "-j 4 input_sha256", expected_sha, jf1, jf4, jp4))

    # 3. Finite --steps prefix budget parity on file vs true pipe
    pf_s = run_lean(binary, rich_320, mode="file", extra=("--explain", "--steps", "20"))
    pp_s = run_lean(binary, rich_320, mode="pipe", extra=("--explain", "--steps", "20"))
    po_s = run_lean(binary, make_oracle_bytes(rich_320), mode="file", extra=("--explain", "--steps", "20"))
    if not (pf_s.returncode == pp_s.returncode == po_s.returncode == 4):
        raise AssertionError(("steps prefix rc", pf_s.returncode, pp_s.returncode, po_s.returncode))
    jfs, jps, jos = json.loads(pf_s.stdout), json.loads(pp_s.stdout), json.loads(po_s.stdout)
    for k in ("verdict", "line", "checked", "reason"):
        if not (jfs.get(k) == jps.get(k) == jos.get(k)):
            raise AssertionError(("steps prefix field", k, jfs, jps, jos))
    print("PASS warm receipts (3.1.0 --emit-mmb/--check-mmb), --explain/-j4/CRLF/no-EOF SHA-256, and --steps prefix parity")


def main():
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} /path/to/cetta", file=sys.stderr)
        sys.exit(2)
    binary = sys.argv[1]
    test_rich_representations(binary)
    test_sparse_and_64bit_ids(binary)
    test_ranked_boundaries(binary)
    test_late_use_after_gc_and_bounded_liveness(binary)
    test_malformed_and_diagnostics(binary)
    test_last_short_read(binary)
    test_truncation_sweep_and_buffer_boundaries(binary)
    test_rich_mutation_and_utf8_integer_parity(binary)
    test_multi_gc_epochs_and_nested_mdata(binary)
    test_warm_receipts_explain_and_prefix(binary)
    print("PASS all test_ndjson_reader controls")


if __name__ == "__main__":
    main()
