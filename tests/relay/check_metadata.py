#!/usr/bin/env python3
"""Independent differential suite for keyed metadata beside identity in Relay.

Verifies lib/relay_metadata.metta and examples/relay/observations/metadata.metta
against an independent Python reference implementation using exact rational
arithmetic (fractions.Fraction), an independent disjoint-support revision
solver, and a full bag/occurrence/atom-fibre model.

Observations include
  1. Ordinary Relay Space matching/joins unaffected by metadata channels
  2. Atom vs occurrence distinction (repeated copies, updates, retract, replace)
  3. All 6 declared channel merge laws (commutativity, associativity, idempotence,
     evidence source overlap without double-counting, conflict preservation)
  4. Multi-mind store merge preserving bag union & declared channel laws
  5. Capability-gated access never creating authority from facts or metadata
  6. Wrong neighbours, external drift detection, closures, handles & open vars
"""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
import subprocess
import sys
import time
from typing import Any


ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples" / "relay" / "observations" / "metadata.metta"

CHECKS = 0
CHANNEL_KEYS = ("evidence", "cost", "provenance", "attention", "origin", "permissions")
SCOPE_VOCAB = ("read", "share", "annotate", "retract")


class CheckFailure(RuntimeError):
    pass


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise CheckFailure(f"FAIL: {msg}")


def check_eq(actual: Any, expected: Any, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if actual != expected:
        raise CheckFailure(f"FAIL: {msg}\n  expected: {expected!r}\n  actual:   {actual!r}")


# ---------------------------------------------------------------------------
# Strict S-expression parser for Relay output (supporting exact rationals)
# ---------------------------------------------------------------------------

def tokenize_sexp(text: str) -> list[tuple[str, str]]:
    tokens: list[tuple[str, str]] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
        elif ch in "()":
            tokens.append(("P", ch))
            i += 1
        elif ch == '"':
            j = i + 1
            buf: list[str] = []
            closed = False
            while j < n:
                c = text[j]
                if c == "\\" and j + 1 < n:
                    buf.append(text[j + 1])
                    j += 2
                elif c == '"':
                    j += 1
                    closed = True
                    break
                else:
                    buf.append(c)
                    j += 1
            if not closed:
                raise CheckFailure(f"unterminated string literal: {text!r}")
            tokens.append(("S", "".join(buf)))
            i = j
        else:
            j = i
            while j < n and not text[j].isspace() and text[j] not in "()\"":
                j += 1
            tokens.append(("A", text[i:j]))
            i = j
    return tokens


def parse_atom(tok: str) -> Any:
    if tok == "True":
        return True
    if tok == "False":
        return False
    if "/" in tok:
        parts = tok.split("/")
        if len(parts) == 2:
            try:
                return Fraction(int(parts[0]), int(parts[1]))
            except (ValueError, ZeroDivisionError):
                pass
    try:
        return int(tok)
    except ValueError:
        return tok


def parse_sexp(text: str) -> Any:
    tokens = tokenize_sexp(text)
    pos = 0

    def parse_one() -> Any:
        nonlocal pos
        if pos >= len(tokens):
            raise CheckFailure(f"unexpected EOF in S-expr: {text!r}")
        kind, val = tokens[pos]
        if kind == "P" and val == "(":
            pos += 1
            items: list[Any] = []
            while pos < len(tokens) and not (tokens[pos][0] == "P" and tokens[pos][1] == ")"):
                items.append(parse_one())
            if pos >= len(tokens):
                raise CheckFailure(f"missing closing paren: {text!r}")
            pos += 1
            return tuple(items)
        if kind == "P":
            raise CheckFailure(f"unexpected closing paren: {text!r}")
        pos += 1
        if kind == "S":
            return ("STR", val)
        return parse_atom(val)

    res = parse_one()
    if pos != len(tokens):
        raise CheckFailure(f"trailing tokens: {tokens[pos:]!r}")
    return res


def run_relay(binary: Path, args: list[str], expected_rows: int) -> list[Any]:
    proc = subprocess.run(
        [str(binary), "--quiet", "--lang", "relay", *args],
        cwd=ROOT,
        timeout=90,
        capture_output=True,
        text=True,
    )
    if proc.returncode or proc.stderr:
        raise CheckFailure(f"Relay failed rc={proc.returncode} stderr={proc.stderr[:300]!r}")
    rows: list[Any] = []
    for raw in proc.stdout.splitlines():
        line = raw.strip()
        if not line:
            continue
        check(line.startswith("[") and line.endswith("]"), f"bad Relay line: {line[:160]!r}")
        inner = line[1:-1].strip()
        if inner == "()":
            continue
        rows.append(parse_sexp(inner))
    check_eq(len(rows), expected_rows, "Relay output row count")
    return rows


def tagged_dict(section: Any, tag: str) -> dict[str, tuple[Any, ...]]:
    check(isinstance(section, tuple) and len(section) >= 1 and section[0] == tag, f"expected {tag}, got {section!r}")
    out: dict[str, tuple[Any, ...]] = {}
    for entry in section[1:]:
        check(isinstance(entry, tuple) and len(entry) >= 2 and isinstance(entry[0], str), f"bad field {entry!r}")
        check(entry[0] not in out, f"duplicate field {entry[0]} in {tag}")
        out[entry[0]] = entry[1:]
    return out


# ---------------------------------------------------------------------------
# Independent Python reference model: exact rationals, disjoint-support
# revision solver, all 6 channel merge laws & bag/occurrence/atom store
# ---------------------------------------------------------------------------

def to_frac(x: Any) -> Fraction:
    if isinstance(x, bool):
        raise TypeError("bool is not number")
    if isinstance(x, (int, Fraction)):
        return Fraction(x)
    raise TypeError(f"not exact number: {x!r}")


def format_num(f: Fraction) -> int | Fraction:
    return f.numerator if f.denominator == 1 else f


def relay_sort_key(x: Any) -> str:
    """Canonical lexicographic order matching Relay sort-atom on ground terms."""
    if isinstance(x, tuple):
        return "(" + " ".join(relay_sort_key(c) for c in x) + ")"
    if isinstance(x, Fraction):
        return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"
    return str(x)


def py_sort(xs: list[Any] | tuple[Any, ...]) -> tuple[Any, ...]:
    return tuple(sorted(xs, key=relay_sort_key))


def py_derive_proof(proof: Any) -> list[set[Any]]:
    if not (isinstance(proof, tuple) and len(proof) >= 2):
        raise ValueError("bad proof")
    head = proof[0]
    if head == "Given" and len(proof) == 2:
        return [{proof[1]}]
    if head == "Via" and len(proof) == 3:
        return [s | {proof[1]} for s in py_derive_proof(proof[2])]
    if head == "Either" and len(proof) == 3:
        return py_derive_proof(proof[1]) + py_derive_proof(proof[2])
    if head == "Both" and len(proof) == 3:
        out = []
        for s in py_derive_proof(proof[1]):
            for t in py_derive_proof(proof[2]):
                out.append(s | t)
        return out
    raise ValueError(f"bad proof: {proof!r}")


def py_valid_report(r: Any) -> bool:
    if not (isinstance(r, tuple) and len(r) == 5 and r[0] == "Report"):
        return False
    _, name, _topic, proof, stv = r
    if not isinstance(name, str):
        return False
    if not (isinstance(stv, tuple) and len(stv) == 3 and stv[0] == "STV"):
        return False
    try:
        s = to_frac(stv[1])
        c = to_frac(stv[2])
        bases = py_derive_proof(proof)
    except (TypeError, ValueError):
        return False
    return Fraction(0) <= s <= Fraction(1) and Fraction(0) < c < Fraction(1) and len(bases) == 1


def py_normalize_channel(key: Any, val: Any) -> Any:
    if not isinstance(key, str) or key not in CHANNEL_KEYS:
        return ("InvalidChannel", key, "UnknownChannel" if isinstance(key, str) else "NonSymbolKey")
    if key == "evidence":
        if isinstance(val, tuple) and len(val) == 3 and val[0] == "Conflict":
            normalized = py_normalize_channel("evidence", val[2])
            if normalized == ("Ok", val):
                return normalized
            return ("InvalidChannel", "evidence", "InconsistentConflict")
        if not (isinstance(val, tuple) and len(val) == 2 and val[0] == "Evidence" and isinstance(val[1], tuple)):
            return ("InvalidChannel", "evidence", val)
        if not all(map(py_valid_report, val[1])):
            return ("InvalidChannel", "evidence", "InvalidReport")
        reports = set(val[1])
        repeated = {r[1] for r in reports if any(s[1] == r[1] and s != r for s in reports)}
        payload = ("Evidence", py_sort(list(reports)))
        if repeated:
            return ("Ok", ("Conflict", ("ReusedNames", py_sort(list(repeated))), payload))
        return ("Ok", payload)
    if key == "cost":
        if isinstance(val, tuple) and len(val) == 2 and val[0] == "Cost":
            try:
                f = to_frac(val[1])
                if f >= 0:
                    return ("Ok", ("Cost", format_num(f)))
            except TypeError:
                pass
            return ("InvalidChannel", "cost", val[1])
        return ("InvalidChannel", "cost", val)
    if key == "provenance":
        if isinstance(val, tuple) and len(val) == 2 and val[0] == "Provenance" and isinstance(val[1], tuple):
            if all(isinstance(x, str) for x in val[1]):
                return ("Ok", ("Provenance", py_sort(list(set(val[1])))))
            return ("InvalidChannel", "provenance", val[1])
        return ("InvalidChannel", "provenance", val)
    if key == "attention":
        if isinstance(val, tuple) and len(val) == 3 and val[0] == "Attention":
            try:
                s, l = to_frac(val[1]), to_frac(val[2])
                if s >= 0 and l >= 0:
                    return ("Ok", ("Attention", format_num(s), format_num(l)))
            except TypeError:
                pass
        return ("InvalidChannel", "attention", val)
    if key == "origin":
        if isinstance(val, tuple) and len(val) == 3 and val[0] == "Origin":
            if isinstance(val[1], str) and isinstance(val[2], str):
                return ("Ok", ("Origins", (val,)))
            return ("InvalidChannel", "origin", val)
        if isinstance(val, tuple) and len(val) == 2 and val[0] == "Origins" and isinstance(val[1], tuple):
            if not val[1]:
                return ("InvalidChannel", "origin", "EmptyOrigins")
            if all(isinstance(o, tuple) and len(o) == 3 and o[0] == "Origin"
                   and isinstance(o[1], str) and isinstance(o[2], str) for o in val[1]):
                return ("Ok", ("Origins", py_sort(list(set(val[1])))))
            return ("InvalidChannel", "origin", val[1])
        return ("InvalidChannel", "origin", val)
    if key == "permissions":
        if isinstance(val, tuple) and len(val) == 2 and val[0] == "Perm" and isinstance(val[1], tuple):
            if all(isinstance(s, str) and s in SCOPE_VOCAB for s in val[1]):
                return ("Ok", ("Perm", py_sort(list(set(val[1])))))
            return ("InvalidChannel", "permissions", val[1])
        return ("InvalidChannel", "permissions", val)
    return ("InvalidChannel", key, "UnknownChannel")


def py_merge_channel(key: str, a: Any, b: Any) -> Any:
    na = py_normalize_channel(key, a)
    if not (isinstance(na, tuple) and na[0] == "Ok"):
        return na
    nb = py_normalize_channel(key, b)
    if not (isinstance(nb, tuple) and nb[0] == "Ok"):
        return nb
    va, vb = na[1], nb[1]
    if key == "evidence":
        left = va[2] if va[0] == "Conflict" else va
        right = vb[2] if vb[0] == "Conflict" else vb
        return py_normalize_channel("evidence", ("Evidence", left[1] + right[1]))
    if key == "cost":
        return ("Ok", ("Cost", format_num(min(to_frac(va[1]), to_frac(vb[1])))))
    if key == "provenance":
        return ("Ok", ("Provenance", py_sort(list(set(va[1]) | set(vb[1])))))
    if key == "attention":
        return ("Ok", ("Attention", format_num(max(to_frac(va[1]), to_frac(vb[1]))),
                       format_num(max(to_frac(va[2]), to_frac(vb[2])))))
    if key == "origin":
        return ("Ok", ("Origins", py_sort(list(set(va[1]) | set(vb[1])))))
    if key == "permissions":
        return ("Ok", ("Perm", py_sort(list(set(va[1]) & set(vb[1])))))
    return ("InvalidChannel", key, "UnknownChannel")


def sort_atom_sym_key(x: Any) -> tuple[int, str]:
    s = relay_sort_key(x)
    return (len(s), s)


def py_sort_atom_syms(xs: list[Any] | tuple[Any, ...]) -> tuple[Any, ...]:
    return tuple(sorted(xs, key=sort_atom_sym_key))


def py_rev_at(topic: Any, scale: int, reports: tuple[Any, ...], live: tuple[Any, ...]) -> Any:
    """Independent exact-rational disjoint-support revision solver."""
    live_set = set(live)
    items: list[tuple[str, set[Any], Fraction, Fraction]] = []
    for r in reports:
        _, name, rtopic, proof, (_, s_raw, c_raw) = r
        check_eq(rtopic, topic, "report topic matches atom")
        base = py_derive_proof(proof)[0]
        if base.issubset(live_set):
            s = to_frac(s_raw)
            c = to_frac(c_raw)
            w = (Fraction(scale) * c) / (Fraction(1) - c)
            items.append((name, base, s * w, w))
    if not items:
        return ("NoEvidence", topic)

    # Exact brute-force enumeration over all pairwise-disjoint subsets
    best_w = Fraction(0)
    winners: list[tuple[tuple[str, ...], tuple[Any, ...], Fraction, Fraction]] = []

    def dfs(idx: int, names: list[str], used: set[Any], p: Fraction, w: Fraction) -> None:
        nonlocal best_w, winners
        if idx == len(items):
            if w > 0:
                if w > best_w:
                    best_w = w
                    winners = [(py_sort_atom_syms(names), py_sort_atom_syms(list(used)), p, w)]
                elif w == best_w:
                    winners.append((py_sort_atom_syms(names), py_sort_atom_syms(list(used)), p, w))
            return
        dfs(idx + 1, names, used, p, w)
        nm, base, rp, rw = items[idx]
        if used.isdisjoint(base):
            dfs(idx + 1, names + [nm], used | base, p + rp, w + rw)

    dfs(0, [], set(), Fraction(0), Fraction(0))
    if best_w == 0:
        return ("NoEvidence", topic)
    ests = []
    for names, base, p, w in winners:
        s_out = format_num(p / w)
        c_out = format_num(w / (w + Fraction(scale)))
        ests.append(("Estimate", names, base, ("STV", s_out, c_out)))
    return ("Alternatives", topic, format_num(best_w), tuple(sorted(ests, key=lambda e: (tuple(sort_atom_sym_key(n) for n in e[1]),))))


class PyMetaStore:
    def __init__(self) -> None:
        self.next_id = 1
        self.facts: list[Any] = []
        self.occs: dict[int, tuple[Any, str, dict[str, Any]]] = {}
        self.atom_ch: dict[Any, dict[str, Any]] = {}

    def insert(self, atom: Any, channels: dict[str, Any]) -> int:
        oid = self.next_id
        self.next_id += 1
        self.facts.append(atom)
        norm: dict[str, Any] = {}
        for k, v in channels.items():
            res = py_normalize_channel(k, v)
            check(isinstance(res, tuple) and res[0] == "Ok", f"py insert bad channel {k}: {res}")
            norm[k] = res[1]
        self.occs[oid] = (atom, "Live", norm)
        return oid

    def set_occ(self, oid: int, key: str, val: Any) -> Any:
        atom, st, ch = self.occs[oid]
        check_eq(st, "Live", f"occ {oid} live")
        res = py_normalize_channel(key, val)
        check(res[0] == "Ok", f"py set_occ bad channel {res}")
        ch[key] = res[1]
        return res[1]

    def set_atom(self, atom: Any, key: str, val: Any) -> Any:
        res = py_normalize_channel(key, val)
        check(res[0] == "Ok", f"py set_atom bad channel {res}")
        self.atom_ch.setdefault(atom, {})[key] = res[1]
        return res[1]

    def retract(self, oid: int) -> None:
        atom, st, ch = self.occs[oid]
        check_eq(st, "Live", f"retract live occ {oid}")
        self.occs[oid] = (atom, "Retracted", ch)
        self.facts.remove(atom)

    def replace(self, oid: int, new_atom: Any, new_channels: dict[str, Any]) -> int:
        self.retract(oid)
        return self.insert(new_atom, new_channels)

    def live_count(self, atom: Any) -> int:
        return sum(1 for a, st, _ in self.occs.values() if a == atom and st == "Live")

    def atom_channel(self, atom: Any, key: str) -> Any:
        vals: list[Any] = []
        if atom in self.atom_ch and key in self.atom_ch[atom]:
            vals.append(self.atom_ch[atom][key])
        for oid in sorted(self.occs):
            a, st, ch = self.occs[oid]
            if a == atom and st == "Live" and key in ch:
                vals.append(ch[key])
        if not vals:
            return "None"
        cur = vals[0]
        for nxt in vals[1:]:
            m = py_merge_channel(key, cur, nxt)
            if isinstance(m, tuple) and m[0] == "Ok":
                cur = m[1]
            else:
                return m
        return ("Some", cur)

    def atom_channels(self, atom: Any) -> tuple[Any, ...]:
        rows = []
        for k in CHANNEL_KEYS:
            v = self.atom_channel(atom, k)
            if v == "None":
                continue
            if isinstance(v, tuple) and v[0] == "Some":
                rows.append(("Channel", k, v[1]))
            else:
                rows.append(("Channel", k, v))
        return ("AtomChannels", atom, ("LiveCount", self.live_count(atom)), tuple(rows))

    def evidence_at(self, atom: Any, scale: int, live: tuple[Any, ...]) -> Any:
        ev = self.atom_channel(atom, "evidence")
        if ev == "None":
            return ("NoEvidence", atom)
        if isinstance(ev, tuple) and ev[0] == "Some":
            inner = ev[1]
            if inner[0] == "Conflict":
                return inner
            if not inner[1]:
                return ("NoEvidence", atom)
            return py_rev_at(atom, scale, inner[1], live)
        return ev

    @staticmethod
    def merge(a: "PyMetaStore", b: "PyMetaStore") -> "PyMetaStore":
        out = PyMetaStore()
        for src in (a, b):
            for oid in sorted(src.occs):
                atom, st, ch = src.occs[oid]
                if st == "Live":
                    out.insert(atom, dict(ch))
        for src in (a, b):
            for atom, chs in src.atom_ch.items():
                for k, v in chs.items():
                    if atom in out.atom_ch and k in out.atom_ch[atom]:
                        m = py_merge_channel(k, out.atom_ch[atom][k], v)
                        out.atom_ch[atom][k] = m[1] if (isinstance(m, tuple) and m[0] == "Ok") else m
                    else:
                        out.atom_ch.setdefault(atom, {})[k] = v
        return out


# ---------------------------------------------------------------------------
# Section 1: Verify standalone examples/relay/observations/metadata.metta
# ---------------------------------------------------------------------------

R_NC = ("route", "north", "clear")
R_NI = ("route", "north", "icy")
E_AB = ("edge", "a", "b")
E_BC = ("edge", "b", "c")

REP_WEST = ("Report", "west", R_NC, ("Given", "a"), ("STV", Fraction(3, 4), Fraction(1, 2)))
REP_EAST = ("Report", "east", R_NC, ("Given", "b"), ("STV", 1, Fraction(1, 2)))
REP_BRIDGE = ("Report", "bridge", R_NC, ("Both", ("Given", "a"), ("Given", "b")), ("STV", Fraction(1, 10), Fraction(3, 5)))
REP_LIGHT = ("Report", "light", ("signal", "lamp", "on"), ("Given", "s1"), ("STV", 1, Fraction(1, 2)))
REP_DARK = ("Report", "dark", ("signal", "lamp", "on"), ("Given", "s1"), ("STV", 0, Fraction(1, 2)))


def verify_example_file(binary: Path) -> None:
    rows = run_relay(binary, [str(EXAMPLE)], expected_rows=6)

    # 1. IdentitySpaceSection
    sec1 = tagged_dict(rows[0], "IdentitySpaceSection")
    check_eq(sec1["Laws"][0][0], "ChannelLaws", "Laws head")
    check_eq(len(sec1["Laws"][0]) - 1, 6, "6 declared channel laws")
    for law_row in sec1["Laws"][0][1:]:
        check_eq(law_row[4], ("CreatesAuthority", False), f"channel {law_row[1]} creates no authority")
    check_eq(sec1["BareMatchUnchanged"], (True, (("Edge", "a", "b"), ("Edge", "b", "c"))), "ordinary match unaffected")
    check_eq(sec1["BareJoinUnchanged"], (True, (("Path", "a", "b", "c"),)), "ordinary join unaffected")
    check_eq(
        sec1["OptInAnnotated"],
        ((("MetaHit", E_AB, ("Some", ("Cost", 7))), ("MetaHit", E_BC, ("Some", ("Cost", 3)))),),
        "opt-in annotate-matches pairs atoms with merged cost",
    )
    check_eq(sec1["SyncStatus"], ("InSync",), "store in sync with bare Space")
    check_eq(sec1["KnownCost"], (True, False), "nonnegative exact costs")
    check_eq(sec1["SecondEdge"], ((("OccId", 2),), ("OccChannels", ("OccId", 2),
             ("edge", "b", "c"), "Live", (("Channel", "cost", ("Cost", 3)),))),
             "one occurrence identifies the second edge")

    # 2. AtomVsOccurrenceSection — differential against PyMetaStore
    sec2 = tagged_dict(rows[1], "AtomVsOccurrenceSection")
    py2 = PyMetaStore()
    py2.insert(R_NC, {
        "evidence": ("Evidence", (REP_WEST,)),
        "cost": ("Cost", 6),
        "provenance": ("Provenance", ("map-rule",)),
        "attention": ("Attention", 9, 2),
        "origin": ("Origin", "scout-a", "radio-1"),
        "permissions": ("Perm", ("read", "share")),
    })
    py2.insert(R_NC, {
        "evidence": ("Evidence", (REP_EAST, REP_BRIDGE)),
        "cost": ("Cost", 2),
        "provenance": ("Provenance", ("radar-rule", "map-rule")),
        "attention": ("Attention", 3, 7),
        "origin": ("Origin", "scout-b", "radar-2"),
        "permissions": ("Perm", ("read",)),
    })
    py2.set_atom(R_NC, "provenance", ("Provenance", ("canonical-atlas",)))

    check_eq(sec2["BagTwoCount"], (2,), "ordinary match sees multiplicity 2")
    check_eq(sec2["OccCostsBefore"], (("Some", ("Cost", 6)), ("Some", ("Cost", 2))), "distinct occurrence costs")
    check_eq(sec2["AtomChannelsTwo"], (py2.atom_channels(R_NC),), "merged atom channels match Python model")

    py2.set_occ(1, "cost", ("Cost", 4))
    check_eq(
        sec2["OccCostsAfterUpdate"],
        (("Some", ("Cost", 4)), ("Some", ("Cost", 2)), py2.atom_channel(R_NC, "cost")),
        "updating OccId 1 leaves OccId 2 intact",
    )

    py2.retract(2)
    check_eq(sec2["RetractResult"], (("Retracted", ("OccId", 2), R_NC), 1, ("RetractedOcc", ("OccId", 2))), "retract drops multiplicity to 1")
    check_eq(
        sec2["AfterRetractRecalc"],
        (
            py2.atom_channel(R_NC, "cost"),
            py2.atom_channel(R_NC, "permissions"),
            py2.atom_channel(R_NC, "provenance"),
            py2.evidence_at(R_NC, 800, ("a", "b")),
        ),
        "retracting OccId 2 recalculates cost, permissions, provenance & evidence differentially",
    )

    py2.replace(1, R_NI, {"cost": ("Cost", 11), "origin": ("Origin", "scout-c", "weather-3")})
    check_eq(
        sec2["ReplaceResult"],
        (
            ("Replaced", ("OccId", 1), ("OccId", 3), R_NC, R_NI),
            (R_NI,),
            0,
            (("OccRecord", ("OccId", 1), "Retracted"), ("OccRecord", ("OccId", 2), "Retracted")),
            py2.atom_channel(R_NC, "provenance"),
            py2.atom_channels(R_NI),
        ),
        "replace retires old occurrence, mints OccId 3, keeps direct atom provenance, leaks zero stale metadata",
    )

    # 3. ChannelMergeLawsSection — differential against py_merge_channel / py_rev_at
    sec3 = tagged_dict(rows[2], "ChannelMergeLawsSection")
    check_eq(sec3["EvComm"], (True,), "evidence merge commutative")
    check_eq(sec3["EvIdem"], (True,), "evidence merge idempotent")
    changed = (*REP_WEST[:4], ("STV", Fraction(1, 4), Fraction(1, 2)))
    check_eq(sec3["EvClash"], (py_normalize_channel("evidence", ("Evidence", (REP_WEST, changed))),),
             "same-name conflict retains both readings")
    check_eq(sec3["EvDisjoint"], (py_rev_at(R_NC, 800, (REP_WEST, REP_EAST, REP_BRIDGE), ("a", "b")),), "disjoint revision without double-counting overlap")
    check_eq(sec3["EvCutA"], (py_rev_at(R_NC, 800, (REP_WEST, REP_EAST, REP_BRIDGE), ("a",)),), "cut (a) drops b-dependent reports")
    check_eq(sec3["EvCutNone"], (("NoEvidence", R_NC),), "empty cut yields NoEvidence")
    check_eq(sec3["EvTies"], (py_rev_at(("signal", "lamp", "on"), 800, (REP_LIGHT, REP_DARK), ("s1",)),), "opposing tied overlapping reports keep both Alternatives")
    check_eq(sec3["CostLaws"], (("Ok", ("Cost", 3)), True, True), "cost min laws")
    check_eq(sec3["ProvLaws"], (py_merge_channel("provenance", ("Provenance", ("b", "a")), ("Provenance", ("c", "a"))),), "provenance union")
    check_eq(sec3["AttnLaws"], (py_merge_channel("attention", ("Attention", 9, 2), ("Attention", 3, 8)), True), "attention componentwise max")
    check_eq(sec3["OrigLaws"], (py_merge_channel("origin", ("Origin", "a", "x"), ("Origin", "b", "y")),), "origin union")
    check_eq(sec3["PermLaws"], (py_merge_channel("permissions", ("Perm", ("read", "share", "annotate")), ("Perm", ("read", "retract"))),), "permissions intersection")

    # 4. MultiMindMergeSection — differential against PyMetaStore.merge
    sec4 = tagged_dict(rows[3], "MultiMindMergeSection")
    ma = PyMetaStore()
    mb = PyMetaStore()
    ma.insert(R_NC, {
        "evidence": ("Evidence", (REP_WEST, REP_BRIDGE)),
        "cost": ("Cost", 5),
        "provenance": ("Provenance", ("path-west",)),
        "attention": ("Attention", 8, 3),
        "origin": ("Origin", "mind-a", "log-1"),
        "permissions": ("Perm", ("read", "share")),
    })
    mb.insert(R_NC, {
        "evidence": ("Evidence", (REP_EAST,)),
        "cost": ("Cost", 3),
        "provenance": ("Provenance", ("path-east",)),
        "attention": ("Attention", 2, 9),
        "origin": ("Origin", "mind-b", "log-2"),
        "permissions": ("Perm", ("read",)),
    })
    mb.insert(E_BC, {"cost": ("Cost", 1), "origin": ("Origin", "mind-b", "log-3"), "permissions": ("Perm", ("read", "share"))})
    mab = PyMetaStore.merge(ma, mb)

    check_eq(sec4["MergedChannelsAB"], (mab.atom_channels(R_NC),), "merged two-mind atom channels match Python model")
    check_eq(sec4["MergedEvidenceAB"], (mab.evidence_at(R_NC, 800, ("a", "b")),), "merged two-mind evidence matches Python model")
    check_eq(sec4["MergeCommChannels"], (True,), "store merge commutative on atom channels")
    check_eq(sec4["MergeCommBareBag"], (True,), "store merge commutative on bare atom bag")
    check_eq(sec4["MindAUnchanged"], (("Some", ("Perm", ("read", "share"))), 1), "Mind A unmodified by merge")
    check_eq(sec4["MindBUnchanged"], (("Some", ("Perm", ("read",))), 1), "Mind B unmodified by merge")

    # 5. NoAuthorityFromFactsSection
    sec5 = tagged_dict(rows[4], "NoAuthorityFromFactsSection")
    check_eq(sec5["DenyWithoutGrant"], (("Denied", "NoAuthority"), ("Denied", "NoAuthority"), ("Denied", "NoAuthority")), "facts/metadata/wrong-role grant zero authority")
    check_eq(sec5["PersistentReadOk"], (("Allowed", ("Some", ("Cost", 1))),), "persistent read succeeds without invalidating proposal")
    check_eq(sec5["NarrowedPostProposal"], (("Denied", "PermissionNarrowed"),), "post-proposal permission narrowing blocks commit")
    check_eq(sec5["CommitAfterRestore"], ("Shared", ("Denied", "spent")), "commit succeeds after restoring permission; replay is spent")
    check_eq(sec5["RevokeBlocksRead"], ("Revoked", ("Denied", "NoAuthority")), "revoked grant blocks read even with Perm intact")
    check_eq(sec5["MergedPermissionsEnforced"], (("Allowed", ("Some", ("Cost", 3))), ("Denied", "PermissionNarrowed")), "merged narrowed permissions block share even with real share grant")

    # 6. WrongNeighboursAndOpenSection
    sec6 = tagged_dict(rows[5], "WrongNeighboursAndOpenSection")
    check_eq(sec6["NegCost"], (py_normalize_channel("cost", ("Cost", -1)),), "negative cost rejected")
    check_eq(sec6["BadStv"], (py_normalize_channel("evidence", ("Evidence", (("Report", "r1", E_AB, ("Given", "a"), ("STV", Fraction(1, 2), 1)),))),), "confidence=1 rejected")
    check_eq(sec6["TopicMis"], (("InvalidChannel", "evidence", "TopicMismatch"),), "wrong-topic evidence rejected")
    check_eq(sec6["UnknownKey"], (("InvalidChannel", "mood", "UnknownChannel"),), "unknown channel key rejected")
    check_eq(sec6["DupKey"], (("InvalidChannel", "cost", "DuplicateChannelKey"),), "duplicate channel key in insert rejected")
    check_eq(sec6["EmptyOrig"], (py_normalize_channel("origin", ("Origins", ())),), "empty origins rejected")
    check_eq(sec6["BadScope"], (py_normalize_channel("permissions", ("Perm", ("admin",))),), "undeclared permission scope rejected")
    check_eq(sec6["RetractMiss"], (("NotFound", ("OccId", 99)),), "retracting missing occurrence returns NotFound")
    check_eq(sec6["DriftCaught"], (("Drifted", (("Drift", ("rogue", "fact"), ("SpaceCount", 1), ("TrackedCount", 0)),)),), "external add-atom drift honestly detected")
    check_eq(sec6["UnresAtom"], (("Open", (("Unresolved", "target"),)),), "unresolved atom stays Open")
    check_eq(sec6["UnresChan"], (("Open", (("Unresolved", "price"),)),), "unresolved channel stays Open")
    check_eq(
        sec6["OpenVars"],
        (
            ("Pair", "Variable", "Open"),
            ("Pair", "Variable", "Open"),
            ("Pair", "Variable", "Open"),
            ("Pair", "Variable", "Open"),
        ),
        "open caller variables never mutate",
    )


# ---------------------------------------------------------------------------
# Section 2: Compact Independent Differential Law & Adversarial Suite
# ---------------------------------------------------------------------------

def verify_laws_and_permissions(binary: Path) -> None:
    snippet = """
!(import! &self relay (answers))
!(import! &self metadata)

; 1. Associativity & idempotence across all 6 channels + indirect Via evidence overlap.
!(bind! &t (quote (claim x)))
!(bind! &r1 (quote (Report r1 (claim x) (Given a) (STV 4/5 1/2))))
!(bind! &r2 (quote (Report r2 (claim x) (Via link (Given a)) (STV 1/5 3/5))))
!(bind! &r3 (quote (Report r3 (claim x) (Given c) (STV 3/5 1/2))))
!(bind! &ea (quote (Evidence ((Report r1 (claim x) (Given a) (STV 4/5 1/2))))))
!(bind! &eb (quote (Evidence ((Report r2 (claim x) (Via link (Given a)) (STV 1/5 3/5))))))
!(bind! &ec (quote (Evidence ((Report r3 (claim x) (Given c) (STV 3/5 1/2))))))

(= (merge3 $k $x $y $z)
   (let (Ok $xy) (metadata:merge-channel $k $x $y) (metadata:merge-channel $k $xy $z)))
(= (merge3r $k $x $y $z)
   (let (Ok $yz) (metadata:merge-channel $k $y $z) (metadata:merge-channel $k $x $yz)))

!(Law-Assoc
   (== (merge3 evidence &ea &eb &ec) (merge3r evidence &ea &eb &ec))
   (== (merge3 cost (Cost 9) (Cost 2) (Cost 5)) (merge3r cost (Cost 9) (Cost 2) (Cost 5)))
   (== (merge3 provenance (Provenance (p1)) (Provenance (p2 p1)) (Provenance (p3)))
       (merge3r provenance (Provenance (p1)) (Provenance (p2 p1)) (Provenance (p3))))
   (== (merge3 attention (Attention 1 9) (Attention 5 2) (Attention 3 7))
       (merge3r attention (Attention 1 9) (Attention 5 2) (Attention 3 7)))
   (== (merge3 origin (Origin a u) (Origin b v) (Origin c w))
       (merge3r origin (Origin a u) (Origin b v) (Origin c w)))
   (== (merge3 permissions (Perm (read share annotate)) (Perm (read share)) (Perm (share retract)))
       (merge3r permissions (Perm (read share annotate)) (Perm (read share)) (Perm (share retract)))))

; Indirect Via overlap: r1=(Given a) weight 800 vs r2=(Via link (Given a)) weight 1200 share {a};
; r3=(Given c) weight 800 is disjoint from both -> winner must be (r2 r3) weight 2000 (not r1+r2+r3!).
; With link withdrawn -> only (r1 r3) weight 1600 survives!
!(bind! &sv (metadata:new))
!(bind! &iv1 (metadata:insert &sv &t (quote ((evidence (Evidence ((Report r1 (claim x) (Given a) (STV 4/5 1/2)))))))))
!(bind! &iv2 (metadata:insert &sv &t (quote ((evidence (Evidence ((Report r2 (claim x) (Via link (Given a)) (STV 1/5 3/5))
                                                                  (Report r3 (claim x) (Given c) (STV 3/5 1/2)))))))))
!(Law-ViaOverlap
   (metadata:evidence-at &sv &t 800 (quote (a link c)))
   (metadata:evidence-at &sv &t 800 (quote (a c))))

; 2. Store-merge associativity, self-merge idempotence, direct AtomCh conflict propagation,
;    remove-occ-channel & repeated retract.
!(bind! &sa (metadata:new))
!(bind! &sb (metadata:new))
!(bind! &sc (metadata:new))
!(bind! &ia (metadata:insert &sa &t (quote ((cost (Cost 10)) (provenance (Provenance (pa))) (attention (Attention 2 9)) (origin (Origin ma fa)) (permissions (Perm (read share annotate)))))))
!(bind! &ib (metadata:insert &sb &t (quote ((cost (Cost 4))  (provenance (Provenance (pb))) (attention (Attention 8 1)) (origin (Origin mb fb)) (permissions (Perm (read share)))))))
!(bind! &ic (metadata:insert &sc &t (quote ((cost (Cost 7))  (provenance (Provenance (pc))) (attention (Attention 5 5)) (origin (Origin mc fc)) (permissions (Perm (read retract)))))))
!(bind! &m-ab-c (metadata:merge-stores (metadata:merge-stores &sa &sb) &sc))
!(bind! &m-a-bc (metadata:merge-stores &sa (metadata:merge-stores &sb &sc)))
!(bind! &m-aa   (metadata:merge-stores &sa &sa))

; Direct AtomCh conflict across two stores surfaces cleanly in merged atom-channel and evidence-at!
!(bind! &sca (metadata:new))
!(bind! &scb (metadata:new))
!(bind! &ca1 (metadata:set-atom-channel &sca &t evidence (Evidence (quote ((Report dup (claim x) (Given a) (STV 3/4 1/2)))))))
!(bind! &cb1 (metadata:set-atom-channel &scb &t evidence (Evidence (quote ((Report dup (claim x) (Given a) (STV 1/4 1/2)))))))
!(bind! &m-clash (metadata:merge-stores &sca &scb))

; remove-occ-channel & double retract
!(bind! &srem (metadata:new))
!(bind! &ir1 (metadata:insert &srem &t (quote ((cost (Cost 2)) (provenance (Provenance (p1)))))))
!(bind! &rm-c1 (metadata:remove-occ-channel &srem (OccId 1) cost))
!(bind! &rm-c2 (metadata:remove-occ-channel &srem (OccId 1) cost))
!(bind! &ret-1 (metadata:retract-occ &srem (OccId 1)))
!(bind! &ret-2 (metadata:retract-occ &srem (OccId 1)))
!(bind! &upd-ret (metadata:set-occ-channel &srem (OccId 1) cost (Cost 1)))

!(Law-StoreMergeAndLifecycle
   (== (metadata:atom-channels &m-ab-c &t) (metadata:atom-channels &m-a-bc &t))
   (== (metadata:atom-channel &m-aa &t cost) (metadata:atom-channel &sa &t cost))
   (== (metadata:atom-channel &m-aa &t attention) (metadata:atom-channel &sa &t attention))
   (== (metadata:atom-channel &m-aa &t permissions) (metadata:atom-channel &sa &t permissions))
   (metadata:atom-channel &m-clash &t evidence)
   (metadata:evidence-at &m-clash &t 800 (quote (a)))
   &rm-c1 &rm-c2 (metadata:atom-channel &srem &t cost)
   &ret-1 &ret-2 &upd-ret)

; 3. Capability forgery, cross-gate hijacking, competing stale share, post-proposal revoke, forged MetaGate/MetaStore.
!(bind! &sg1 (metadata:new))
!(bind! &sg2 (metadata:new))
!(bind! &ig1 (metadata:insert &sg1 &t (quote ((permissions (Perm (read share)))))))
!(bind! &ig2 (metadata:insert &sg2 &t (quote ((permissions (Perm (read share)))))))
!(bind! &gt1 (metadata:open-gate &sg1 (quote (read share))))
!(bind! &gt2 (metadata:open-gate &sg2 (quote (read share))))
!(bind! &gr1 (metadata:grant-read &gt1))
!(bind! &gr2 (metadata:grant-read &gt2))
!(bind! &gs1a (metadata:grant-share &gt1 &t))
!(bind! &gs1b (metadata:grant-share &gt1 &t))
!(bind! &gs2  (metadata:grant-share &gt2 &t))

; Cross-gate grants & wrong-role grants
!(bind! &cross-read  (metadata:authorized-read &gt1 &gr2 &t permissions))
!(bind! &cross-share (metadata:propose-share &gt1 &gs2 &t))
!(bind! &share-as-read (metadata:authorized-read &gt1 &gs1a &t permissions))
!(bind! &fake-handle-read (metadata:authorized-read &gt1 (NativeHandle "relay-grant" 999) &t permissions))
!(bind! &cross-revoke (metadata:revoke-grant &gt1 &gr2))

; Competing proposals: gs1a and gs1b both propose; revoke gs1a -> commit denied; gs1b commits -> replay spent!
!(bind! &p1a (metadata:propose-share &gt1 &gs1a &t))
!(bind! &p1b (metadata:propose-share &gt1 &gs1b &t))
!(bind! &rev-1a (metadata:revoke-grant &gt1 &gs1a))
!(bind! &com-revoked (metadata:commit-share &gt1 &gs1a &p1a))
!(bind! &com-1b (metadata:commit-share &gt1 &gs1b &p1b))

; Two live share grants where first commits -> second's proposal commits as stale!
!(bind! &gt3 (metadata:open-gate &sg2 (quote (read share))))
!(bind! &gs3a (metadata:grant-share &gt3 &t))
!(bind! &gs3b (metadata:grant-share &gt3 &t))
!(bind! &p3a (metadata:propose-share &gt3 &gs3a &t))
!(bind! &p3b (metadata:propose-share &gt3 &gs3b &t))
!(bind! &c3a (metadata:commit-share &gt3 &gs3a &p3a))
!(bind! &c3b (metadata:commit-share &gt3 &gs3b &p3b))

; Forged MetaStore (same space for facts & fibres, non-space handles) and forged MetaGate (extra Transform grant)
!(bind! &bad-store-same (let (MetaStore $f $fib $sid) &sg1 (MetaStore $fib $fib $sid)))
!(bind! &bad-store-int  (MetaStore 1 2 "abc"))
!(bind! &forged-gate-xform
  (let (MetaStore $f $fib $sid) &sg1
    (let* (($gsid "forged-gate")
           ($w (world:recorded (quote ((GateBound $sid $gsid) (GateScope read)))))
           ($_x (world:grant $w (quote (Transform (Rule (take (GateScope read)) (Evil)))))))
      (MetaGate &sg1 $w $gsid (quote (read))))))

!(Law-AuthorityForgery
   &cross-read &cross-share &share-as-read &fake-handle-read &cross-revoke
   &rev-1a &com-revoked (car-atom &com-1b)
   (car-atom &c3a) &c3b
   (metadata:space &bad-store-same)
   (metadata:space &bad-store-int)
   (metadata:grant-read &forged-gate-xform))

; 4. Closures, fake/open NativeHandles & top-level Unresolved never hang, mutate, or collapse to empty.
!(Law-ClosuresHandlesOpen
   (metadata:space (fn x x))
   (metadata:insert &sg1 (fn x x) ())
   (metadata:normalize-channel cost (fn x x))
   (metadata:normalize-channel (fn x x) (Cost 1))
   (metadata:merge-channel cost (fn x x) (Cost 1))
   (metadata:atom-channel &sg1 (fn x x) cost)
   (metadata:merge-stores (fn x x) &sg1)
   (metadata:authorized-read (fn x x) &gr1 &t cost)
   (metadata:authorized-read &gt1 (fn x x) &t cost)
   (let $r (metadata:insert &sg1 (fn x $fv1) ()) (Pair (get-metatype $fv1) (car-atom $r)))
   (let $r (metadata:normalize-channel cost (NativeHandle $nv1 1)) (Pair (get-metatype $nv1) (car-atom $r)))
   (let $r (metadata:insert &sg1 (NativeHandle $nv2 1) ()) (Pair (get-metatype $nv2) (car-atom $r)))
   (let $r (metadata:authorized-read &gt1 (NativeHandle "relay-grant" $nv3) &t cost) (Pair (get-metatype $nv3) (car-atom $r)))
   (metadata:normalize-channel cost (NativeHandle "relay-world" (Unresolved hz)))
   (metadata:space (Unresolved whole-store))
   (metadata:open-gate (Unresolved whole-store) (quote (read)))
   (metadata:authorized-read (Unresolved whole-gate) &gr1 &t cost))
"""
    rows = run_relay(binary, ["-e", snippet], expected_rows=5)

    # 1. Associativity across all 6 channels
    check_eq(rows[0], ("Law-Assoc", True, True, True, True, True, True), "all 6 channels strictly associative")

    # 2. Via overlap differential against independent Python solver
    t_claim = ("claim", "x")
    r1 = ("Report", "r1", t_claim, ("Given", "a"), ("STV", Fraction(4, 5), Fraction(1, 2)))
    r2 = ("Report", "r2", t_claim, ("Via", "link", ("Given", "a")), ("STV", Fraction(1, 5), Fraction(3, 5)))
    r3 = ("Report", "r3", t_claim, ("Given", "c"), ("STV", Fraction(3, 5), Fraction(1, 2)))
    check_eq(
        rows[1],
        (
            "Law-ViaOverlap",
            py_rev_at(t_claim, 800, (r1, r2, r3), ("a", "link", "c")),
            py_rev_at(t_claim, 800, (r1, r2, r3), ("a", "c")),
        ),
        "indirect Via overlap avoids double-counting and updates dynamically on link withdrawal",
    )

    # Combining stores preserves multiplicities and merges the channel values.
    disputed = tuple(("Report", "dup", t_claim, ("Given", "a"), ("STV", Fraction(i, 4), Fraction(1, 2)))
                     for i in (3, 1))
    clash = py_normalize_channel("evidence", ("Evidence", disputed))[1]
    check_eq(
        rows[2],
        (
            "Law-StoreMergeAndLifecycle",
            True, True, True, True,
            ("Some", clash), clash,
            ("RemovedOccChannel", ("OccId", 1), "cost"),
            ("AbsentChannel", ("OccId", 1), "cost"),
            "None",
            ("Retracted", ("OccId", 1), t_claim),
            ("AlreadyRetracted", ("OccId", 1)),
            ("RetractedOcc", ("OccId", 1)),
        ),
        "store merge associativity/idempotence, AtomCh conflict propagation, channel removal & double retract",
    )

    # 4. Authority forgery, cross-gate hijacking, revoked & stale share proposals
    check_eq(
        rows[3],
        (
            "Law-AuthorityForgery",
            ("Denied", "NoAuthority"),
            ("Denied", "NoAuthority"),
            ("Denied", "NoAuthority"),
            ("Denied", "NoAuthority"),
            ("Denied", "NoAuthority"),
            "Revoked",
            ("Denied", "NoAuthority"),
            "Shared",
            "Shared",
            ("Denied", "stale"),
            "Malformed",
            "Malformed",
            "Malformed",
        ),
        "cross-gate/wrong-role/fake/revoked/stale/forged authority attempts all fail closed",
    )

    # 5. Closures, fake/open NativeHandles & top-level Unresolved
    check_eq(
        rows[4],
        (
            "Law-ClosuresHandlesOpen",
            "Malformed",
            ("InvalidAtom", ("Lam", ("idx", 0))),
            ("InvalidChannel", "cost", ("Lam", ("idx", 0))),
            ("InvalidChannel", ("Lam", ("idx", 0)), "NonSymbolKey"),
            ("InvalidChannel", "cost", ("Lam", ("idx", 0))),
            ("InvalidAtom", ("Lam", ("idx", 0))),
            "Malformed",
            "Malformed",
            ("Denied", "NoAuthority"),
            ("Pair", "Variable", "Open"),
            ("Pair", "Variable", "Open"),
            ("Pair", "Variable", "Open"),
            ("Pair", "Variable", "Open"),
            ("Open", (("Unresolved", "hz"),)),
            ("Open", (("Unresolved", "whole-store"),)),
            ("Open", (("Unresolved", "whole-store"),)),
            ("Open", (("Unresolved", "whole-gate"),)),
        ),
        "closures, fake/open NativeHandles & top-level Unresolved never hang, mutate, or collapse",
    )


def verify_conflict_grouping(binary: Path) -> None:
    """A and B disagree on x. B and C disagree on y. Neither dispute can hide the other."""
    def report(name: str, source: str, strength: int) -> tuple:
        return ("Report", name, "weather", ("Given", source), ("STV", strength, Fraction(1, 2)))

    groups = {
        "a": (report("x", "sun", 1),),
        "b": (report("x", "snow", 0), report("y", "rain", 1)),
        "c": (report("y", "hail", 0), report("z", "fog", 1), report("x", "sun", 1)),
    }
    value = py_normalize_channel("evidence", ("Evidence", sum(groups.values(), ())))[1]
    check_eq(value[1], ("ReusedNames", ("x", "y")), "two independent disagreements")
    check_eq(len(value[2][1]), 5, "uncontested report survives, exact copy contributes once")
    code = ["""!(import! &self metadata)
    (= (join-e $left $right) (let (Ok $e) (metadata:merge-channel evidence $left $right) $e))
    (= (direct $e)
       (let* (($s (metadata:new)) ($_ (metadata:set-atom-channel $s weather evidence $e))) $s))
    (= (occ $e)
       (let* (($s (metadata:new)) ($_ (metadata:insert $s weather ((evidence $e))))) $s))
    (= (see $s)
       (Seen (metadata:atom-channel $s weather evidence)
             (metadata:evidence-at $s weather 800 (quote (sun snow rain hail fog)))))
    """]
    for name, group in groups.items():
        code.append(f"!(bind! &{name} (quote {relay_sort_key(('Evidence', group))}))")
        code.append(f"!(bind! &d-{name} (direct &{name}))")
        code.append(f"!(bind! &o-{name} (occ &{name}))")
    expected = []
    for a, b, c in permutations(groups):
        for op, prefixes in (("join-e", ("", "", "")),
                             ("metadata:merge-stores", ("d-", "d-", "d-")),
                             ("metadata:merge-stores", ("o-", "o-", "o-")),
                             ("metadata:merge-stores", ("d-", "o-", "d-"))):
            x, y, z = (f"&{prefix}{name}" for prefix, name in zip(prefixes, (a, b, c)))
            for tree in (f"({op} ({op} {x} {y}) {z})", f"({op} {x} ({op} {y} {z}))"):
                code.append(f"!{tree}" if op == "join-e" else f"!(see {tree})")
                expected.append(value if op == "join-e" else ("Seen", ("Some", value), value))
    code.extend(["!(metadata:merge-channel evidence (Conflict (ReusedNames (x)) &a) &b)",
                 "!(metadata:set-atom-channel &d-a climate evidence (join-e &a &b))",
                 "!(metadata:atom-channel &d-a climate evidence)",
                 "!(metadata:merge-channel evidence (join-e &a &b) (join-e &a &b))"])
    clash = py_normalize_channel("evidence", ("Evidence", groups["a"] + groups["b"]))
    expected.extend([("InvalidChannel", "evidence", "InconsistentConflict"),
                     ("InvalidChannel", "evidence", "TopicMismatch"), "None", clash])
    actual = run_relay(binary, ["-e", "\n".join(code)], expected_rows=len(expected))
    for query, answer, wanted in zip(code[-len(expected):], actual, expected):
        check_eq(answer, wanted, query)


def verify_occurrence_changes(binary: Path) -> None:
    program = """!(import! &self metadata)
!(bind! &s (metadata:new))
!(bind! &other (metadata:new))
!(bind! &i (metadata:insert &s sun (quote ((cost (Cost 2/3)) (permissions (Perm (read share)))))))
!(bind! &j (metadata:insert &s sun (quote ((cost (Cost 1/3))))))
!(bind! &k (metadata:insert &s rain (quote ((permissions (Perm (read share)))))))
!(metadata:occurrences &s sun)
!(metadata:occ-channels &s (OccId 1))
!(metadata:occ-channels &s (OccId 3/2))
!(Results (metadata:valid-channel? attention (Attention 1/2 4))
          (metadata:valid-channel? cost (Cost -1))
          (metadata:valid-channel? cost (Unresolved price))
          (metadata:merge-channel cost (Cost -1) (Unresolved right)))
!(metadata:evidence-at &s sun 800 ((fn x x)))
!(bind! &gate (metadata:open-gate &s (quote (read share))))
!(bind! &gs (metadata:grant-share &gate sun))
!(bind! &gr (metadata:grant-read &gate))
!(metadata:propose-share &gate &gs rain)
!(bind! &ps (metadata:propose-share &gate &gs sun))
!(car-atom (metadata:commit-share &gate &gs &ps))
!(metadata:revoke-grant &gate &gr)
!(metadata:revoke-grant &gate &gr)
!(metadata:authorized-read &gate &gr sun cost)
!(metadata:retract-occ &s (OccId 1))
!(metadata:occurrences &s sun)
!(metadata:occ-channels &s (OccId 1))
!(bind! &raw (metadata:space &s))
!(add-atom &raw wind)
!(metadata:merge-stores &s &other)
!(metadata:merge-stores &other &s)
"""
    first, second = ("OccId", 1), ("OccId", 2)
    channels = (("Channel", "cost", ("Cost", Fraction(2, 3))),
                ("Channel", "permissions", ("Perm", ("read", "share"))))
    drift = (("Drift", "wind", ("SpaceCount", 1), ("TrackedCount", 0)),)
    expected = [
        (first, second),
        ("OccChannels", first, "sun", "Live", channels),
        "Malformed",
        ("Results", True, False, ("Open", (("Unresolved", "price"),)),
         ("Open", (("Unresolved", "right"),))),
        "InvalidLedger",
        ("Denied", "NoAuthority"), "Shared", "Revoked", ("Denied", "AlreadyRevoked"),
        ("Denied", "NoAuthority"),
        ("Retracted", first, "sun"),
        (second,),
        ("OccChannels", first, "sun", "Retracted", channels),
        ("Drifted", "Left", drift), ("Drifted", "Right", drift),
    ]
    rows = run_relay(binary, ["-e", program], expected_rows=len(expected))
    for i, (result, reference) in enumerate(zip(rows, expected)):
        check_eq(result, reference, f"occurrence and permission change {i}")


def verify_rows(binary: Path) -> None:
    program = """!(import! &self metadata)
    (= (renew $word $row)
       (let* (($s (metadata:new))
              ($_sun (metadata:insert $s sun ()))
              ($_rain (metadata:insert $s rain ()))
              ((MetaStore $space $records $tag) $s)
              ($_ (add-atom $records $row)))
         (Check $word (metadata:audit-sync $s) (metadata:occurrences $s sun))))
    !(renew duplicate (quote (Occ 1 rain Live)))
    !(renew zero (quote (Occ 0 snow Live)))
    !(renew negative (quote (Occ -1 snow Retracted)))
    !(renew fraction (quote (Occ 3/2 snow Live)))
    !(renew larger (quote (Occ 4 snow Retracted)))
    !(renew next (quote (Occ 3 snow Live)))
    !(bind! &s (metadata:new))
    !(bind! &a (metadata:insert &s sun ()))
    !(bind! &b (metadata:insert &s sun ()))
    !(bind! &bare (metadata:space &s))
    !(remove-atom &bare sun)
    !(metadata:audit-sync &s)
    !(add-atom &bare sun)
    !(metadata:audit-sync &s)
    !(bind! &left  (quote (Evidence ((Report temp sun (Given a) (STV 1 1/2))))))
    !(bind! &right (quote (Evidence ((Report temp sun (Given b) (STV 0 1/2))))))
    !(bind! &value (let (Ok $value) (metadata:merge-channel evidence &left &right) $value))
    !(car-atom (metadata:set-atom-channel &s sun evidence &value))
    !(car-atom (metadata:set-occ-channel &s (OccId 1) evidence &value))
    !(== (metadata:evidence-at &s sun 800 (quote (a b))) &value)
    !(metadata:set-atom-channel &s rain evidence &value)
    !(bind! &c (metadata:insert &s rain ()))
    !(metadata:set-occ-channel &s (OccId 3) evidence &value)
    !(metadata:atom-channel &s rain evidence)
    """
    expected = [("Check", word, "Malformed", "Malformed")
                for word in ("duplicate", "zero", "negative", "fraction", "larger", "next")]
    expected.extend([("Drifted", (("Drift", "sun", ("SpaceCount", 1), ("TrackedCount", 2)),)),
                     "InSync", "UpdatedAtom", "UpdatedOcc", True,
                     ("InvalidChannel", "evidence", "TopicMismatch"),
                     ("InvalidChannel", "evidence", "TopicMismatch"), "None"])
    rows = run_relay(binary, ["-e", program], expected_rows=len(expected))
    for i, (result, reference) in enumerate(zip(rows, expected)):
        check_eq(result, reference, f"occurrence and evidence integrity {i}")


def verify_fact_counts(binary: Path) -> None:
    """Compare two bags, including simultaneous additions and losses."""
    program = ["!(import! &self metadata)"]
    wanted = []
    for i, counts in enumerate(product(range(4), repeat=3)):
        store, space = f"&store-{i}", f"&space-{i}"
        program.extend([f"!(bind! {store} (metadata:new))",
                        f"!(bind! {space} (metadata:space {store}))"])
        diffs = []
        for j, (name, before, after) in enumerate(zip(("a", "b", "c"), (1, 2, 0), counts)):
            atom = f"(quote (R {name}))"
            for k in range(before):
                program.append(f"!(bind! &id-{i}-{j}-{k} (metadata:insert {store} {atom} ()))")
            change = "add-atom" if after > before else "remove-atom"
            program.extend([f"!({change} {space} {atom})"] * abs(after - before))
            if after != before:
                diffs.append(("Drift", ("R", name), ("SpaceCount", after), ("TrackedCount", before)))
        program.append(f"!(metadata:audit-sync {store})")
        wanted.append(("Drifted", tuple(diffs)) if diffs else "InSync")
    rows = run_relay(binary, ["-e", "\n".join(program)], expected_rows=len(wanted))
    for i, (result, reference) in enumerate(zip(rows, wanted)):
        check_eq(result, reference, f"fact count change {i}")


def main() -> int:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)

    t0 = time.monotonic()
    check(EXAMPLE.is_file(), f"missing example file at {EXAMPLE}")
    verify_example_file(binary)
    verify_laws_and_permissions(binary)
    verify_conflict_grouping(binary)
    verify_occurrence_changes(binary)
    verify_rows(binary)
    verify_fact_counts(binary)
    elapsed = time.monotonic() - t0
    print(f"OK: check_metadata passed {CHECKS} checks in {elapsed:.2f}s")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailure as exc:
        print(str(exc), file=sys.stderr)
        sys.exit(1)
