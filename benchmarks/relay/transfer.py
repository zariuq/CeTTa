#!/usr/bin/env python3
"""Leakage-checked cross-sequence recurrence transfer benchmark on frozen O2 v1.

Trains a reusable library of exact affine recurrence operator templates across
distinct O2 train classes inside Relay (lib/relay_skill.metta), then compares:
  1. same-prefix independent learner (skill:fit / learn:discover),
  2. pure cross-sequence transfer (skill:transfer), and
  3. conservative discover-or-transfer fallback (skill:discover-or-transfer)
on unseen O2 validation classes. Only the short prefix seq[:L] travels to the
Relay process; the held-out suffix seq[L:20] stays strictly in the scorer.
Test split rows are excluded from fitting and scoring while full-manifest
metadata and cross-split disjointness are still checked across all records.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Any


ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples" / "relay" / "observations" / "transfer.metta"
SKILL_LIB = ROOT / "lib" / "relay_skill.metta"

# Frozen policy constants (identical manifest digest to benchmarks/relay/learn.py).
SPLIT = "c06a1af0da17dbf68369fb6f854109464d190e69a0f5cfebb3f970ebdb0f560c"
DISCOVER_LIMIT = 4
MIN_SUPPORT = 3
DEFAULT_TRAIN_LIMIT = 1200
DEFAULT_VAL_LIMIT = 600
DEFAULT_BATCH_SIZE = 12
FROZEN_REGIMES = (
    ("primary_L8", 8, 3, 12),
    ("stress_L6", 6, 2, 14),
)


class CheckFailure(RuntimeError):
    pass


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise CheckFailure(f"FAIL: {msg}")


def check_eq(actual: Any, expected: Any, msg: str) -> None:
    if actual != expected:
        raise CheckFailure(f"FAIL: {msg}\n  expected: {expected!r}\n  actual:   {actual!r}")


def digest(items: Any) -> str:
    return sha256(json.dumps(items, separators=(",", ":")).encode()).hexdigest()


def fmt_frac(val: Fraction) -> str:
    return str(val.numerator) if val.denominator == 1 else f"{val.numerator}/{val.denominator}"


def fmt_seq(xs: tuple[Any, ...] | list[Any]) -> str:
    return "(" + " ".join(fmt_frac(x) if isinstance(x, Fraction) else str(x) for x in xs) + ")"


# ---------------------------------------------------------------------------
# Strict S-expression parser for Relay output lines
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
                raise CheckFailure(f"unterminated string literal in S-expr: {text!r}")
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
            raise CheckFailure(f"unexpected EOF parsing S-expr: {text!r}")
        kind, val = tokens[pos]
        if kind == "P" and val == "(":
            pos += 1
            items: list[Any] = []
            while pos < len(tokens) and not (tokens[pos][0] == "P" and tokens[pos][1] == ")"):
                items.append(parse_one())
            if pos >= len(tokens):
                raise CheckFailure(f"missing closing paren in S-expr: {text!r}")
            pos += 1
            return tuple(items)
        if kind == "P":
            raise CheckFailure(f"unexpected closing paren in S-expr: {text!r}")
        pos += 1
        if kind == "S":
            return ("STR", val)
        return parse_atom(val)

    res = parse_one()
    if pos != len(tokens):
        raise CheckFailure(f"trailing tokens in S-expr: {tokens[pos:]!r}")
    return res


def parse_relay_lines(stdout: str, expected_rows: int | None = None) -> list[Any]:
    rows: list[Any] = []
    for raw in stdout.splitlines():
        line = raw.strip()
        if not line:
            continue
        check(line.startswith("[") and line.endswith("]"), f"unexpected Relay line: {line[:160]!r}")
        inner = line[1:-1].strip()
        if inner == "()":
            continue
        rows.append(parse_sexp(inner))
    if expected_rows is not None:
        check_eq(len(rows), expected_rows, "Relay output row count")
    return rows


def tagged_dict(section: Any, tag: str) -> dict[str, tuple[Any, ...]]:
    check(isinstance(section, tuple) and len(section) >= 1 and section[0] == tag,
          f"expected section {tag}, got {section!r}")
    out: dict[str, tuple[Any, ...]] = {}
    for entry in section[1:]:
        check(isinstance(entry, tuple) and len(entry) >= 2 and isinstance(entry[0], str),
              f"malformed field in {tag}: {entry!r}")
        check(entry[0] not in out, f"duplicate field {entry[0]} in {tag}")
        out[entry[0]] = entry[1:]
    return out


# ---------------------------------------------------------------------------
# Independent exact-rational Python reference oracle
# ---------------------------------------------------------------------------

def python_extend(init: tuple[Fraction, ...], cs: tuple[Fraction, ...], n: int) -> tuple[Fraction, ...]:
    k = len(init)
    win = list(init)
    out: list[Fraction] = []
    for _ in range(n):
        nxt = cs[0] + sum(cs[j + 1] * win[j] for j in range(k))
        out.append(nxt)
        win = win[1:] + [nxt] if k > 0 else []
    return tuple(out)


def python_check_rule(init: tuple[Fraction, ...], cs: tuple[Fraction, ...], seq: tuple[int, ...]) -> bool:
    k = len(init)
    if len(seq) <= k or len(cs) != k + 1:
        return False
    fseq = tuple(Fraction(x) for x in seq)
    if init != fseq[:k]:
        return False
    return python_extend(init, cs, len(seq) - k) == fseq[k:]


def python_discover(xs: tuple[int, ...], max_k: int = DISCOVER_LIMIT) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...]] | None:
    for k in range(max_k + 1):
        if 2 * k >= len(xs):
            break
        m = [[Fraction(1), *map(Fraction, xs[i:i + k + 1])] for i in range(len(xs) - k)]
        for col in range(k + 1):
            pivot = next((i for i in range(col, len(m)) if m[i][col]), None)
            if pivot is None:
                break
            m[col], m[pivot] = m[pivot], m[col]
            unit = m[col] = [v / m[col][col] for v in m[col]]
            for i, row in enumerate(m):
                if i != col and row[col]:
                    m[i] = [v - row[col] * u for v, u in zip(row, unit)]
        else:
            if any(row[-1] for row in m[k + 1:]):
                continue
            cs = tuple(m[j][-1] for j in range(k + 1))
            init = tuple(Fraction(x) for x in xs[:k])
            if python_check_rule(init, cs, xs):
                return init, cs
    return None


def python_specialize(weights: tuple[Fraction, ...], prefix: tuple[int, ...], min_checks: int) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...]] | None:
    k = len(weights)
    if len(prefix) < k + 1 + min_checks:
        return None
    init = tuple(Fraction(x) for x in prefix[:k])
    c0 = Fraction(prefix[k]) - sum(weights[j] * init[j] for j in range(k))
    cs = (c0,) + weights
    if python_check_rule(init, cs, prefix):
        return init, cs
    return None


def python_transfer(
    templates: list[tuple[tuple[Fraction, ...], int, tuple[str, ...]]],
    prefix: tuple[int, ...],
    min_checks: int,
    horizon: int,
) -> tuple[str, Any]:
    raw_matches = []
    for weights, cnt, ids in templates:
        spec = python_specialize(weights, prefix, min_checks)
        if spec is not None:
            init, cs = spec
            raw_matches.append((weights, init, cs, cnt, ids))
    if not raw_matches:
        return "abstain_no_match", None
    max_k = max(len(m[0]) for m in raw_matches)
    eq_steps = 2 * max_k + 1 - len(prefix)
    cmp_n = max(horizon, eq_steps)
    scored = []
    for weights, init, cs, cnt, ids in raw_matches:
        k = len(weights)
        start_win = tuple(Fraction(x) for x in prefix[len(prefix) - k:]) if k > 0 else ()
        cmp_fc = python_extend(start_win, cs, cmp_n)
        scored.append((weights, init, cs, cnt, ids, cmp_fc))
    first_fc = scored[0][5]
    if any(m[5] != first_fc for m in scored[1:]):
        return "competing", [(m[0], m[1], m[2], m[5][:horizon], m[3]) for m in scored]
    # Exact tie-break matching lib/relay_skill.metta: min order, max support, lexical weights.
    best = min(scored, key=lambda m: (len(m[0]), -m[3], m[0]))
    weights, init, cs, cnt, ids, cmp_fc = best
    return "transferred", (weights, init, cs, cnt, ids, cmp_fc[:horizon], len(scored))


# ---------------------------------------------------------------------------
# Phase 0: Verify standalone examples/relay/observations/transfer.metta
# ---------------------------------------------------------------------------

def verify_transfer_example(binary: Path) -> float:
    t0 = time.monotonic()
    run = subprocess.run(
        [str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)],
        cwd=ROOT,
        timeout=90,
        capture_output=True,
        text=True,
    )
    if run.returncode or run.stderr:
        raise CheckFailure(f"transfer.metta failed rc={run.returncode} stderr={run.stderr[:300]!r}")
    rows = parse_relay_lines(run.stdout, expected_rows=6)

    sec1 = tagged_dict(rows[0], "LibrarySection")
    check_eq(sec1["DuplicateIdRejected"], ("DuplicateSource",), "example DuplicateSource")
    check_eq(sec1["DuplicatePrefixRejected"], ("DuplicatePrefix", "cube_a"), "example DuplicatePrefix")
    check_eq(sec1["SingleSourceNotSupported"], ((),), "example single-source excluded")
    check_eq(sec1["BatchCounts"], (("Counts", 11, 1, 1),), "example batch counts")
    check_eq(len(sec1["SupportedTemplates"][0]), 5, "example 5 supported templates")
    check_eq(sec1["Geom3Excluded"], (("Provenance", ("Live", ("geom3_one",)), ("Withdrawn", ())),), "example geom3 provenance")
    check_eq(sec1["QuadProvenance"], (("Provenance", ("Live", ("quad_a", "quad_b", "quad_c")), ("Withdrawn", ())),), "example quad provenance")

    sec2 = tagged_dict(rows[1], "ShortPrefixSection")
    check_eq(sec2["IndepCube6"], ("Unresolved",), "example IndepCube6 Unresolved")
    check_eq(
        sec2["TransferCube6"],
        ((
            "Result",
            ("Template", (1, -3, 3)),
            ("Provenance", 2, ("cube_a", "cube_b")),
            (644, 1024, 1530, 2180),
            (("Answers", (644,)), ("Answers", (1024,)), ("Answers", (1530,)), ("Answers", (2180,))),
            (644, 1024, 1530, 2180),
            True,
        ),),
        "example TransferCube6 forecast, query, apply & image equality",
    )
    check_eq(sec2["IndepQuart8"], ("Unresolved",), "example IndepQuart8 Unresolved")
    check_eq(
        sec2["TransferQuart8"],
        ((
            "Result",
            ("Template", (-1, 4, -6, 4)),
            ("Provenance", 2, ("quart_a", "quart_b")),
            (3971, 6402, 9803, 14402),
            (("Answers", (3971,)), ("Answers", (6402,)), ("Answers", (9803,)), ("Answers", (14402,))),
            True,
        ),),
        "example TransferQuart8 forecast, query & image equality",
    )
    check_eq(sec2["LocalShadowIntact"], (("LocalShadow", 6), ("Answers", (644,)), 644), "example module isolation")

    sec3 = tagged_dict(rows[2], "CompetitionSection")
    check_eq(
        sec3["NestedAgreement"],
        (("Agreed", ("Template", (1,)), ("Provenance", 2, ("arith_a", "arith_b")), 3, (13, 15, 17, 19), True),),
        "example nested polynomial agreement selects order 1 with image equality",
    )
    comp = sec3["CompetingPrefix"][0]
    check_eq(
        comp,
        (
            "Competing",
            (1, 2, 4, 7),
            (
                ("Forecast", ("Template", (-1, 2)), ("Recurrence", (1, 2), (1, -1, 2)), (11, 16, 22), ("Provenance", 3, ("quad_a", "quad_b", "quad_c"))),
                ("Forecast", ("Template", (1, 1)), ("Recurrence", (1, 2), (1, 1, 1)), (12, 20, 33), ("Provenance", 2, ("fib_a", "fib_b"))),
            ),
        ),
        "example Competing full templates, rules, forecasts & provenance",
    )
    check_eq(sec3["ResolvedToQuad"], (("Resolved", ("Template", (-1, 2)), (16, 22, 29)),), "example ResolvedToQuad")
    check_eq(sec3["ResolvedToFib"], (("Resolved", ("Template", (1, 1)), (20, 33, 54)),), "example ResolvedToFib")
    check_eq(sec3["AbstainPrimes"], (("Abstain", "NoMatchingTemplate", (2, 3, 5, 7, 11, 13, 17, 19)),), "example AbstainPrimes")

    sec4 = tagged_dict(rows[3], "WrongNeighbourSection")
    check_eq(sec4["WrongQuadRevise"], (("Counterexample", 6, 36, 37, ("Observations", (0, 1, 4, 9, 16, 25, 37))),), "example wrong quad")
    check_eq(sec4["WrongCubeRevise"], (("Counterexample", 6, 216, 217, ("Observations", (0, 1, 8, 27, 64, 125, 217))),), "example wrong cube")
    check_eq(sec4["PureTransferMissingOp"], (("Abstain", "NoMatchingTemplate", (1, 3, 7, 15, 31, 63)),), "example missing op abstains")
    check_eq(sec4["CombinedDirect"], (("DirectOk", (127, 255, 511)),), "example combined direct")
    check_eq(sec4["CombinedTransfer"], (("TransferOk", ("Template", (1, -3, 3)), (644, 1024, 1530, 2180)),), "example combined transfer")

    sec5 = tagged_dict(rows[4], "WithdrawalSection")
    check_eq(sec5["CubeProvAfterWithdraw"], (("Provenance", ("Live", ("cube_b",)), ("Withdrawn", ("cube_a",))),), "example cube withdrawn prov")
    check_eq(sec5["CubeAbstainsAfterWithdraw"], (("Abstain", "NoMatchingTemplate", (2, 4, 24, 80, 190, 372)),), "example cube abstains after withdraw")
    check_eq(sec5["WithdrawTwice"], ("UnknownSource",), "example withdraw twice")
    check_eq(sec5["ReaddWithdrawnId"], ("DuplicateSource",), "example readd withdrawn id")
    check_eq(sec5["QuadProvSurvives"], (("Provenance", ("Live", ("quad_b", "quad_c")), ("Withdrawn", ("quad_a",))),), "example quad prov survives")
    check_eq(sec5["QuadStillTransfers"], (("Survived", ("Template", (-1, 2)), ("Provenance", 2, ("quad_b", "quad_c")), (50, 65, 82)),), "example quad survives")
    check_eq(sec5["CompetitionClearsOnWithdraw"], (("ResolvedByWithdraw", ("Template", (-1, 2)), ("Provenance", 2, ("quad_b", "quad_c")), (11, 16, 22)),), "example competition clears")

    sec6 = tagged_dict(rows[5], "RefusalSection")
    check_eq(sec6["InvalidMinSupport"], ("InvalidSupportThreshold", "InvalidSupportThreshold"), "example InvalidMinSupport")
    check_eq(sec6["InvalidMinChecks"], ("InvalidCheckMargin", "InvalidCheckMargin"), "example InvalidMinChecks")
    check_eq(sec6["InvalidHorizon"], ("InvalidHorizon",), "example InvalidHorizon")
    check_eq(sec6["NonExactFloat"], ("Malformed", "Malformed"), "example NonExactFloat")
    for key in ("ForgedDupId", "ForgedDupPref", "ForgedBadCert", "ForgedBadWeights",
                "ForgedBankSharedIds", "ForgedBankDupTmpl"):
        check_eq(sec6[key], ("Malformed",), f"example {key}")
    check_eq(sec6["OpenVarNonMut"], (("Pair", "Variable", "Malformed"),) * 6, "example OpenVarNonMut")
    return time.monotonic() - t0


# ---------------------------------------------------------------------------
# Frozen O2 v1 dataset loader (strictly train + val only, zero leakage)
# ---------------------------------------------------------------------------

def load_o2_train_and_val(folder: Path, manifest: Path) -> tuple[list[tuple[str, tuple[int, ...]]], list[tuple[str, tuple[int, ...]]], dict[str, int]]:
    frozen = manifest.read_bytes()
    if sha256(frozen).hexdigest() != SPLIT:
        raise CheckFailure("wrong v1 split digest")
    plan = json.loads(frozen)
    del frozen

    seen: dict[str, str] = {}
    train_by_class: dict[str, tuple[int, ...]] = {}
    val_by_class: dict[str, tuple[int, ...]] = {}
    train_components: set[str] = set()
    val_components: set[str] = set()
    train_prefix16: set[str] = set()
    val_prefix16: set[str] = set()
    raw_counts = Counter()
    used = 0

    for part in ("train", "val"):
        with (folder / f"{part}.jsonl").open() as f:
            for line in f:
                raw = json.loads(line)
                if raw["validation_status"] != "ok" or raw["anum"] == 40:
                    continue
                tag = plan["records"][used]
                seq = raw["seq_prefix"]
                if (tag["record_id"] != used
                        or tag["anum"] != raw["anum"]
                        or tag["program_sha256"] != digest(raw["program_tokens"])
                        or tag["prefix16_sha256"] != digest(seq[:16])
                        or any(type(x) is not int for x in seq)):
                    raise CheckFailure(f"O2 row drift at record_id={used}")
                used += 1
                sp = tag["split"]
                for field in ("e_class_id", "prefix16_sha256", "component_id"):
                    if seen.setdefault(tag[field], sp) != sp:
                        raise CheckFailure(f"split leakage via {field}")
                raw_counts[f"rows_{sp}"] += 1
                if sp == "test":
                    continue
                if len(seq) < 20:
                    raw_counts[f"short_{sp}"] += 1
                    continue
                row_seq = tuple(seq[:20])
                cid = tag["e_class_id"]
                if sp == "train":
                    train_components.add(tag["component_id"])
                    train_prefix16.add(tag["prefix16_sha256"])
                    train_by_class.setdefault(cid, row_seq)
                elif sp == "val":
                    val_components.add(tag["component_id"])
                    val_prefix16.add(tag["prefix16_sha256"])
                    val_by_class.setdefault(cid, row_seq)

    check_eq(used, 106982, "O2 corpus record count")
    check_eq(raw_counts["rows_train"], plan["counts"]["splits"]["train"], "O2 train count")
    check_eq(raw_counts["rows_val"], plan["counts"]["splits"]["val"], "O2 val count")
    check_eq(raw_counts["rows_test"], plan["counts"]["splits"]["test"], "O2 test metadata verified; excluded from fitting/scoring")

    check(set(train_by_class).isdisjoint(val_by_class), "train/val e_class_id disjoint")
    check(train_components.isdisjoint(val_components), "train/val component_id disjoint")
    check(train_prefix16.isdisjoint(val_prefix16), "train/val prefix16 disjoint")

    train_classes = sorted(train_by_class.items(), key=lambda kv: kv[0])
    val_classes = sorted(val_by_class.items(), key=lambda kv: kv[0])
    meta = {
        "total_records": used,
        "train_rows": raw_counts["rows_train"],
        "train_short": raw_counts["short_train"],
        "train_eligible_classes": len(train_classes),
        "val_rows": raw_counts["rows_val"],
        "val_short": raw_counts["short_val"],
        "val_eligible_classes": len(val_classes),
    }
    return train_classes, val_classes, meta


# ---------------------------------------------------------------------------
# Phase 1: Train cross-sequence template library in Relay
# ---------------------------------------------------------------------------

TRAIN_CLIENT = """!(import! &self skill)
!(import! &self learn)
(= (train-one $id $prefix)
   (case (skill:observe-source (skill:library-empty) $id $prefix 4)
     (((Learned $l $sid (Template $w) (Recurrence $init $cs))
       (Fit $sid $w $init $cs))
      ((Unlearned $sid $why $same) (Skip $sid $why))
      ($other (Err $id $other)))))
"""


def train_library_in_relay(
    binary: Path,
    train_subset: list[tuple[str, tuple[int, ...]]],
    batch_size: int,
) -> tuple[list[tuple[str, tuple[int, ...], tuple[Fraction, ...], tuple[Fraction, ...], tuple[Fraction, ...]]], list[tuple[tuple[Fraction, ...], int, tuple[str, ...]]], int, float]:
    t0 = time.monotonic()
    discovered: list[tuple[str, tuple[int, ...], tuple[Fraction, ...], tuple[Fraction, ...], tuple[Fraction, ...]]] = []
    seen_prefixes: dict[tuple[int, ...], str] = {}
    dup_prefix_records: list[tuple[str, str, tuple[int, ...], tuple[Fraction, ...], tuple[Fraction, ...]]] = []

    for start in range(0, len(train_subset), batch_size):
        batch = train_subset[start:start + batch_size]
        lines = [TRAIN_CLIENT]
        for cid, seq in batch:
            lines.append(f"!(train-one {cid} (quote {fmt_seq(seq[:16])}))\n")
        run = subprocess.run(
            [str(binary), "--quiet", "--lang", "relay", "-e", "".join(lines)],
            cwd=ROOT,
            timeout=90,
            capture_output=True,
            text=True,
        )
        if run.returncode or run.stderr:
            raise CheckFailure(f"train batch {start} failed: rc={run.returncode} stderr={run.stderr[:300]!r}")
        rows = parse_relay_lines(run.stdout, expected_rows=len(batch))
        for (cid, seq), row in zip(batch, rows, strict=True):
            pref16 = seq[:16]
            ref = python_discover(pref16, DISCOVER_LIMIT)
            if ref is None:
                check_eq(row, ("Skip", cid, "Unresolved"), f"train mismatch on {cid}")
            else:
                exp_init, exp_cs = ref
                exp_w = exp_cs[1:]
                check(row[0] == "Fit" and row[1] == cid, f"train expected Fit for {cid}, got {row!r}")
                got_w = tuple(Fraction(x) for x in row[2])
                got_init = tuple(Fraction(x) for x in row[3])
                got_cs = tuple(Fraction(x) for x in row[4])
                check_eq((got_w, got_init, got_cs), (exp_w, exp_init, exp_cs), f"Relay vs Python train fit on {cid}")
                if pref16 in seen_prefixes:
                    dup_prefix_records.append((cid, seen_prefixes[pref16], pref16, got_init, got_cs))
                    continue
                seen_prefixes[pref16] = cid
                discovered.append((cid, pref16, got_w, got_init, got_cs))

    by_weights: dict[tuple[Fraction, ...], list[tuple[str, tuple[int, ...], tuple[Fraction, ...], tuple[Fraction, ...]]]] = defaultdict(list)
    for cid, pref16, w, init, cs in discovered:
        by_weights[w].append((cid, pref16, init, cs))

    supported_templates: list[tuple[tuple[Fraction, ...], int, tuple[str, ...]]] = []
    supporting_records: list[tuple[str, tuple[int, ...], tuple[Fraction, ...], tuple[Fraction, ...], tuple[Fraction, ...]]] = []
    supporting_ids: set[str] = set()
    for w, entries in sorted(by_weights.items(), key=lambda kv: (-len(kv[1]), len(kv[0]), kv[0])):
        if len(entries) >= MIN_SUPPORT:
            ids = tuple(e[0] for e in entries)
            supported_templates.append((w, len(ids), ids))
            for cid, pref16, init, cs in entries:
                supporting_records.append((cid, pref16, w, init, cs))
                supporting_ids.add(cid)

    # Cross-check the assembled library directly inside Relay via skill:record-all & skill:templates,
    # and verify Relay rejects any real duplicate-prefix collision whose owner is in the library!
    checked_items = " ".join(
        f"(Checked {cid} {fmt_seq(pref16)} (Recurrence {fmt_seq(init)} {fmt_seq(cs)}))"
        for cid, pref16, w, init, cs in supporting_records
    )
    verify_lines = [
        "!(import! &self skill)\n",
        f"!(bind! &lib (let (Batch $l $ok $dup $skip) (skill:record-all (skill:library-empty) (quote ({checked_items}))) $l))\n",
    ]
    dup_probes = [d for d in dup_prefix_records if d[1] in supporting_ids]
    for dup_cid, owner_cid, pref16, init, cs in dup_probes:
        verify_lines.append(
            f"!(DupProbe {dup_cid} {owner_cid} (car-atom (skill:record-checked &lib {dup_cid} "
            f"(quote {fmt_seq(pref16)}) (quote (Recurrence {fmt_seq(init)} {fmt_seq(cs)})))))\n"
        )
    verify_lines.append(f"!(LibCheck (skill:templates &lib {MIN_SUPPORT}))\n")
    vrun = subprocess.run(
        [str(binary), "--quiet", "--lang", "relay", "-e", "".join(verify_lines)],
        cwd=ROOT,
        timeout=90,
        capture_output=True,
        text=True,
    )
    if vrun.returncode or vrun.stderr:
        raise CheckFailure(f"Relay library assembly check failed: rc={vrun.returncode} stderr={vrun.stderr[:300]!r}")
    vrows = parse_relay_lines(vrun.stdout, expected_rows=1 + len(dup_probes))
    for (dup_cid, owner_cid, _, _, _), drow in zip(dup_probes, vrows[:len(dup_probes)], strict=True):
        check_eq(drow, ("DupProbe", dup_cid, owner_cid, "DuplicatePrefix"), "Relay must reject real duplicate-prefix train row")
    lib_row = vrows[-1]
    check(lib_row[0] == "LibCheck", f"bad LibCheck row: {lib_row!r}")
    relay_tmpls = []
    for item in lib_row[1]:
        check(item[0] == "Supported" and item[1][0] == "Template", f"bad Supported entry: {item!r}")
        relay_tmpls.append((tuple(Fraction(x) for x in item[1][1]), item[2], tuple(item[3])))
    check_eq(relay_tmpls, supported_templates, "Relay skill:templates matches Python aggregation & provenance exactly")

    return supporting_records, supported_templates, len(dup_prefix_records), time.monotonic() - t0


# ---------------------------------------------------------------------------
# Phase 2: Blind held-out evaluation on unseen validation classes
# ---------------------------------------------------------------------------

def build_eval_header(supporting_records: list[tuple[str, tuple[int, ...], tuple[Fraction, ...], tuple[Fraction, ...], tuple[Fraction, ...]]]) -> str:
    checked_items = " ".join(
        f"(Checked {cid} {fmt_seq(pref16)} (Recurrence {fmt_seq(init)} {fmt_seq(cs)}))"
        for cid, pref16, w, init, cs in supporting_records
    )
    parts = [
        "!(import! &self skill)\n",
        "!(import! &self learn)\n",
        "!(import! &self image)\n",
        f"!(bind! &lib (let (Batch $l $ok $dup $skip) (skill:record-all (skill:library-empty) (quote ({checked_items}))) $l))\n",
        f"!(bind! &bank (skill:prepare-bank &lib {MIN_SUPPORT}))\n",
    ]
    parts.append("""
(= (img-key $hyp)
   (let (RelayImage 1 $key $body) (skill:image $hyp) $key))
(= (mod-records $hyp)
   (let (Hypothesis $p $r $m) $hyp (- (size-atom (module:inspect $m)) 1)))
(= (query-all $hyp)
   (map-atom (range-atom 0 20) $i (skill:query $hyp $i)))
(= (eval-indep $prefix $horizon)
   (case (skill:fit $prefix 4)
     (((Candidate $p $rule)
       (case (skill:admit (Candidate $p $rule))
         (((Hypothesis $hp $hr $hm)
           (IndepFit $hr (learn:forecast $hr $hp $horizon)
                     (query-all (Hypothesis $hp $hr $hm))
                     (img-key (Hypothesis $hp $hr $hm))
                     (mod-records (Hypothesis $hp $hr $hm))))
          ($bad (IndepErr $bad)))))
      (Unresolved IndepOpen)
      ($other (IndepErr $other)))))
(= (eval-transfer $prefix $min-chk $horizon)
   (case (skill:transfer-from &bank $prefix $min-chk $horizon)
     (((Transferred $hyp (Template $w) (Provenance $cnt $ids) $ag $fc)
       (let (Candidate $hp $hr) (skill:evidence $hyp)
         (TrFit $w $cnt (size-atom $ag) $hr $fc
                (query-all $hyp) (img-key $hyp) (mod-records $hyp))))
      ((Competing $p $entries)
       (TrComp (size-atom $entries)
               (map-atom $entries $e (case $e (((Forecast (Template $w) $r $fc $pr) (CF $w $fc)) ($o $o))))))
      ((Abstain $why $p) (TrAbstain $why))
      ($other (TrErr $other)))))
(= (eval-combined-tag $prefix $min-chk $horizon)
   (case (skill:discover-or-transfer-from &bank $prefix 4 $min-chk $horizon)
     (((Direct $hyp $fc) (CombDirect (img-key $hyp)))
      ((Transferred $hyp $t $pr $ag $fc) (CombTrans (img-key $hyp)))
      ((Competing $p $entries) CombComp)
      ((Abstain $why $p) (CombAbstain $why))
      ($other (CombErr $other)))))
(= (eval-row $cid $prefix $min-chk $horizon)
   (EvalRow $cid
            (eval-indep $prefix $horizon)
            (eval-transfer $prefix $min-chk $horizon)
            (eval-combined-tag $prefix $min-chk $horizon)))
""")
    return "".join(parts)


def verify_full16_image_keys(
    binary: Path,
    rules: list[tuple[str, tuple[int, ...], tuple[Fraction, ...], tuple[Fraction, ...]]],
    batch_size: int,
) -> dict[str, str]:
    """Compute canonical skill:image keys in Relay for ground-truth full-16 fits."""
    out: dict[str, str] = {}
    if not rules:
        return out
    hdr = """!(import! &self skill)
!(import! &self learn)
!(import! &self image)
(= (full-key $cid $pref $rule)
   (case (skill:admit (Candidate $pref $rule))
     (((Hypothesis $p $r $m)
       (let (RelayImage 1 $key $body) (skill:image (Hypothesis $p $r $m))
         (FullKey $cid $key)))
      ($bad (FullErr $cid $bad)))))
"""
    for start in range(0, len(rules), batch_size):
        batch = rules[start:start + batch_size]
        lines = [hdr]
        for cid, pref16, init, cs in batch:
            lines.append(f"!(full-key {cid} (quote {fmt_seq(pref16)}) (quote (Recurrence {fmt_seq(init)} {fmt_seq(cs)})))\n")
        run = subprocess.run(
            [str(binary), "--quiet", "--lang", "relay", "-e", "".join(lines)],
            cwd=ROOT,
            timeout=90,
            capture_output=True,
            text=True,
        )
        if run.returncode or run.stderr:
            raise CheckFailure(f"full16 image key batch failed: rc={run.returncode} stderr={run.stderr[:250]!r}")
        rows = parse_relay_lines(run.stdout, expected_rows=len(batch))
        for (cid, _, _, _), row in zip(batch, rows, strict=True):
            check(row[0] == "FullKey" and row[1] == cid and isinstance(row[2], tuple) and row[2][0] == "STR",
                  f"bad FullKey row: {row!r}")
            out[cid] = row[2][1]
    return out


def evaluate_regime(
    binary: Path,
    header: str,
    templates: list[tuple[tuple[Fraction, ...], int, tuple[str, ...]]],
    train_subset: list[tuple[str, tuple[int, ...]]],
    val_subset: list[tuple[str, tuple[int, ...]]],
    regime_name: str,
    prefix_len: int,
    min_checks: int,
    horizon: int,
    batch_size: int,
) -> dict[str, Any]:
    t0 = time.monotonic()
    train_short_prefixes = {seq[:prefix_len] for _, seq in train_subset}
    indep_counts: Counter[str] = Counter()
    trans_counts: Counter[str] = Counter()
    comb_counts: Counter[str] = Counter()
    bucket_totals: Counter[str] = Counter()
    bucket_counts: dict[str, dict[str, Counter[str]]] = {
        "novel": {"independent": Counter(), "transfer_only": Counter(), "discover_plus_transfer": Counter()},
        "repeated": {"independent": Counter(), "transfer_only": Counter(), "discover_plus_transfer": Counter()},
    }
    transitions: Counter[tuple[str, str]] = Counter()
    per_template: dict[str, Counter[str]] = defaultdict(Counter)
    next4_solved = Counter()
    code_eq = Counter()
    mod_records_indep: Counter[int] = Counter()
    mod_records_trans: Counter[int] = Counter()
    sample_wins: list[dict[str, Any]] = []
    sample_wrong_neighbours: list[dict[str, Any]] = []
    transfer_image_keys: dict[str, str] = {}
    full16_check_targets: list[tuple[str, tuple[int, ...], tuple[Fraction, ...], tuple[Fraction, ...]]] = []

    for start in range(0, len(val_subset), batch_size):
        batch = val_subset[start:start + batch_size]
        lines = [header]
        for cid, seq in batch:
            # STRICT BLINDNESS: only seq[:prefix_len] travels to Relay!
            lines.append(f"!(eval-row {cid} (quote {fmt_seq(seq[:prefix_len])}) {min_checks} {horizon})\n")
        run = subprocess.run(
            [str(binary), "--quiet", "--lang", "relay", "-e", "".join(lines)],
            cwd=ROOT,
            timeout=90,
            capture_output=True,
            text=True,
        )
        if run.returncode or run.stderr:
            raise CheckFailure(f"{regime_name} batch {start} failed: rc={run.returncode} stderr={run.stderr[:300]!r}")
        rows = parse_relay_lines(run.stdout, expected_rows=len(batch))

        for (cid, seq), row in zip(batch, rows, strict=True):
            check(row[0] == "EvalRow" and row[1] == cid and len(row) == 5, f"bad EvalRow: {row!r}")
            indep_res, trans_res, comb_res = row[2], row[3], row[4]
            pref = seq[:prefix_len]
            fseq = tuple(Fraction(x) for x in seq)
            truth_tail = fseq[prefix_len:]
            truth_next4 = fseq[prefix_len:prefix_len + 4]

            # 1. Verify Independent baseline against Python reference
            ref_ind = python_discover(pref, DISCOVER_LIMIT)
            ind_img = None
            ind_rule_py = None
            if ref_ind is None:
                check_eq(indep_res, "IndepOpen", f"{regime_name} indep open mismatch on {cid}")
                ind_status = "abstain_open"
            else:
                r_init, r_cs = ref_ind
                ind_rule_py = (r_init, r_cs)
                exp_fc = python_extend(tuple(Fraction(x) for x in pref[len(pref) - len(r_init):]) if r_init else (), r_cs, horizon)
                exp_all = fseq[:prefix_len] + exp_fc
                check(indep_res[0] == "IndepFit", f"{regime_name} expected IndepFit on {cid}, got {indep_res!r}")
                got_rule, got_fc, got_q, got_img, got_recs = indep_res[1:]
                check_eq(got_rule[0], "Recurrence", f"{cid} indep rule tag")
                check_eq(tuple(Fraction(x) for x in got_rule[1]), r_init, f"{cid} indep init")
                check_eq(tuple(Fraction(x) for x in got_rule[2]), r_cs, f"{cid} indep cs")
                check_eq(tuple(Fraction(x) for x in got_fc), exp_fc, f"{cid} indep forecast")
                exp_q = tuple(("Answers", (v.numerator if v.denominator == 1 else v,)) for v in exp_all)
                check_eq(got_q, exp_q, f"{cid} indep isolated module query == forecast")
                check(isinstance(got_img, tuple) and got_img[0] == "STR", f"{cid} indep image key")
                ind_img = got_img[1]
                mod_records_indep[got_recs] += 1
                ind_status = "solved" if exp_fc == truth_tail else "miss"
                if exp_fc[:4] == truth_next4:
                    next4_solved["independent"] += 1
            indep_counts[ind_status] += 1

            # 2. Verify Transfer against Python reference
            ref_kind, ref_payload = python_transfer(templates, pref, min_checks, horizon)
            tr_img = None
            tr_rule_py = None
            if ref_kind == "abstain_no_match":
                check_eq(trans_res, ("TrAbstain", "NoMatchingTemplate"), f"{regime_name} abstain mismatch on {cid}")
                tr_status = "abstain_no_match"
            elif ref_kind == "competing":
                check(trans_res[0] == "TrComp" and len(trans_res) == 3, f"{regime_name} expected TrComp on {cid}, got {trans_res!r}")
                check_eq(trans_res[1], len(ref_payload), f"{cid} competing count")
                got_comp = [
                    (tuple(Fraction(x) for x in cf[1]), tuple(Fraction(x) for x in cf[2]))
                    for cf in trans_res[2]
                ]
                for cf in trans_res[2]:
                    check(isinstance(cf, tuple) and len(cf) == 3 and cf[0] == "CF", f"{cid} malformed CF entry: {cf!r}")
                exp_comp = [(m[0], m[3]) for m in ref_payload]
                check_eq(got_comp, exp_comp, f"{cid} competing templates & forecasts mismatch")
                tr_status = "abstain_competing"
            else:
                rw, r_init, r_cs, r_cnt, r_ids, r_fc, r_ag = ref_payload
                tr_rule_py = (r_init, r_cs)
                exp_all = fseq[:prefix_len] + r_fc
                check(trans_res[0] == "TrFit", f"{regime_name} expected TrFit on {cid}, got {trans_res!r}")
                got_w, got_cnt, got_ag, got_rule, got_fc, got_q, got_img, got_recs = trans_res[1:]
                check_eq(tuple(Fraction(x) for x in got_w), rw, f"{cid} transfer template weights")
                check_eq(got_cnt, r_cnt, f"{cid} transfer support count")
                check_eq(got_ag, r_ag, f"{cid} transfer agreeing template count")
                check_eq(tuple(Fraction(x) for x in got_rule[1]), r_init, f"{cid} transfer init")
                check_eq(tuple(Fraction(x) for x in got_rule[2]), r_cs, f"{cid} transfer cs")
                check_eq(tuple(Fraction(x) for x in got_fc), r_fc, f"{cid} transfer forecast")
                exp_q = tuple(("Answers", (v.numerator if v.denominator == 1 else v,)) for v in exp_all)
                check_eq(got_q, exp_q, f"{cid} transfer isolated module query == forecast")
                check(isinstance(got_img, tuple) and got_img[0] == "STR", f"{cid} transfer image key")
                tr_img = got_img[1]
                mod_records_trans[got_recs] += 1
                tkey = fmt_seq(rw)
                if r_fc == truth_tail:
                    tr_status = "solved"
                    per_template[tkey]["solved"] += 1
                    transfer_image_keys[cid] = tr_img
                    full16_ref = python_discover(seq[:16], DISCOVER_LIMIT)
                    if full16_ref is not None:
                        full16_check_targets.append((cid, seq[:16], full16_ref[0], full16_ref[1]))
                    if ind_status != "solved" and len(sample_wins) < 5:
                        sample_wins.append({
                            "class": cid,
                            "template": tkey,
                            "order": len(rw),
                            "support": r_cnt,
                            "indep_was": ind_status,
                            "prefix": list(pref),
                        })
                else:
                    tr_status = "miss"
                    per_template[tkey]["miss"] += 1
                    if len(sample_wrong_neighbours) < 5:
                        div_idx = next(i for i in range(horizon) if r_fc[i] != truth_tail[i])
                        sample_wrong_neighbours.append({
                            "class": cid,
                            "template": tkey,
                            "order": len(rw),
                            "first_diff_index": prefix_len + div_idx,
                            "predicted": fmt_frac(r_fc[div_idx]),
                            "actual": str(seq[prefix_len + div_idx]),
                            "indep_was": ind_status,
                        })
                if r_fc[:4] == truth_next4:
                    next4_solved["transfer_only"] += 1
                code_eq["transfer_query_eq_forecast"] += 1
                if ind_rule_py is not None and tr_rule_py == ind_rule_py:
                    code_eq["same_rule_pairs"] += 1
                    check_eq(tr_img, ind_img, f"{cid} identical rule must produce identical skill:image")
                    code_eq["same_rule_image_eq"] += 1

            trans_counts[tr_status] += 1
            transitions[(ind_status, tr_status)] += 1

            # 3. Verify conservative combined discover-or-transfer matches Relay exactly
            if ind_status != "abstain_open":
                check(
                    isinstance(comb_res, tuple) and len(comb_res) == 2 and comb_res[0] == "CombDirect"
                    and isinstance(comb_res[1], tuple) and len(comb_res[1]) == 2 and comb_res[1][0] == "STR"
                    and comb_res[1][1] == ind_img,
                    f"{cid} combined direct mismatch: {comb_res!r}",
                )
                comb_status = ind_status
                if ind_status == "solved" or (ref_ind is not None and exp_fc[:4] == truth_next4):
                    next4_solved["discover_plus_transfer"] += 1
            else:
                if tr_status in ("solved", "miss"):
                    check(
                        isinstance(comb_res, tuple) and len(comb_res) == 2 and comb_res[0] == "CombTrans"
                        and isinstance(comb_res[1], tuple) and len(comb_res[1]) == 2 and comb_res[1][0] == "STR"
                        and comb_res[1][1] == tr_img,
                        f"{cid} combined trans mismatch: {comb_res!r}",
                    )
                    if ref_payload[5][:4] == truth_next4:
                        next4_solved["discover_plus_transfer"] += 1
                elif tr_status == "abstain_competing":
                    check_eq(comb_res, "CombComp", f"{cid} combined competing mismatch")
                else:
                    check_eq(comb_res, ("CombAbstain", "NoMatchingTemplate"), f"{cid} combined abstain mismatch")
                comb_status = tr_status
            comb_counts[comb_status] += 1

            bucket = "repeated" if pref in train_short_prefixes else "novel"
            bucket_totals[bucket] += 1
            bucket_counts[bucket]["independent"][ind_status] += 1
            bucket_counts[bucket]["transfer_only"][tr_status] += 1
            bucket_counts[bucket]["discover_plus_transfer"][comb_status] += 1

    # Check generated code equality against full-16 independent learn:discover on all transfer-solved classes!
    full16_keys = verify_full16_image_keys(binary, full16_check_targets, batch_size)
    for cid, _, _, _ in full16_check_targets:
        code_eq["solved_with_full16_fit"] += 1
        if transfer_image_keys[cid] == full16_keys[cid]:
            code_eq["solved_image_eq_full16"] += 1

    elapsed = time.monotonic() - t0
    return {
        "regime": regime_name,
        "prefix_len": prefix_len,
        "min_checks": min_checks,
        "horizon": horizon,
        "val_classes": len(val_subset),
        "elapsed_s": round(elapsed, 2),
        "ms_per_class": round(1000.0 * elapsed / max(1, len(val_subset)), 2),
        "independent": dict(sorted(indep_counts.items())),
        "transfer_only": dict(sorted(trans_counts.items())),
        "discover_plus_transfer": dict(sorted(comb_counts.items())),
        "short_input_buckets": {
            b: {
                "total": bucket_totals[b],
                "independent": dict(sorted(bucket_counts[b]["independent"].items())),
                "transfer_only": dict(sorted(bucket_counts[b]["transfer_only"].items())),
                "discover_plus_transfer": dict(sorted(bucket_counts[b]["discover_plus_transfer"].items())),
            }
            for b in ("novel", "repeated")
        },
        "next4_solved": dict(sorted(next4_solved.items())),
        "transitions": {f"{a}->{b}": c for (a, b), c in sorted(transitions.items())},
        "code_equality": dict(sorted(code_eq.items())),
        "module_records_indep": dict(sorted(mod_records_indep.items())),
        "module_records_trans": dict(sorted(mod_records_trans.items())),
        "per_template": {k: dict(sorted(v.items())) for k, v in sorted(per_template.items())},
        "sample_wins": sample_wins,
        "sample_wrong_neighbours": sample_wrong_neighbours,
    }


def summarize_policy(counts: dict[str, int], total: int) -> str:
    solved = counts.get("solved", 0)
    miss = counts.get("miss", 0)
    ab_none = counts.get("abstain_no_match", 0) + counts.get("abstain_open", 0)
    ab_comp = counts.get("abstain_competing", 0)
    pred = solved + miss
    cov = 100.0 * pred / total if total else 0.0
    prec = 100.0 * solved / pred if pred else 0.0
    return (
        f"solved={solved} miss={miss} abstain={ab_none + ab_comp} "
        f"(no_match={ab_none} competing={ab_comp}) "
        f"coverage={cov:.1f}% precision={prec:.1f}%"
    )


def main() -> int:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--o2", type=Path, required=True)
    parser.add_argument("--split-file", type=Path, required=True)
    parser.add_argument("--train-limit", type=int, default=DEFAULT_TRAIN_LIMIT)
    parser.add_argument("--val-limit", type=int, default=DEFAULT_VAL_LIMIT)
    parser.add_argument("--batch-size", type=int, default=DEFAULT_BATCH_SIZE)
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--skip-example", action="store_true")
    args = parser.parse_args()

    binary = args.binary.resolve(strict=True)
    o2 = args.o2.resolve(strict=True)
    split_file = args.split_file.resolve(strict=True)
    train_limit = 240 if args.smoke else args.train_limit
    val_limit = 60 if args.smoke else args.val_limit
    check(train_limit >= 1, "train-limit must be >= 1")
    check(val_limit >= 0, "val-limit must be >= 0")
    check(args.batch_size >= 1, "batch-size must be >= 1")

    print(
        "policy",
        json.dumps({
            "binary_sha256": sha256(binary.read_bytes()).hexdigest()[:16],
            "skill_lib_sha256": sha256(SKILL_LIB.read_bytes()).hexdigest()[:16],
            "scorer_sha256": sha256(Path(__file__).read_bytes()).hexdigest()[:16],
            "split_sha256": SPLIT,
            "eval_split": "val_only_test_metadata_checked_excluded_from_fit_and_score",
            "discover_limit": DISCOVER_LIMIT,
            "min_support": MIN_SUPPORT,
            "train_limit": train_limit,
            "val_limit": val_limit,
            "regimes": [
                {"name": name, "prefix_len": plen, "min_checks": mchk, "horizon": hor}
                for name, plen, mchk, hor in FROZEN_REGIMES
            ],
        }, sort_keys=True),
        flush=True,
    )

    if not args.skip_example:
        ex_s = verify_transfer_example(binary)
        print(f"example_transfer_metta OK in {ex_s:.2f}s (6/6 sections verified)", flush=True)

    train_classes, val_classes, meta = load_o2_train_and_val(o2, split_file)
    print("dataset", json.dumps(meta, sort_keys=True), flush=True)

    train_subset = train_classes[:train_limit]
    val_subset = val_classes if val_limit == 0 else val_classes[:val_limit]
    check(len(train_subset) > 0 and len(val_subset) > 0, "non-empty train and val subsets required")

    supporting_records, supported_templates, dup_prefixes, train_s = train_library_in_relay(binary, train_subset, args.batch_size)
    print(
        f"trained_library train_classes={len(train_subset)} "
        f"dup_prefix16_excluded={dup_prefixes} "
        f"supported_templates={len(supported_templates)} "
        f"supporting_sources={len(supporting_records)} "
        f"elapsed_s={train_s:.2f}",
        flush=True,
    )
    for w, cnt, _ in supported_templates:
        print(f"  template order={len(w)} weights={fmt_seq(w)} support={cnt}", flush=True)

    header = build_eval_header(supporting_records)
    for name, plen, mchk, hor in FROZEN_REGIMES:
        res = evaluate_regime(
            binary,
            header,
            supported_templates,
            train_subset,
            val_subset,
            name,
            plen,
            mchk,
            hor,
            args.batch_size,
        )
        n_val = res["val_classes"]
        print(f"\n=== {name} (L={plen}->20, min_checks={mchk}, val_classes={n_val}, {res['elapsed_s']}s, {res['ms_per_class']} ms/class) ===", flush=True)
        print("  independent:           ", summarize_policy(res["independent"], n_val))
        print("  transfer_only:         ", summarize_policy(res["transfer_only"], n_val))
        print("  discover_plus_transfer:", summarize_policy(res["discover_plus_transfer"], n_val))
        for bname in ("novel", "repeated"):
            binfo = res["short_input_buckets"][bname]
            btot = binfo["total"]
            print(f"  [{bname}_short_input n={btot}/{n_val}]")
            print("    independent:           ", summarize_policy(binfo["independent"], btot))
            print("    transfer_only:         ", summarize_policy(binfo["transfer_only"], btot))
            print("    discover_plus_transfer:", summarize_policy(binfo["discover_plus_transfer"], btot))
        print("  next4_solved:          ", res["next4_solved"])
        print("  transitions:           ", res["transitions"])
        print("  code_equality:         ", res["code_equality"])
        print("  module_records:        ", {"indep": res["module_records_indep"], "trans": res["module_records_trans"]})
        print("  per_template:          ", res["per_template"])
        print("  sample_wins:           ", res["sample_wins"])
        print("  sample_wrong_neighbours:", res["sample_wrong_neighbours"], flush=True)

    print("\nOK: transfer benchmark and independent verification passed")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailure as exc:
        print(str(exc), file=sys.stderr)
        sys.exit(1)
