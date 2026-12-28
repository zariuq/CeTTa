#!/usr/bin/env python3
"""Schema extension in one live Relay Space. No input database outside the process.

Default mode preserves the 100,000-fact live schema-extension benchmark.
Opt-in --mode metadata (or --mode both), --metadata-pilot, and --profile-cliffs
measure the integrated metadata module alongside ordinary bare Relay Space matching
and isolate any scaling cliffs with independent Python verification.
"""
import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import math
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

TESTS = Path(__file__).resolve().parents[2] / "tests"
sys.path.insert(0, str(TESTS / "tmetta"))
sys.path.insert(1, str(TESTS / "relay"))
from check import bag
from check_metadata import CheckFailure, parse_sexp, py_merge_channel, py_normalize_channel, py_rev_at, py_sort


class BenchmarkError(RuntimeError):
    pass


def require(cond, msg):
    if not cond:
        raise BenchmarkError(msg)


def require_eq(actual, expected, msg):
    if actual != expected:
        raise BenchmarkError(f"{msg}\n  expected: {expected!r}\n  actual:   {actual!r}")


# ---------------------------------------------------------------------------
# Measurement helpers: wall time, peak RSS (KiB), retired user instructions
# ---------------------------------------------------------------------------

def probe_tools(use_perf=True):
    time_bin = shutil.which("/usr/bin/time") or shutil.which("gtime")
    perf_bin = shutil.which("perf") if use_perf else None
    if perf_bin:
        try:
            probe = subprocess.run(
                [perf_bin, "stat", "-x,", "-e", "instructions:u", "--", "true"],
                capture_output=True, text=True, timeout=10,
            )
            ok = probe.returncode == 0 and any(
                ",instructions:u," in ln for ln in probe.stderr.splitlines()
            )
            if not ok:
                perf_bin = None
        except (OSError, subprocess.SubprocessError):
            perf_bin = None
    return time_bin, perf_bin


def run_measured(binary, code, timeout, time_bin, perf_bin):
    with tempfile.NamedTemporaryFile(suffix=".metta") as file:
        file.write(code)
        file.flush()
        cmd = [str(binary.resolve()), "--lang", "relay", file.name]
        if time_bin:
            cmd = [time_bin, "-f", "peak_kib=%M", *cmd]
        if perf_bin:
            cmd = [perf_bin, "stat", "-x,", "-e", "instructions:u", "--", *cmd]
        tick = time.perf_counter()
        result = subprocess.run(cmd, capture_output=True, timeout=timeout, text=True)
        seconds = time.perf_counter() - tick

    peak_kib = None
    instructions = None
    extra_err = []
    for ln in result.stderr.splitlines():
        s = ln.strip()
        if not s:
            continue
        if s.startswith("peak_kib="):
            try:
                peak_kib = int(s.split("=", 1)[1])
            except ValueError:
                extra_err.append(s)
        elif ",instructions:u," in s:
            val = s.split(",", 1)[0].strip()
            if val.isdigit():
                instructions = int(val)
            else:
                extra_err.append(s)
        else:
            extra_err.append(s)
    if result.returncode:
        raise BenchmarkError(f"cetta failed rc={result.returncode}: {' | '.join(extra_err)[-300:]}")
    return result.stdout, extra_err, seconds, peak_kib, instructions


def format_metrics(seconds, peak_kib, instructions):
    parts = [f"engine_seconds={seconds:.3f}"]
    if peak_kib is not None:
        parts.append(f"peak_KiB={peak_kib}")
    if instructions is not None:
        parts.append(f"instructions={instructions}")
    return " ".join(parts)


# ---------------------------------------------------------------------------
# Existing default workload (unchanged 100,000-fact live schema extension)
# ---------------------------------------------------------------------------

def workload(n):
    rows = [(i, i % 17, (i * 13 + 19) % 161) for i in range(n)]
    # The base relation remains untouched. A slot and two interpretation
    # layers arrive after the initial observer has started querying it.
    base = "".join(f"(Reading r{i} s{k} {x})\n" for i, k, x in rows)
    unit = "".join(f"(Units r{i} u{i % 3})\n" for i in range(n))
    sources = "".join(f"(Origin r{i} lab{i % 9})\n" for i in range(n))
    evidence = "".join(f"(Evidence r{i} {i % 7} {i % 11})\n" for i in range(n))
    legacy = """!(match &self (Reading $id s0 $x) (Value $id $x))
!(count (reify (match &self (Reading $id $station $x) $id)))
"""
    counts = [
        "!(count (reify (match &self (, (Reading $id s0 $v) (Units $id u0)) $id)))\n",
        "!(count (reify (match &self (, (Reading $id s0 $v) (Origin $id lab0)) $id)))\n",
        "!(count (reify (match &self (, (Reading $id s0 $v) (Evidence $id 0 $neg)) $id)))\n",
    ]
    text, want = base, []
    values = Counter(f"(Value r{i} {x})" for i, k, x in rows if k == 0)
    for stage, extra in enumerate(["", unit, sources, evidence]):
        text += extra + legacy + "".join(counts)
        want += [values, Counter([str(n)])]
        for j, period in enumerate([3, 9, 7]):
            live = sum(k == 0 and i % period == 0 for i, k, _ in rows) if stage > j else 0
            want.append(Counter([str(live)]))
    # Remove just one ground, then add a revised one and two citations.
    text += "!(remove-atom &self (Origin r0 lab0))\n" + legacy + counts[1]
    want += [Counter(["()"]), values, Counter([str(n)]),
             Counter([str(sum(i > 0 and k == 0 and i % 9 == 0 for i, k, _ in rows))])]
    text += """(Origin r0 lab2)
(Cites r0 report)
(Cites r0 report)
!(count (reify (match &self (, (Reading $id s0 $x) (Cites $id report)) $id)))
""" + legacy
    want += [Counter(["2"]), values, Counter([str(n)])]
    return text.encode(), want


def parse_relay_row(line):
    s = line.strip()
    require(s.startswith("[") and s.endswith("]"), f"malformed Relay output line: {s[:160]!r}")
    return parse_sexp(s[1:-1].strip())


def py_merge_atom_channels(occ_records):
    """Use the same independent channel model as the differential suite."""
    merged = {}
    for channels in occ_records:
        for key, value in channels.items():
            result = (py_merge_channel(key, merged[key], value) if key in merged
                      else py_normalize_channel(key, value))
            require_eq(result[0], "Ok", f"input for {key}")
            merged[key] = result[1]
    return merged


def metadata_workload(n):
    rows = [(i, i % 17, (i * 13 + 19) % 161) for i in range(n)]
    a0 = ("Reading", "r0", "s0", 19)
    a0_s = "(Reading r0 s0 19)"

    rep_west = ("Report", "west", a0, ("Given", "a"), ("STV", Fraction(3, 4), Fraction(1, 2)))
    rep_east = ("Report", "east", a0, ("Given", "b"), ("STV", 1, Fraction(1, 2)))
    rep_bridge = ("Report", "bridge", a0, ("Both", ("Given", "a"), ("Given", "b")),
                  ("STV", Fraction(1, 10), Fraction(3, 5)))
    rep_x1 = ("Report", "x", a0, ("Given", "a"), ("STV", Fraction(3, 4), Fraction(1, 2)))
    rep_x2 = ("Report", "x", a0, ("Given", "a"), ("STV", Fraction(1, 4), Fraction(1, 2)))
    rep_y1 = ("Report", "y", a0, ("Given", "b"), ("STV", Fraction(4, 5), Fraction(1, 2)))
    rep_y2 = ("Report", "y", a0, ("Given", "b"), ("STV", Fraction(1, 5), Fraction(1, 2)))

    lines = [
        "!(import! &self metadata)",
        "!(bind! &store (metadata:new))",
        "!(bind! &sp (metadata:space &store))",
        f"!(bind! &a0 (quote {a0_s}))",
    ]
    for i, k, x in rows:
        lines.append(f"!(bind! &ins{i} (metadata:insert &store (quote (Reading r{i} s{k} {x})) ()))")

    bare_queries = [
        "!(match &sp (Reading $id s0 $x) (Value $id $x))",
        "!(count (reify (match &sp (Reading $id $station $x) $id)))",
    ]
    # Stage 0: bare facts only, no metadata yet.
    lines += bare_queries
    lines.append("!(Stage0Sync (metadata:audit-sync &store))")

    # Stage 1: attach mixed origin, cost, attention, permissions, provenance onto all n occurrences.
    occ_chs = []
    for i, k, x in rows:
        oid = i + 1
        cost_v = (i % 7) + 2
        sti_v = (i % 5) + 1
        lti_v = i % 4
        perm_syms = ("read", "share") if i % 2 == 0 else ("read",)
        perm_s = " ".join(perm_syms)
        prov_syms = ("ingest", f"u{i % 3}")
        orig_item = ("Origin", f"lab{i % 9}", f"feed{i % 3}")
        lines.append(f"!(bind! &u-o{oid} (metadata:set-occ-channel &store (OccId {oid}) origin (Origin lab{i % 9} feed{i % 3})))")
        lines.append(f"!(bind! &u-c{oid} (metadata:set-occ-channel &store (OccId {oid}) cost (Cost {cost_v})))")
        lines.append(f"!(bind! &u-a{oid} (metadata:set-occ-channel &store (OccId {oid}) attention (Attention {sti_v} {lti_v})))")
        lines.append(f"!(bind! &u-p{oid} (metadata:set-occ-channel &store (OccId {oid}) permissions (Perm ({perm_s}))))")
        lines.append(f"!(bind! &u-v{oid} (metadata:set-occ-channel &store (OccId {oid}) provenance (Provenance (u{i % 3} ingest))))")
        occ_chs.append({
            "origin": ("Origins", (orig_item,)),
            "cost": ("Cost", cost_v),
            "attention": ("Attention", sti_v, lti_v),
            "permissions": ("Perm", py_sort(list(perm_syms))),
            "provenance": ("Provenance", py_sort(list(prov_syms))),
        })

    # Stage 1 observations: bare query bags MUST stay identical after adding all 5 channels.
    lines += bare_queries
    lines.append(
        "!(Stage1Check"
        " (metadata:occ-channel &store (OccId 1) cost)"
        " (metadata:atom-channel &store &a0 origin)"
        " (metadata:atom-channel &store &a0 attention)"
        " (metadata:atom-channel &store &a0 permissions)"
        " (metadata:atom-channel &store &a0 provenance))"
    )

    # Stage 2: exact duplicate occurrences of a0 with mixed channels + overlapping evidence revision.
    occ_dup2 = n + 1
    occ_dup3 = n + 2
    lines.append(
        f"!(bind! &u-ev1 (metadata:set-occ-channel &store (OccId 1) evidence"
        f" (Evidence (quote ((Report west {a0_s} (Given a) (STV 3/4 1/2)))))))"
    )
    occ_chs[0]["evidence"] = ("Evidence", (rep_west,))

    lines.append(
        f"!(bind! &dup2 (metadata:insert &store &a0 (quote ("
        f"(evidence (Evidence ((Report east {a0_s} (Given b) (STV 1 1/2))"
        f"                     (Report bridge {a0_s} (Both (Given a) (Given b)) (STV 1/10 3/5)))))"
        f"(cost (Cost 1))"
        f"(provenance (Provenance (recheck)))"
        f"(attention (Attention 0 6))"
        f"(origin (Origin lab2 sensor-b))"
        f"(permissions (Perm (read)))))))"
    )
    dup2_ch = {
        "evidence": ("Evidence", py_sort([rep_east, rep_bridge])),
        "cost": ("Cost", 1),
        "provenance": ("Provenance", ("recheck",)),
        "attention": ("Attention", 0, 6),
        "origin": ("Origins", (("Origin", "lab2", "sensor-b"),)),
        "permissions": ("Perm", ("read",)),
    }

    lines.append(
        f"!(bind! &dup3 (metadata:insert &store &a0 (quote ("
        f"(evidence (Evidence ((Report west {a0_s} (Given a) (STV 3/4 1/2)))))"
        f"(cost (Cost 5))"
        f"(attention (Attention 4 1))"
        f"(origin (Origin lab0 feed0))"
        f"(permissions (Perm (read share)))))))"
    )
    dup3_ch = {
        "evidence": ("Evidence", (rep_west,)),
        "cost": ("Cost", 5),
        "attention": ("Attention", 4, 1),
        "origin": ("Origins", (("Origin", "lab0", "feed0"),)),
        "permissions": ("Perm", ("read", "share")),
    }

    lines += bare_queries
    lines.append(
        "!(Stage2Duplicates"
        f" (metadata:live-count &store &a0)"
        f" (metadata:occurrences &store &a0)"
        f" (metadata:occ-channel &store (OccId 1) cost)"
        f" (metadata:occ-channel &store (OccId {occ_dup2}) cost)"
        f" (metadata:occ-channel &store (OccId {occ_dup3}) cost)"
        " (metadata:atom-channels &store &a0)"
        " (metadata:evidence-at &store &a0 800 (quote (a b)))"
        " (metadata:evidence-at &store &a0 800 (quote (a))))"
    )

    # Stage 3: retract duplicate occurrence #2 -> bare multiplicity drops by 1 and merged channels recalculate;
    # also check multi-name evidence conflict commutativity across 3 merged mini-stores.
    lines.append(f"!(bind! &ret2 (metadata:retract-occ &store (OccId {occ_dup2})))")
    lines += bare_queries
    lines.append(
        "!(Stage3AfterRetract"
        " &ret2"
        f" (metadata:occ-channel &store (OccId {occ_dup2}) cost)"
        " (metadata:atom-channels &store &a0)"
        " (metadata:evidence-at &store &a0 800 (quote (a b))))"
    )

    lines += [
        "!(bind! &ca (metadata:new))",
        "!(bind! &cb (metadata:new))",
        "!(bind! &cc (metadata:new))",
        f"!(bind! &cia (metadata:insert &ca &a0 (quote ((evidence (Evidence ((Report x {a0_s} (Given a) (STV 3/4 1/2)))))))))",
        f"!(bind! &cib (metadata:insert &cb &a0 (quote ((evidence (Evidence ((Report x {a0_s} (Given a) (STV 1/4 1/2))"
        f"                                                                   (Report y {a0_s} (Given b) (STV 4/5 1/2)))))))))",
        f"!(bind! &cic (metadata:insert &cc &a0 (quote ((evidence (Evidence ((Report y {a0_s} (Given b) (STV 1/5 1/2)))))))))",
        "!(bind! &m-abc (metadata:merge-stores (metadata:merge-stores &ca &cb) &cc))",
        "!(bind! &m-cba (metadata:merge-stores (metadata:merge-stores &cc &cb) &ca))",
        "!(Stage3MultiConflict"
        " (metadata:atom-channel &m-abc &a0 evidence)"
        " (== (metadata:atom-channel &m-abc &a0 evidence) (metadata:atom-channel &m-cba &a0 evidence))"
        " (metadata:evidence-at &m-abc &a0 800 (quote (a b))))",
    ]

    # Stage 4: wrong neighbours, capability gate (never create authority from facts), and external drift.
    occ_restrict = n + 3
    lines += [
        "!(bind! &gate (metadata:open-gate &store (quote (read share))))",
        "!(bind! &gr (metadata:grant-read &gate))",
        "!(bind! &gs (metadata:grant-share &gate &a0))",
        "!(bind! &ok-read (metadata:authorized-read &gate &gr &a0 cost))",
        "!(bind! &deny-no-grant (metadata:authorized-read &gate (Perm (read)) &a0 cost))",
        "!(bind! &ins-restrict (metadata:insert &store &a0 (quote ((permissions (Perm (read)))))))",
        "!(bind! &deny-narrow (metadata:propose-share &gate &gs &a0))",
        f"!(bind! &ret-restrict (metadata:retract-occ &store (OccId {occ_restrict})))",
        "!(bind! &sync-ok (metadata:audit-sync &store))",
        "!(bind! &rogue-add (add-atom &sp (quote (Rogue r0))))",
        "!(bind! &sync-drift (metadata:audit-sync &store))",
        "!(Stage4WrongNeighbours"
        " (metadata:normalize-channel cost (Cost -1))"
        f" (metadata:normalize-channel evidence (Evidence (quote ((Report bad {a0_s} (Given a) (STV 1/2 1))))))"
        " (metadata:insert &store &a0 (quote ((evidence (Evidence ((Report wt (Reading r999 s0 0) (Given a) (STV 1/2 1/2))))))))"
        " (metadata:set-occ-channel &store (OccId 1) mood (Mood calm))"
        " (metadata:normalize-channel permissions (Perm (admin)))"
        " &ok-read &deny-no-grant &deny-narrow &sync-ok &sync-drift)",
    ]

    code = ("\n".join(lines) + "\n").encode()

    # Build independent Python reference expectations for every non-unit observation.
    base_bag = Counter(f"(Value r{i} {x})" for i, k, x in rows if k == 0)
    dup_bag = Counter(base_bag)
    dup_bag["(Value r0 19)"] += 2
    after_ret_bag = Counter(base_bag)
    after_ret_bag["(Value r0 19)"] += 1

    merged_3 = py_merge_atom_channels([occ_chs[0], dup2_ch, dup3_ch])
    merged_2 = py_merge_atom_channels([occ_chs[0], dup3_ch])
    keys_order = ("evidence", "cost", "provenance", "attention", "origin", "permissions")
    atom_ch_3 = ("AtomChannels", a0, ("LiveCount", 3), tuple(("Channel", k, merged_3[k]) for k in keys_order))
    atom_ch_2 = ("AtomChannels", a0, ("LiveCount", 2), tuple(("Channel", k, merged_2[k]) for k in keys_order))
    multi_conflict = py_normalize_channel("evidence", ("Evidence", (rep_x1, rep_x2, rep_y1, rep_y2)))[1]

    expected = [
        ("bag", base_bag),
        ("bag", Counter([str(n)])),
        ("sexp", ("Stage0Sync", "InSync")),
        ("bag", base_bag),
        ("bag", Counter([str(n)])),
        ("sexp", (
            "Stage1Check",
            ("Some", occ_chs[0]["cost"]),
            ("Some", occ_chs[0]["origin"]),
            ("Some", occ_chs[0]["attention"]),
            ("Some", occ_chs[0]["permissions"]),
            ("Some", occ_chs[0]["provenance"]),
        )),
        ("bag", dup_bag),
        ("bag", Counter([str(n + 2)])),
        ("sexp", (
            "Stage2Duplicates",
            3,
            (("OccId", 1), ("OccId", occ_dup2), ("OccId", occ_dup3)),
            ("Some", ("Cost", 2)),
            ("Some", ("Cost", 1)),
            ("Some", ("Cost", 5)),
            atom_ch_3,
            py_rev_at(a0, 800, (rep_west, rep_east, rep_bridge), ("a", "b")),
            py_rev_at(a0, 800, (rep_west, rep_east, rep_bridge), ("a",)),
        )),
        ("bag", after_ret_bag),
        ("bag", Counter([str(n + 1)])),
        ("sexp", (
            "Stage3AfterRetract",
            ("Retracted", ("OccId", occ_dup2), a0),
            ("RetractedOcc", ("OccId", occ_dup2)),
            atom_ch_2,
            py_rev_at(a0, 800, (rep_west,), ("a", "b")),
        )),
        ("sexp", (
            "Stage3MultiConflict",
            ("Some", multi_conflict),
            True,
            multi_conflict,
        )),
        ("sexp", (
            "Stage4WrongNeighbours",
            ("InvalidChannel", "cost", -1),
            ("InvalidChannel", "evidence", "InvalidReport"),
            ("InvalidChannel", "evidence", "TopicMismatch"),
            ("InvalidChannel", "mood", "UnknownChannel"),
            ("InvalidChannel", "permissions", ("admin",)),
            ("Allowed", ("Some", ("Cost", 2))),
            ("Denied", "NoAuthority"),
            ("Denied", "PermissionNarrowed"),
            "InSync",
            ("Drifted", (("Drift", ("Rogue", "r0"), ("SpaceCount", 1), ("TrackedCount", 0)),)),
        )),
    ]
    return code, expected


def verify_metadata_run(stdout, expected):
    obs = [ln for ln in stdout.splitlines() if ln.strip() and ln.strip() != "[()]"]
    require_eq(len(obs), len(expected), "metadata observation count")
    for idx, (line, (kind, want)) in enumerate(zip(obs, expected)):
        if kind == "bag":
            found = bag(line)
            if found != want:
                raise BenchmarkError(
                    f"metadata bare bag mismatch at obs {idx}: "
                    f"missing={list((want - found).items())[:3]} "
                    f"extra={list((found - want).items())[:3]}"
                )
        else:
            found = parse_relay_row(line)
            require_eq(found, want, f"metadata structured observation {idx}")
    return len(obs)


# ---------------------------------------------------------------------------
# Isolated scaling-cliff micro-phases (opt-in --profile-cliffs)
# ---------------------------------------------------------------------------

def micro_phase_code(phase, n):
    rows = [(i, i % 17, (i * 13 + 19) % 161) for i in range(n)]
    if phase == "bare-space":
        body = "".join(f"(Reading r{i} s{k} {x})\n" for i, k, x in rows)
        body += "!(count (reify (match &self (Reading $id $st $x) $id)))\n"
        return body.encode(), [Counter([str(n)])]

    lines = [
        "!(import! &self metadata)",
        "!(bind! &st (metadata:new))",
        "!(bind! &sp (metadata:space &st))",
    ]
    for i, k, x in rows:
        lines.append(f"!(bind! &i{i} (metadata:insert &st (quote (Reading r{i} s{k} {x})) ()))")

    # Keep the insertion and its observation identical in every run.
    lines.append("!(count (reify (match &sp (Reading $id $st $x) $id)))")
    initial = [Counter([str(n)])]
    if phase == "meta-insert":
        return ("\n".join(lines) + "\n").encode(), initial

    if phase == "meta-set-occ":
        for i in range(n):
            oid = i + 1
            lines.append(f"!(bind! &c{oid} (metadata:set-occ-channel &st (OccId {oid}) cost (Cost {(i % 7) + 2})))")
        lines.append("!(metadata:occ-channel &st (OccId 1) cost)")
        return ("\n".join(lines) + "\n").encode(), initial + [Counter(["(Some (Cost 2))"])]

    if phase == "meta-atom-channel":
        for i, k, x in rows:
            lines.append(f"!(bind! &q{i} (metadata:atom-channel &st (quote (Reading r{i} s{k} {x})) cost))")
        lines.append("!(metadata:live-count &st (quote (Reading r0 s0 19)))")
        return ("\n".join(lines) + "\n").encode(), initial + [Counter(["1"])]

    if phase == "meta-audit-sync":
        lines.append("!(metadata:audit-sync &st)")
        return ("\n".join(lines) + "\n").encode(), initial + [Counter(["InSync"])]

    if phase == "meta-bare-match":
        for _ in range(10):
            lines.append("!(count (reify (match &sp (Reading $id $st $x) $id)))")
        return ("\n".join(lines) + "\n").encode(), initial * 11

    raise BenchmarkError(f"unknown micro-phase: {phase}")


def run_schema_mode(binary, records, timeout, time_bin, perf_bin):
    code, want = workload(records)
    stdout, _err, seconds, peak_kib, instructions = run_measured(
        binary, code, timeout, time_bin, perf_bin
    )
    lines = stdout.splitlines()
    if len(lines) != len(want):
        raise BenchmarkError(f"observation count expected={len(want)} actual={len(lines)}")
    for i, (line, reference) in enumerate(zip(lines, want)):
        found = bag(line)
        if found != reference:
            raise BenchmarkError(
                f"schema mismatch at obs {i}: "
                f"missing={list((reference - found).items())[:3]} "
                f"extra={list((found - reference).items())[:3]}"
            )
    metrics = format_metrics(seconds, peak_kib, instructions)
    print(f"PASS: {records} base rows; three schema extensions and withdrawal; "
          f"{len(lines)} observations; source={len(code)} bytes "
          f"sha256={hashlib.sha256(code).hexdigest()} {metrics}")


def run_metadata_single(binary, n, timeout, time_bin, perf_bin):
    code, expected = metadata_workload(n)
    stdout, _err, seconds, peak_kib, instructions = run_measured(
        binary, code, timeout, time_bin, perf_bin
    )
    obs_count = verify_metadata_run(stdout, expected)
    metrics = format_metrics(seconds, peak_kib, instructions)
    print(f"PASS-METADATA: {n} base rows; bare queries, duplicate occurrences, six channels, "
          f"evidence revision, conflict and wrong neighbours; {obs_count} observations; "
          f"source={len(code)} bytes sha256={hashlib.sha256(code).hexdigest()} {metrics}")
    return {
        "n": n, "source_bytes": len(code), "seconds": seconds,
        "peak_kib": peak_kib, "instructions": instructions, "obs": obs_count,
    }


def parse_int_list(raw):
    vals = []
    for part in raw.split(","):
        s = part.strip()
        if not s:
            continue
        v = int(s)
        if v <= 0:
            raise argparse.ArgumentTypeError("pilot sizes must be positive integers")
        vals.append(v)
    if not vals:
        raise argparse.ArgumentTypeError("empty size list")
    return vals


def run_pilot(binary, sizes, timeout, time_bin, perf_bin):
    results = [run_metadata_single(binary, n, timeout, time_bin, perf_bin) for n in sizes]
    print("\nW8 metadata pilot scaling summary:")
    print(f"{'N':>6} {'source_B':>10} {'seconds':>9} {'peak_KiB':>10} {'instructions:u':>16} {'ins_exp':>8}")
    prev = None
    for r in results:
        exp_s = "-"
        if prev and prev["instructions"] and r["instructions"] and r["n"] > prev["n"]:
            exp = math.log(r["instructions"] / prev["instructions"]) / math.log(r["n"] / prev["n"])
            exp_s = f"{exp:.2f}"
        pk = f"{r['peak_kib']:,}" if r["peak_kib"] is not None else "na"
        ins = f"{r['instructions']:,}" if r["instructions"] is not None else "na"
        print(f"{r['n']:>6} {r['source_bytes']:>10,} {r['seconds']:>9.3f} {pk:>10} {ins:>16} {exp_s:>8}")
        prev = r


def run_profile_cliffs(binary, sizes, timeout, time_bin, perf_bin):
    phases = ("bare-space", "meta-insert", "meta-set-occ", "meta-atom-channel", "meta-audit-sync", "meta-bare-match")
    print("W8 scaling-cliff micro-phase breakdown:")
    print(f"{'phase':<20} {'N':>6} {'source_B':>10} {'seconds':>9} {'peak_KiB':>10} {'instructions:u':>16} {'delta_exp':>10}")
    base_ins_by_n = {}
    for phase in phases:
        prev = None
        for n in sizes:
            code, want = micro_phase_code(phase, n)
            stdout, _err, seconds, peak_kib, instructions = run_measured(
                binary, code, timeout, time_bin, perf_bin
            )
            obs = [ln for ln in stdout.splitlines() if ln.strip() and ln.strip() != "[()]"]
            require_eq(len(obs), len(want), f"{phase} N={n} observation count")
            for idx, (ln, ref) in enumerate(zip(obs, want)):
                require_eq(bag(ln), ref, f"{phase} N={n} obs {idx}")
            if phase == "meta-insert":
                base_ins_by_n[n] = instructions
            # A nonpositive difference gives no usable growth estimate.
            metric = instructions
            if phase in ("meta-set-occ", "meta-atom-channel", "meta-audit-sync", "meta-bare-match"):
                metric = None
                if instructions is not None and base_ins_by_n.get(n) is not None:
                    delta = instructions - base_ins_by_n[n]
                    metric = delta if delta > 0 else None
            exp_s = "-"
            if prev and prev["metric"] and metric and n > prev["n"]:
                exp = math.log(metric / prev["metric"]) / math.log(n / prev["n"])
                exp_s = f"{exp:.2f}"
            pk = f"{peak_kib:,}" if peak_kib is not None else "na"
            ins_s = f"{instructions:,}" if instructions is not None else "na"
            print(f"{phase:<20} {n:>6} {len(code):>10,} {seconds:>9.3f} {pk:>10} {ins_s:>16} {exp_s:>10}")
            prev = {"n": n, "metric": metric}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--records", type=int, default=100000)
    parser.add_argument("--mode", choices=("schema", "metadata", "both"), default="schema")
    parser.add_argument("--metadata-records", type=int, default=16)
    parser.add_argument("--metadata-pilot", type=parse_int_list, default=None,
                        help="comma-separated sizes for geometric metadata pilot (e.g. 8,16,32,64)")
    parser.add_argument("--profile-cliffs", type=parse_int_list, default=None,
                        help="comma-separated sizes for isolated scaling-cliff micro-phases")
    parser.add_argument("--timeout", type=int, default=180)
    parser.add_argument("--no-perf", action="store_true",
                        help="skip perf stat instructions:u wrapper")
    o = parser.parse_args()
    if o.records <= 0 or o.metadata_records <= 0:
        parser.error("supply a positive number of records")

    time_bin, perf_bin = probe_tools(use_perf=not o.no_perf)

    if o.profile_cliffs is not None:
        run_profile_cliffs(o.binary, o.profile_cliffs, o.timeout, time_bin, perf_bin)
        return

    if o.mode in ("schema", "both"):
        run_schema_mode(o.binary, o.records, o.timeout, time_bin, perf_bin)

    if o.metadata_pilot is not None:
        run_pilot(o.binary, o.metadata_pilot, o.timeout, time_bin, perf_bin)
    elif o.mode in ("metadata", "both"):
        run_metadata_single(o.binary, o.metadata_records, o.timeout, time_bin, perf_bin)


if __name__ == "__main__":
    try:
        main()
    except (BenchmarkError, CheckFailure) as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
