#!/usr/bin/env python3
"""str:wrap-codepoints differential & scaling check against CPython 3.12's
textwrap.wrap(text, width=width, tabsize=tabsize, break_long_words=True,
break_on_hyphens=False).

Covers:
  - Exact textwrap-fixture.txt corpus (surrogates, NUL, tabs, CR/LF, VT/FF, NBSP,
    emoji, Greek, hyphens, trailing-space 3.12 long-word edge case "a   xxxxxxxx").
  - Corner cases around Unicode whitespace (all 25 str.isspace code points),
    leading/trailing space runs, custom tabsize (0, 1, 4, 8, 16), and arbitrary
    BigInt width (10**40, proving no invented cap).
  - 3,000 seeded random fuzz texts across widths 1..40.
  - All 3 dialects (petta, he, prime).
  - Performance & linear scaling on 16 KiB, 64 KiB, and 256 KiB workloads
    plus pathological NBSP/tab/long-word inputs (measured in-process via
    system:monotonic-ns).
  - Refusal checks for malformed UTF-8, non-positive width, negative tabsize,
    and huge tab expansion capacity overflow.
"""

from __future__ import annotations

import argparse
import json
import random
import subprocess
import sys
import tempfile
import textwrap
import time
from pathlib import Path

from engine_features import languages

IMPORTS = {
    "petta": (
        "!(import! &self (library str))\n"
        "!(import! &self (library fs))\n"
        "!(import! &self (library system))\n"
    ),
    "he": (
        "!(import! &self str)\n"
        "!(import! &self fs)\n"
        "!(import! &self system)\n"
    ),
    "prime": (
        "!(import! &self str)\n"
        "!(import! &self fs)\n"
        "!(import! &self system)\n"
    ),
}

FIXTURE_TEXTS = [
    "",
    "      ",
    " one two three ",
    " a kkkkkkkkk y",
    "a-b-c-d-e--f",
    "abc\tdef\tghi\r\nnext",
    "a\v\f b",
    "\xa0 \xa0",
    "λέξη🙂hello α β γ",
    "hey\0hi",
    "left\ud800right mid",
    "a   xxxxxxxx",
]

CORNER_CASES = [
    ("    xxxxxxxx", 4, 8),
    ("     xxxxxxxx", 4, 8),
    ("   xxxxxxxx", 4, 8),
    ("    \xa0\xa0\xa0\xa0\xa0", 4, 8),
    ("a  \xa0\xa0\xa0\xa0\xa0", 4, 8),
    ("a  \xa0\xa0\xa0\xa0x", 4, 8),
    ("a \xa0 b", 1, 8),
    ("a \xa0 b", 2, 8),
    ("a \xa0 b", 3, 8),
    ("a\xa0\xa0\xa0\xa0b", 4, 8),
    ("a\xa0\xa0\xa0\xa0\xa0\xa0", 4, 8),
    ("a\v\tb", 20, 8),
    ("a\f\tb", 20, 8),
    ("a\r\tb", 20, 8),
    ("a\n\tb", 20, 8),
    ("ab\tcd\tef", 10, 4),
    ("ab\tcd\tef", 10, 0),
    ("ab\tcd\tef", 10, 1),
    ("ab\tcd\tef", 40, 16),
    ("\t\t\t", 4, 0),
    ("\t\t\t", 4, 8),
    ("".join(chr(c) for c in range(0x110000) if chr(c).isspace()), 4, 8),
    ("x" + "".join(chr(c) for c in range(0x110000) if chr(c).isspace()) + "y", 5, 8),
    ("hi there", 10**40, 8),
    ("   leading\ttext\r\nnext   ", 10**40, 8),
]

FUZZ_POOL = [
    "a", "b", "x", "-", "_", " ", "  ", "\t", "\n", "\r", "\v", "\f", "\0",
    "\xa0", "\u1680", "\u2000", "\u2003", "\u200a", "\u2028", "\u2029",
    "\u202f", "\u205f", "\u3000", "\x85", "\x1c", "\x1d", "\x1e", "\x1f",
    "é", "λ", "🙂", "漢", "\ud800", "\udfff",
]


def py_wrap(text: str, width: int, tabsize: int = 8) -> list[str]:
    return textwrap.wrap(
        text,
        width=width,
        tabsize=tabsize,
        expand_tabs=True,
        replace_whitespace=True,
        drop_whitespace=True,
        break_long_words=True,
        break_on_hyphens=False,
    )


def enc_sp(text: str) -> bytes:
    return text.encode("utf-8", "surrogatepass")


def dec_sp(raw: bytes) -> str:
    return raw.decode("utf-8", "surrogatepass")


def quoted(text: str) -> str:
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


def run_batch_in_cetta(
    binary: Path,
    dialect: str,
    cases: list[tuple[str, int, int]],
    work: Path,
    tag: str,
) -> tuple[list[list[str]], float]:
    """Pack raw surrogatepass input texts into a single binary-framed file,
    invoke str:wrap-codepoints for each case in one CeTTa process, and unpack
    the binary-framed output lines + total wrap elapsed ms."""
    in_path = work / f"{tag}_{dialect}.in"
    out_path = work / f"{tag}_{dialect}.out"
    prog_path = work / f"{tag}_{dialect}.metta"

    # Build raw input payload with exact byte spans per case
    buf = bytearray()
    spans: list[tuple[int, int, int, int]] = []
    for text, width, tabsize in cases:
        raw = enc_sp(text)
        start = len(buf)
        buf.extend(raw)
        spans.append((start, len(buf), width, tabsize))
    in_path.write_bytes(bytes(buf))

    # Build MeTTa driver that reads the raw input once, wraps each slice, and
    # writes length-framed output records: "<nlines>\n" then "<nbytes>\n<raw>\n"...
    case_atoms = " ".join(f"({s} {e} {w} {t})" for (s, e, w, t) in spans)
    if dialect == "petta":
        prog = IMPORTS["petta"] + f"""
(= (write-lines $out $lines)
   (if (== $lines ()) ()
     (let ($line $rest) (decons-atom $lines)
       (let* (($_ (fs:write-all $out (str:concat (str:number->string (str:byte-length $line)) "\\n")))
              ($_ (fs:write-all $out $line))
              ($_ (fs:write-all $out "\\n")))
         (write-lines $out $rest)))))
(= (run-cases $raw $out $cases)
   (if (== $cases ()) ()
     (let (($s $e $w $t) $rest) (decons-atom $cases)
       (let* (($seg (str:byte-slice $raw $s $e))
              ($wrapped (if (== $t 8) (str:wrap-codepoints $seg $w) (str:wrap-codepoints $seg $w $t)))
              ($_ (fs:write-all $out (str:concat (str:number->string (size-atom $wrapped)) "\\n")))
              ($_ (write-lines $out $wrapped)))
         (run-cases $raw $out $rest)))))
!(case (fs:read-text-result {quoted(str(in_path))} 0 "raw")
   ((("ok" $raw)
     (let* (($out (fs:open-write {quoted(str(out_path))} ("create" "truncate") 384))
            ($t0 (system:monotonic-ns))
            ($_ (run-cases $raw $out ({case_atoms})))
            ($t1 (system:monotonic-ns))
            ($_ (fs:close $out)))
       (println! (ELAPSED-NS (- $t1 $t0)))))
    ($err (println! (READ-ERR $err)))))
"""
    else:
        # HE & Prime compatible driver (distinct let-bound variables; no $_ reuse)
        call_lines = []
        for idx, (s, e, w, t) in enumerate(spans):
            call = (
                f"(str:wrap-codepoints (str:byte-slice $raw {s} {e}) {w})"
                if t == 8
                else f"(str:wrap-codepoints (str:byte-slice $raw {s} {e}) {w} {t})"
            )
            call_lines.append(f"          ($r{idx} (emit-case $out {call}))")
        prog = IMPORTS[dialect] + f"""
(= (wrap-len $lines $acc)
   (if (== $lines ()) $acc
     (wrap-len (cdr-atom $lines) (+ $acc 1))))
(= (emit-lines $out $lines)
   (if (== $lines ()) ()
     (let* (($line (car-atom $lines))
            ($rest (cdr-atom $lines))
            ($w1 (fs:write-all $out (str:concat (str:number->string (str:byte-length $line)) "\\n")))
            ($w2 (fs:write-all $out $line))
            ($w3 (fs:write-all $out "\\n")))
       (emit-lines $out $rest))))
(= (emit-case $out $wrapped)
   (let* (($cnt (wrap-len $wrapped 0))
          ($w0 (fs:write-all $out (str:concat (str:number->string $cnt) "\\n")))
          ($w1 (emit-lines $out $wrapped)))
     ()))
(= (run-all $raw)
   (let* (($out (fs:open-write {quoted(str(out_path))} ("create" "truncate") 384))
          ($t0 (system:monotonic-ns))
{chr(10).join(call_lines)}
          ($t1 (system:monotonic-ns))
          ($cl (fs:close $out)))
     (println! (ELAPSED-NS (- $t1 $t0)))))
!(case (fs:read-text-result {quoted(str(in_path))} 0 "raw")
   (((ok $raw) (run-all $raw))
    (("ok" $raw) (run-all $raw))
    ($err (println! (READ-ERR $err)))))
"""
    prog_path.write_text(prog, encoding="utf-8")
    proc = subprocess.run(
        [str(binary), "--lang", dialect, "--quiet", str(prog_path)],
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        timeout=120,
    )
    if proc.returncode != 0 or "(ELAPSED-NS " not in proc.stdout:
        raise RuntimeError(
            f"{dialect}/{tag} failed rc={proc.returncode}\nstdout={proc.stdout[-1500:]}\nstderr={proc.stderr[-1500:]}"
        )
    elapsed_ns = int(proc.stdout.split("(ELAPSED-NS ", 1)[1].split(")", 1)[0].strip())

    # Unpack length-framed raw bytes
    out_bytes = out_path.read_bytes()
    pos = 0
    results: list[list[str]] = []
    for _ in cases:
        nl = out_bytes.index(b"\n", pos)
        nlines = int(out_bytes[pos:nl])
        pos = nl + 1
        lines: list[str] = []
        for _ in range(nlines):
            nl2 = out_bytes.index(b"\n", pos)
            nbytes = int(out_bytes[pos:nl2])
            pos = nl2 + 1
            raw_line = out_bytes[pos : pos + nbytes]
            pos += nbytes
            if out_bytes[pos : pos + 1] != b"\n":
                raise RuntimeError(f"framing error at byte {pos}")
            pos += 1
            lines.append(dec_sp(raw_line))
        results.append(lines)
    if pos != len(out_bytes):
        raise RuntimeError(f"trailing bytes: {len(out_bytes) - pos}")
    return results, elapsed_ns / 1e6


def measure_pure_wrap_ms(binary: Path, payload: str, width: int, tabsize: int, work: Path, tag: str) -> float:
    in_path = work / f"pure_{tag}.in"
    prog_path = work / f"pure_{tag}.metta"
    in_path.write_bytes(enc_sp(payload))
    call = (
        f"(str:wrap-codepoints $raw {width})"
        if tabsize == 8
        else f"(str:wrap-codepoints $raw {width} {tabsize})"
    )
    prog_path.write_text(
        IMPORTS["petta"]
        + f"""
!(case (fs:read-text-result {quoted(str(in_path))} 0 "raw")
   ((("ok" $raw)
     (let* (($t0 (system:monotonic-ns))
            ($w {call})
            ($t1 (system:monotonic-ns)))
       (println! (PURE-NS (- $t1 $t0) (size-atom $w)))))
    ($err (println! (READ-ERR $err)))))
""",
        encoding="utf-8",
    )
    proc = subprocess.run(
        [str(binary), "--lang", "petta", "--quiet", str(prog_path)],
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        timeout=30,
    )
    if proc.returncode != 0 or "(PURE-NS " not in proc.stdout:
        raise RuntimeError(f"pure timing {tag} failed: {proc.stdout} {proc.stderr}")
    ns = int(proc.stdout.split("(PURE-NS ", 1)[1].split()[0])
    return ns / 1e6


def check_refusals(binary: Path, work: Path) -> list[str]:
    failures: list[str] = []
    prog = work / "refusals.metta"
    prog.write_text(
        IMPORTS["petta"]
        + '!(println! (R1 (str:wrap-codepoints (str:byte-slice "é" 0 1) 4)))\n'
        + '!(println! (R2 (catch (str:wrap-codepoints "abc" 0))))\n'
        + '!(println! (R3 (catch (str:wrap-codepoints "abc" -5))))\n'
        + '!(println! (R4 (catch (str:wrap-codepoints "abc" -1000000000000000000000000000000))))\n'
        + '!(println! (R5 (catch (str:wrap-codepoints "abc" 4 -1))))\n'
        + '!(println! (R6 (str:wrap-codepoints "a\\tb" 4 1000000000000000000000000000000)))\n'
        + '!(println! (R7 (str:wrap-codepoints "ab" 4 1000000000000000000000000000000)))\n',
        encoding="utf-8",
    )
    proc = subprocess.run(
        [str(binary), "--lang", "petta", "--quiet", str(prog)],
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        timeout=30,
    )
    if proc.returncode != 0:
        return [f"refusals rc={proc.returncode}: {proc.stderr}"]
    out = proc.stdout
    expected_snippets = [
        ("malformed UTF-8", "(StrMalformedUtf8V1 0)"),
        ("width 0", "(R2 (Error "),
        ("width -5", "(R3 (Error "),
        ("negative bigint width", "(R4 (Error "),
        ("negative tabsize", "(R5 (Error "),
        ("huge tab expansion overflow", "(StrCapacityV1 0)"),
        ("huge tabsize without tabs succeeds", '(R7 ("ab"))'),
    ]
    for label, snippet in expected_snippets:
        if snippet not in out:
            failures.append(f"refusal {label}: missing {snippet!r} in {out!r}")
    return failures


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("binary", type=Path)
    parser.add_argument("--receipt", type=Path, default=None)
    args = parser.parse_args()

    if sys.version_info[:2] != (3, 12):
        print(
            f"str-wrap-codepoints: ERROR, oracle must be Python 3.12 (got {sys.version.split()[0]})",
            file=sys.stderr,
        )
        return 2

    binary = args.binary.resolve()
    failures: list[str] = []
    checks = 0
    perf_metrics: dict[str, dict[str, float | int | bool]] = {}

    with tempfile.TemporaryDirectory(prefix="cetta_wrap_check_") as td:
        work = Path(td)

        # 1. Fixture and corner cases in every language the engine has
        fixture_cases = [(t, w, 8) for t in FIXTURE_TEXTS for w in (1, 4, 8)]
        core_cases = fixture_cases + CORNER_CASES
        for dialect in languages(binary):
            got_list, ms = run_batch_in_cetta(binary, dialect, core_cases, work, "core")
            for (t, w, ts), got in zip(core_cases, got_list):
                checks += 1
                want = py_wrap(t, w, ts)
                if got != want:
                    failures.append(
                        f"{dialect} core w={w} tab={ts} {t!r}: got={got!r} want={want!r}"
                    )
            perf_metrics[f"core_{dialect}"] = {"cases": len(core_cases), "elapsed_ms": round(ms, 3)}

        # 2. 3,000 randomized fuzz cases on petta
        rng = random.Random(20261202)
        fuzz_cases: list[tuple[str, int, int]] = []
        widths = (1, 2, 3, 4, 5, 7, 8, 13, 40)
        tabsizes = (0, 1, 4, 8, 8, 8)
        for _ in range(3000):
            n_toks = rng.randrange(0, 22)
            text = "".join(rng.choice(FUZZ_POOL) for _ in range(n_toks))
            fuzz_cases.append((text, rng.choice(widths), rng.choice(tabsizes)))
        got_fuzz, fuzz_ms = run_batch_in_cetta(binary, "petta", fuzz_cases, work, "fuzz")
        for (t, w, ts), got in zip(fuzz_cases, got_fuzz):
            checks += 1
            want = py_wrap(t, w, ts)
            if got != want:
                failures.append(f"fuzz w={w} tab={ts} {t!r}: got={got!r} want={want!r}")
        perf_metrics["fuzz_3000_petta"] = {"cases": len(fuzz_cases), "elapsed_ms": round(fuzz_ms, 3)}

        # 3. Large linear-scaling & adversarial performance benchmarks (16 KiB, 64 KiB, 256 KiB)
        # Uses pure wrap-only timing via system:monotonic-ns inside CeTTa!
        prose_unit = "omega irc channel message\twith tabs, emoji🙂, Greek λέξη and hyphens-no-break   \n"
        large_workloads = [
            ("prose_16k_w400", (prose_unit * ((16384 // len(prose_unit)) + 1))[:16384], 400, 8),
            ("prose_16k_w80", (prose_unit * ((16384 // len(prose_unit)) + 1))[:16384], 80, 8),
            ("prose_64k_w80", (prose_unit * ((65536 // len(prose_unit)) + 1))[:65536], 80, 8),
            ("prose_256k_w80", (prose_unit * ((262144 // len(prose_unit)) + 1))[:262144], 80, 8),
            ("nbsp_adversarial_16k_w4", "a" + "\xa0" * 16384, 4, 8),
            ("long_word_16k_w80", "x" * 16384, 80, 8),
            ("tabs_4k_w80", ("a\t" * 2048), 80, 8),
        ]
        for name, payload, w, ts in large_workloads:
            t_py0 = time.perf_counter()
            want = py_wrap(payload, w, ts)
            py_ms = (time.perf_counter() - t_py0) * 1000.0
            got_list, ce_io_ms = run_batch_in_cetta(binary, "petta", [(payload, w, ts)], work, f"perf_{name}")
            ce_pure_ms = measure_pure_wrap_ms(binary, payload, w, ts, work, name)
            checks += 1
            matched = got_list[0] == want
            if not matched:
                failures.append(f"perf {name}: mismatch (got {len(got_list[0])} lines vs want {len(want)})")
            perf_metrics[name] = {
                "input_bytes": len(enc_sp(payload)),
                "output_lines": len(want),
                "cpython_ms": round(py_ms, 3),
                "cetta_pure_wrap_ms": round(ce_pure_ms, 3),
                "cetta_wrap_plus_io_ms": round(ce_io_ms, 3),
                "matched": matched,
            }

        # 4. Refusals & capacity checks
        ref_failures = check_refusals(binary, work)
        checks += 7
        failures.extend(ref_failures)

    summary = {
        "python_version": sys.version.split()[0],
        "binary": str(binary),
        "checks": checks,
        "failures": len(failures),
        "passed": len(failures) == 0,
        "perf_metrics": perf_metrics,
        "first_failures": failures[:20],
    }
    if args.receipt:
        args.receipt.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    for fail in failures[:20]:
        print("FAIL:", fail)
    print(f"str-wrap-codepoints: {checks} checks, {len(failures)} failures")
    for k, v in perf_metrics.items():
        print(f"  {k:26s}: {v}")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
