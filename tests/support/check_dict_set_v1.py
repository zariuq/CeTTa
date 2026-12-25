#!/usr/bin/env python3
"""Native unit tests and mutant check for insertion-ordered (dict:set!)."""
import argparse
from pathlib import Path
import random
import subprocess
import sys
import tempfile

from engine_features import prime_built


def run_metta(binary, dialect_args, source, timeout=60):
    with tempfile.NamedTemporaryFile("w", suffix=".metta", encoding="utf-8", delete=False) as handle:
        handle.write(source)
        path = Path(handle.name)
    try:
        return subprocess.run(
            [str(binary), *dialect_args, "--quiet", str(path)],
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )
    finally:
        path.unlink(missing_ok=True)


def clean_lines(text, ignore=()):
    return [line.strip() for line in text.splitlines() if line.strip() and line.strip() not in ignore]


def run_suite(binary, dict_import="(library dict)"):
    failures = []
    checks = 0

    def check_eq(name, dialect_args, source, expected_lines, ignore=("true", "True", "()")):
        nonlocal checks
        checks += 1
        res = run_metta(binary, dialect_args, source)
        lines = clean_lines(res.stdout, ignore=ignore)
        if res.returncode != 0 or lines != expected_lines:
            failures.append(
                f"{name} ({' '.join(dialect_args)}): rc={res.returncode} "
                f"stdout={lines!r} (want {expected_lines!r}) stderr={res.stderr.strip()!r}"
            )

    # 1. Exact prompt witness in PeTTa and PeTTa-extended.
    prompt_src = f"""
!(import! &self {dict_import})
!(let* (($d (dict:new))
        ($_ (dict:set! $d "b" 1))
        ($_ (dict:set! $d "a" 2))
        ($_ (dict:set! $d "c" 3))
        ($_ (dict:set! $d "a" 9))
        ($_ (dict:remove! $d "b"))
        ($_ (dict:set! $d "b" 4)))
   (progn
     (println! (KEYS (dict:keys $d)))
     (println! (ENTRIES (dict:entries $d)))
     (println! (GETS (dict:get $d "a") (dict:get $d "c") (dict:get $d "b") (dict:size $d)))))
"""
    for profile_args in (["--lang", "petta"], ["--lang", "petta", "--profile", "extended"]):
        check_eq(
            "prompt-witness",
            profile_args,
            prompt_src,
            [
                '(KEYS ("a" "c" "b"))',
                '(ENTRIES (("a" 9) ("c" 3) ("b" 4)))',
                '(GETS 9 3 4 3)',
            ],
        )

    # 2. Existing dict:put! semantics remain unchanged (moves updated key to end).
    put_src = f"""
!(import! &self {dict_import})
!(let* (($d (dict:new))
        ($_ (dict:put! $d "b" 1))
        ($_ (dict:put! $d "a" 2))
        ($_ (dict:put! $d "c" 3))
        ($_ (dict:put! $d "a" 9))
        ($_ (dict:remove! $d "b"))
        ($_ (dict:put! $d "b" 4)))
   (progn
     (println! (PUT-KEYS (dict:keys $d)))
     (println! (PUT-ENTRIES (dict:entries $d)))))
"""
    check_eq(
        "put-unchanged",
        ["--lang", "petta"],
        put_src,
        [
            '(PUT-KEYS ("c" "a" "b"))',
            '(PUT-ENTRIES (("c" 3) ("a" 9) ("b" 4)))',
        ],
    )

    # 3. Four+ keys, repeated first/middle/last updates, same-value update, value-type changes.
    multi_src = f"""
!(import! &self {dict_import})
!(let* (($d (dict:new))
        ($_ (dict:set! $d "b" 1))
        ($_ (dict:set! $d "a" 2))
        ($_ (dict:set! $d "c" 3))
        ($_ (dict:set! $d "d" 4))
        ($_ (dict:set! $d "a" "nine"))
        ($_ (dict:set! $d "b" (nested 1 2)))
        ($_ (dict:set! $d "d" 40))
        ($_ (dict:set! $d "a" "nine"))
        ($_ (dict:remove! $d "b"))
        ($_ (dict:set! $d "b" 5)))
   (progn
     (println! (KEYS (dict:keys $d)))
     (println! (ENTRIES (dict:entries $d)))))
"""
    check_eq(
        "multi-key-updates",
        ["--lang", "petta"],
        multi_src,
        [
            '(KEYS ("a" "c" "d" "b"))',
            '(ENTRIES (("a" "nine") ("c" 3) ("d" 40) ("b" 5)))',
        ],
    )

    # 4. Large dict (> MATCH_TRIE_THRESHOLD=16) with warm probes vs CPython dict oracle.
    rng = random.Random(20261203)
    keys = [f"k{i:02d}" for i in range(40)]
    rng.shuffle(keys)
    oracle = {}
    ops = [f"!(import! &self {dict_import})", "!(let* (($d (dict:new))"]
    for idx, k in enumerate(keys):
        oracle[k] = idx
        ops.append(f'        ($_ (dict:set! $d "{k}" {idx}))')
    # Warm the space with >4 lookups before updates.
    for k in keys[:10]:
        ops.append(f'        ($_ (dict:get $d "{k}"))')
    # Update start, middle, end keys in place.
    for k in (keys[0], keys[1], keys[15], keys[20], keys[25], keys[38], keys[39]):
        val = oracle[k] + 1000
        oracle[k] = val
        ops.append(f'        ($_ (dict:set! $d "{k}" {val}))')
    # Remove several keys and re-insert a subset (must append at end).
    removed = [keys[0], keys[7], keys[19], keys[31], keys[39]]
    for k in removed:
        del oracle[k]
        ops.append(f'        ($_ (dict:remove! $d "{k}"))')
    for k, val in ((keys[0], 9001), (keys[19], 9002), ("brand_new", 9003)):
        oracle[k] = val
        ops.append(f'        ($_ (dict:set! $d "{k}" {val}))')
    ops.append('       )')
    ops.append('   (progn')
    ops.append('     (println! (LARGE-KEYS (dict:keys $d)))')
    ops.append('     (println! (LARGE-ENTRIES (dict:entries $d)))')
    ops.append('     (println! (LARGE-SIZE (dict:size $d)))))')
    expected_keys = "(" + " ".join(f'"{k}"' for k in oracle.keys()) + ")"
    expected_entries = "(" + " ".join(f'("{k}" {v})' for k, v in oracle.items()) + ")"
    large_src = "\n".join(ops) + "\n"
    for profile_args in (["--lang", "petta"], ["--lang", "petta", "--profile", "extended"]):
        check_eq(
            "large-warm-dict-python-oracle",
            profile_args,
            large_src,
            [
                f"(LARGE-KEYS {expected_keys})",
                f"(LARGE-ENTRIES {expected_entries})",
                f"(LARGE-SIZE {len(oracle)})",
            ],
        )

    # 5. Interop with dict:put!, dict:put-keep-first!, dict:put-reject!, and AmbiguousDictKey.
    interop_src = f"""
!(import! &self {dict_import})
!(let* (($d (dict:new))
        ($_ (dict:put! $d "x" 1))
        ($_ (dict:set! $d "y" 2))
        ($_ (dict:set! $d "x" 10))
        ($_ (dict:put-keep-first! $d "y" 99))
        ($rej (dict:put-reject! $d "x" 77)))
   (println! (INTEROP (dict:entries $d) $rej)))
!(let* (($d (dict:new))
        ($_ (add-atom $d (dict:entry "dup" 1)))
        ($_ (add-atom $d (dict:entry "dup" 2)))
        ($err (dict:set! $d "dup" 3)))
   (println! (AMBIG $err)))
"""
    check_eq(
        "interop-and-ambiguous-key",
        ["--lang", "petta"],
        interop_src,
        [
            '(INTEROP (("x" 10) ("y" 2)) (Error dict:put-reject! (DuplicateDictKey "x")))',
            '(AMBIG (Error dict:set! (AmbiguousDictKey "dup")))',
        ],
    )

    # 6. HE-extended, HE default-space, and Prime in-place update parity.
    if dict_import == "(library dict)":
        prime_src = """
!(import! &self dict)
!(bind! &d (dict:new))
!(dict:set! &d "b" 1)
!(dict:set! &d "a" 2)
!(dict:set! &d "c" 3)
!(dict:set! &d "a" 9)
!(dict:keys &d)
!(dict:entries &d)
"""
        if prime_built(binary):
            check_eq(
                "in-place-update",
                ["--lang", "prime"],
                prime_src,
                [
                    '[("b" "a" "c")]',
                    '[(("b" 1) ("a" 9) ("c" 3))]',
                ],
                ignore=("[()]",),
            )
        he_ext_src = """
!(import! &self dict)
!(bind! &d (dict:new))
!(dict:set! &d "b" 1)
!(dict:set! &d "a" 2)
!(dict:set! &d "c" 3)
!(dict:set! &d "a" 9)
!(dict:entries &d)
!(dict:get &d "a")
"""
        check_eq(
            "in-place-update",
            ["--lang", "he", "--profile", "extended"],
            he_ext_src,
            [
                '[(("b" 1) ("a" 9) ("c" 3))]',
                '[9]',
            ],
            ignore=("[()]",),
        )
        he_plain_src = """
!(import! &self dict)
!(bind! &d (new-space))
!(dict:set! &d "b" 1)
!(dict:set! &d "a" 2)
!(dict:set! &d "c" 3)
!(dict:set! &d "a" 9)
!(dict:entries &d)
!(dict:get &d "a")
"""
        check_eq(
            "in-place-update-default-space",
            ["--lang", "he"],
            he_plain_src,
            [
                '[(("b" 1) ("a" 9) ("c" 3))]',
                '[9]',
            ],
            ignore=("[()]",),
        )

    return checks, failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--expect-fail", action="store_true",
                        help="exit 0 only when the suite catches a mutant binary")
    args = parser.parse_args()
    binary = args.binary.resolve()

    checks, failures = run_suite(binary)
    if args.expect_fail:
        if not failures:
            print(f"dict-set-mutant: FAIL, suite passed ({checks} checks) on mutant binary")
            return 1
        print(f"dict-set-mutant: KILLED ({len(failures)}/{checks} checks caught mutant)")
        return 0

    for failure in failures:
        print("FAIL " + failure)
    if failures:
        print(f"dict-set: {checks} checks, {len(failures)} failures")
        return 1

    # Automated library-level mutant: route dict:set! to dict:put! and assert
    # the suite kills it.
    dict_lib = Path(__file__).resolve().parents[2] / "lib/dict.metta"
    source = dict_lib.read_text(encoding="utf-8")
    marker = "(= (dict:set! $d $key $val)"
    if marker not in source:
        print("FAIL lib/dict.metta does not define dict:set!")
        return 1
    head, _, rest = source.partition(marker)
    next_def = rest.find("\n(= (")
    mutated = head + "(= (dict:set! $d $key $val) (dict:put! $d $key $val))\n" + (rest[next_def:] if next_def != -1 else "")
    with tempfile.TemporaryDirectory(prefix="dict-set-mutant-") as tmpdir:
        mutant_path = Path(tmpdir) / "dict_mutant.metta"
        mutant_path.write_text(mutated, encoding="utf-8")
        m_checks, m_failures = run_suite(binary, dict_import=f'"{mutant_path}"')
        if not m_failures:
            print(f"FAIL dict-set library mutant survived ({m_checks} checks)")
            return 1

    print(f"dict-set: {checks} checks, 0 failures (library mutant killed: {len(m_failures)}/{m_checks} caught)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
