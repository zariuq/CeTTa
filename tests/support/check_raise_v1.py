#!/usr/bin/env python3
"""Native unit tests and mutant check for user-level (raise $term)."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile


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


def clean_lines(text):
    return [line.strip() for line in text.splitlines() if line.strip()]


def run_suite(binary, extra_preamble=""):
    failures = []
    checks = 0

    def check_eq(name, dialect_args, source, expected_lines, expect_rc=0):
        nonlocal checks
        checks += 1
        res = run_metta(binary, dialect_args, extra_preamble + source)
        lines = clean_lines(res.stdout)
        if res.returncode != expect_rc or lines != expected_lines:
            failures.append(
                f"{name} ({' '.join(dialect_args)}): rc={res.returncode} (want {expect_rc}) "
                f"stdout={lines!r} (want {expected_lines!r}) stderr={res.stderr.strip()!r}"
            )

    def check_uncaught(name, dialect_args, source, forbidden_marker="AFTER_REACHED"):
        nonlocal checks
        checks += 1
        res = run_metta(binary, dialect_args, extra_preamble + source)
        if res.returncode == 0 or forbidden_marker in res.stdout:
            failures.append(
                f"{name} ({' '.join(dialect_args)}): expected non-zero rc without {forbidden_marker!r}, "
                f"got rc={res.returncode} stdout={res.stdout!r} stderr={res.stderr!r}"
            )

    # 1. Exact prompt witness across PeTTa profiles.
    for profile_args in (["--lang", "petta"], ["--lang", "petta", "--profile", "extended"]):
        check_eq(
            "prompt-witness",
            profile_args,
            '!(case (catch (progn (raise (PyExc "ValueError" "bad")) reached)) '
            '(((Error $f $c) $f) ($v (no-error $v))))\n',
            ['(PyExc "ValueError" "bad")'],
        )
        check_eq(
            "exact-error-shape",
            profile_args,
            '!(catch (progn (raise (PyExc "ValueError" "bad")) reached))\n',
            ['(Error (PyExc "ValueError" "bad") raise)'],
        )

    # 2. Abandons trailing side effects in progn, let, and operand evaluation.
    check_eq(
        "abandon-side-effects",
        ["--lang", "petta"],
        """
!(let $sp (new-space)
   (let $r (catch (progn (raise (PyExc "Stop" "progn")) (add-atom $sp touched)))
     (Pair $r (collapse (get-atoms $sp)))))
!(let $sp (new-space)
   (let $r (catch (let $x (raise (PyExc "Stop" "let")) (add-atom $sp touched)))
     (Pair $r (collapse (get-atoms $sp)))))
!(let $sp (new-space)
   (let $r (catch (+ (raise (PyExc "Stop" "arg")) (progn (add-atom $sp touched) 1)))
     (Pair $r (collapse (get-atoms $sp)))))
!(let $sp (new-space)
   (let $r (catch (progn (add-atom $sp before) (raise (PyExc "Stop" "mid")) (add-atom $sp after)))
     (Pair $r (collapse (get-atoms $sp)))))
""",
        [
            '(Pair (Error (PyExc "Stop" "progn") raise) ())',
            '(Pair (Error (PyExc "Stop" "let") raise) ())',
            '(Pair (Error (PyExc "Stop" "arg") raise) ())',
            '(Pair (Error (PyExc "Stop" "mid") raise) (before))',
        ],
    )

    # 3. Works through nested calls and deep recursion.
    check_eq(
        "nested-and-recursive",
        ["--lang", "petta"],
        """
(= (lvl3 $x) (progn (raise $x) lvl3-after))
(= (lvl2 $x) (progn (lvl3 $x) lvl2-after))
(= (lvl1 $x) (let $v (lvl2 $x) (wrapped $v)))
!(case (catch (lvl1 (PyExc "KeyError" "k")))
   (((Error $f $c) $f) ($v (no-error $v))))
(= (countdown $n)
   (if (== $n 0)
       (raise (PyExc "Zero" 0))
       (+ 1 (countdown (- $n 1)))))
!(case (catch (countdown 40))
   (((Error $f $c) $f) ($v (no-error $v))))
""",
        [
            '(PyExc "KeyError" "k")',
            '(PyExc "Zero" 0)',
        ],
    )

    # 4. Handler can catch and re-raise; handled errors stay contained.
    check_eq(
        "handler-reraise-and-containment",
        ["--lang", "petta"],
        """
!(case (catch
    (case (catch (progn (raise (PyExc "Inner" "i")) inner-after))
      (((Error $f $c) (progn (raise (PyExc "Outer" $f)) handler-after))
       ($v (no-inner $v)))))
  (((Error $f2 $c2) $f2) ($v2 (no-outer $v2))))
!(catch
   (case (catch (raise (PyExc "Handled" "ok")))
     (((Error $f $c) (recovered $f))
      ($v $v))))
""",
        [
            '(PyExc "Outer" (PyExc "Inner" "i"))',
            '(recovered (PyExc "Handled" "ok"))',
        ],
    )

    # 5. Uncaught raise behaves like an uncaught native error: aborts run, non-zero exit.
    native_uncaught = run_metta(binary, ["--lang", "petta"], "!(progn (/ 1 0) AFTER_REACHED)\n!(println! AFTER_REACHED)\n")
    check_uncaught(
        "uncaught-top-level",
        ["--lang", "petta"],
        '!(progn (raise (PyExc "Fatal" "top")) AFTER_REACHED)\n!(println! AFTER_REACHED)\n',
    )
    check_uncaught(
        "uncaught-nested-call",
        ["--lang", "petta"],
        '(= (boom $x) (progn (raise $x) AFTER_REACHED))\n!(boom (PyExc "Fatal" "nested"))\n!(println! AFTER_REACHED)\n',
    )
    check_uncaught(
        "uncaught-handler-reraise",
        ["--lang", "petta"],
        '!(case (catch (raise (PyExc "Inner" "1"))) (((Error $f $c) (raise (PyExc "Reraised" $f)))))'
        '\n!(println! AFTER_REACHED)\n',
    )
    checks += 1
    top_raise = run_metta(binary, ["--lang", "petta"], extra_preamble + '!(raise (PyExc "Fatal" "rc"))\n!(println! AFTER_REACHED)\n')
    if top_raise.returncode != native_uncaught.returncode or "AFTER_REACHED" in top_raise.stdout:
        failures.append(
            f"uncaught-exit-parity: raise rc={top_raise.returncode} vs native (/ 1 0) rc={native_uncaught.returncode}"
        )

    # 6. Interaction with collapse and superpose (matches native error_outcomes.metta).
    check_eq(
        "collapse-and-superpose",
        ["--lang", "petta"],
        """
!(catch (collapse (progn (raise (PyExc "C" "1")) 99)))
!(collapse (catch (progn (raise (PyExc "C" "2")) 99)))
!(collapse (superpose ((catch (raise (PyExc "C" "3"))) 42)))
!(collapse (catch (superpose ((raise (PyExc "C" "4")) 42))))
""",
        [
            '(Error (PyExc "C" "1") raise)',
            '((Error (PyExc "C" "2") raise))',
            '((Error (PyExc "C" "3") raise) 42)',
            '((Error (PyExc "C" "4") raise))',
        ],
    )

    # 7. Eager evaluation of term, diverse payloads, and wrong-arity refusal.
    check_eq(
        "eager-eval-and-payloads",
        ["--lang", "petta"],
        """
!(import! &self (library str))
!(case (catch (raise (PyExc "ValueError" (str:concat "a" "b")))) (((Error $f $c) $f)))
!(case (catch (raise (/ 1 0))) (((Error $f $c) $f)))
!(case (catch (raise 42)) (((Error $f $c) $f)))
!(case (catch (raise "oops")) (((Error $f $c) $f)))
!(case (catch (raise ())) (((Error $f $c) $f)))
!(case (catch (raise (Error inner why))) (((Error $f $c) $f)))
!(case (catch (raise)) (((Error $f $c) $c)))
!(case (catch (raise 1 2)) (((Error $f $c) $c)))
""",
        [
            'true',
            '(PyExc "ValueError" "ab")',
            '(evaluation_error zero_divisor)',
            '42',
            '"oops"',
            '()',
            '(Error inner why)',
            'IncorrectNumberOfArguments',
            'IncorrectNumberOfArguments',
        ],
    )

    # 8. HE AI failure-values profile parity.
    check_eq(
        "he-ai-failure-values",
        ["--lang", "he", "--profile", "ai"],
        '!(ai:experiment failure-values)\n'
        '!(case (catch (let $_ (raise (PyExc "ValueError" "bad")) reached)) '
        '(((Error $f $c) $f) ($v (no-error $v))))\n',
        ['[(PyExc "ValueError" "bad")]'],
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
            print(f"raise-mutant: FAIL, suite passed ({checks} checks) on mutant binary")
            return 1
        print(f"raise-mutant: KILLED ({len(failures)}/{checks} checks caught mutant)")
        return 0

    for failure in failures:
        print("FAIL " + failure)
    if failures:
        print(f"raise: {checks} checks, {len(failures)} failures")
        return 1

    # Built-in semantic mutant: a plain non-raising Error constructor does not
    # unwind enclosing progn/catch and must be caught by the test harness.
    mutant_res = run_metta(
        binary,
        ["--lang", "petta"],
        '(= (mutant-raise $x) (Error $x raise))\n'
        '!(case (catch (progn (mutant-raise (PyExc "ValueError" "bad")) reached)) '
        '(((Error $f $c) $f) ($v (no-error $v))))\n',
    )
    if clean_lines(mutant_res.stdout) == ['(PyExc "ValueError" "bad")']:
        print("FAIL built-in non-raising mutant was not distinguished")
        return 1

    print(f"raise: {checks} checks, 0 failures (mutant check killed)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
