#!/usr/bin/env python3
"""Module composition laws across HE and PeTTa.

Verifies the seven module laws under each dialect's own semantics:
  1. Sharing (diamond import contributes atoms, definitions, effects, and
     equations once, including under distinct relative path spellings).
  2. Idempotence (importing twice equals importing once).
  3. Protection (HE isolates the shared module space while &self extends it;
     PeTTa executes into each target space independently).
  4. Renaming (import-as! maps function definitions (=, =%), bodies, type
     assignments (:), subtype assignments (:<), equations (=e, =e>, =e<),
     and quoted code without leaking unrenamed definitions or renaming
     un-declared data constructors).
  5. Commuting (independent modules commute up to bag order, including
     overlapping =e classes, cross-module =e> preference cycles, and head
     aliases).
  6. Removal and cycles (HE protects imported atoms from importer remove-atom
     and rejects import cycles with ModuleImportCycle; PeTTa stores imported
     atoms directly in &self and breaks cycles via no-op re-entry).
  7. Equations across modules (classes join transitively across imports,
     preferences compose, head aliases cross modules, and base spaces stay
     isolated from importer equations).
"""

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def run_metta(cetta: Path, work_dir: Path, files: dict, flags: list,
              entry: str = "main.metta"):
    case_dir = Path(tempfile.mkdtemp(dir=work_dir))
    try:
        for rel, content in files.items():
            target = case_dir / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(content, encoding="utf-8")
        proc = subprocess.run(
            [str(cetta), *flags, str(case_dir / entry)],
            cwd=case_dir,
            capture_output=True,
            text=True,
            timeout=30,
        )
        lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
        return proc.returncode, lines, proc.stderr.strip()
    finally:
        shutil.rmtree(case_dir, ignore_errors=True)


def check_eq(label: str, got, expected):
    if got != expected:
        raise AssertionError(f"{label}:\n  expected: {expected!r}\n  got:      {got!r}")


def check_bag_line(label: str, got_line: str, expected_items: list, is_he: bool):
    s = got_line.strip()
    if is_he:
        assert s.startswith("[(") and s.endswith(")]"), f"{label}: unexpected HE tuple {s!r}"
        inner = s[2:-2].strip()
    else:
        assert s.startswith("(") and s.endswith(")"), f"{label}: unexpected PeTTa tuple {s!r}"
        inner = s[1:-1].strip()
    items = sorted(inner.split()) if inner else []
    check_eq(label, items, sorted(expected_items))


def test_sharing(cetta: Path, work: Path):
    # Diamond import with data, definitions, type assignments, init side-effect,
    # and distinct relative path spellings.
    files = {
        "sub/shared.metta": (
            "(shared-fact 1)\n"
            "(: shared-fn (-> Number Number))\n"
            "(= (shared-fn $x) (+ $x 10))\n"
            "!(add-atom &self (init-ran tick))\n"
        ),
        "left.metta": "!(import! &self sub/shared)\n",
        "sub/right.metta": "!(import! &self ./shared.metta)\n",
        "main.metta": (
            "!(import! &self left)\n"
            "!(import! &self sub/right)\n"
            "!(collapse (match &self (shared-fact $x) $x))\n"
            "!(collapse (shared-fn 5))\n"
            "!(collapse (get-type shared-fn))\n"
            "!(collapse (match &self (init-ran $t) $t))\n"
        ),
    }
    rc, lines, err = run_metta(cetta, work, files, ["--lang", "he"])
    check_eq("sharing HE rc", (rc, err), (0, ""))
    check_eq("sharing HE results", lines[-4:], ["[(1)]", "[(15)]", "[((-> Number Number))]", "[(tick)]"])

    rc, lines, err = run_metta(cetta, work, files, ["--lang", "petta"])
    check_eq("sharing PeTTa rc", (rc, err), (0, ""))
    check_eq("sharing PeTTa results", lines[-4:], ["(1)", "(15)", "((-> Number Number))", "(tick)"])

    # Diamond import with =e equations
    files_eq = {
        "shared.metta": "(=e Cold Cool)\n(= (temp Cold) brisk)\n(reading Cold)\n",
        "left.metta": "!(import! &self shared)\n(=e Cool Mild)\n",
        "right.metta": "!(import! &self shared)\n(=e Cool Warm)\n",
        "main.metta": (
            "!(import! &self left)\n"
            "!(import! &self right)\n"
            "!(eq:same &self Mild Warm)\n"
            "!(collapse (temp Warm))\n"
            "!(collapse (eq:match &self (reading Mild) ok))\n"
        ),
    }
    for name, flags, exp in [
        ("HE-ext", ["--lang", "he", "--profile", "extended"], ["[True]", "[(brisk)]", "[(ok)]"]),
        ("PeTTa-ext", ["--lang", "petta", "--profile", "extended"], ["true", "(brisk)", "(ok)"]),
    ]:
        rc, lines, err = run_metta(cetta, work, files_eq, flags)
        check_eq(f"sharing-eq {name} rc", (rc, err), (0, ""))
        check_eq(f"sharing-eq {name} results", lines[-3:], exp)


def test_idempotence(cetta: Path, work: Path):
    base = {
        "base.metta": (
            "(item 7)\n"
            "(= (inc $x) (+ $x 1))\n"
            "(: inc (-> Number Number))\n"
            "(=e Alpha Beta)\n"
        ),
    }
    once_main = (
        "!(import! &self base)\n"
        "!(collapse (match &self (item $x) $x))\n"
        "!(collapse (inc 4))\n"
        "!(collapse (get-type inc))\n"
        "!(collapse (eq:class &self Alpha))\n"
    )
    twice_main = "!(import! &self base)\n" + once_main
    for name, flags in [
        ("HE-ext", ["--lang", "he", "--profile", "extended"]),
        ("PeTTa-ext", ["--lang", "petta", "--profile", "extended"]),
    ]:
        rc1, lines1, err1 = run_metta(cetta, work, {**base, "main.metta": once_main}, flags)
        rc2, lines2, err2 = run_metta(cetta, work, {**base, "main.metta": twice_main}, flags)
        check_eq(f"idempotence {name} rc", (rc1, err1, rc2, err2), (0, "", 0, ""))
        check_eq(f"idempotence {name} answers", lines2[-4:], lines1[-4:])


def test_protection(cetta: Path, work: Path):
    # Importer adds a definition on module's head and an =e equation on module's
    # constants. Check both &self (extending) and &m (module space isolation).
    files = {
        "modp.metta": (
            "(= (m-helper $x) (+ $x 1))\n"
            "(= (m-call $x) (m-helper $x))\n"
            "(= (m-label Cold) frosty)\n"
        ),
        "main.metta": (
            "!(import! &self modp)\n"
            "!(import! &m modp)\n"
            "(= (m-helper 5) 99)\n"
            "(=e Cold Warm)\n"
            "!(collapse (m-call 5))\n"
            "!(collapse (m-label Warm))\n"
            "!(eq:same &self Cold Warm)\n"
            "!(eq:same &m Cold Warm)\n"
        ),
    }
    rc, lines, err = run_metta(cetta, work, files, ["--lang", "he", "--profile", "extended"])
    check_eq("protection HE rc", (rc, err), (0, ""))
    check_bag_line("protection HE m-call", lines[-4], ["6", "99"], is_he=True)
    check_eq("protection HE eq/isolation", lines[-3:], ["[(frosty)]", "[True]", "[False]"])

    rc, lines, err = run_metta(cetta, work, files, ["--lang", "petta", "--profile", "extended"])
    check_eq("protection PeTTa rc", (rc, err), (0, ""))
    check_eq("protection PeTTa results", lines[-4:], ["(6 99)", "(frosty)", "true", "false"])

    # Live mutation on &m: visible in HE (shared module space), isolated in PeTTa.
    live_files = {
        "m.metta": "(orig 1)\n(= (f 1) one)\n",
        "main.metta": (
            "!(import! &self m)\n"
            "!(import! &m m)\n"
            "!(add-atom &m (added-live 2))\n"
            "!(add-atom &m (= (f 2) two))\n"
            "!(collapse (match &self (added-live $x) $x))\n"
            "!(collapse (f 2))\n"
        ),
    }
    rc, lines, err = run_metta(cetta, work, live_files, ["--lang", "he"])
    check_eq("live-module HE rc", (rc, err), (0, ""))
    check_eq("live-module HE sees &m write", lines[-2:], ["[(2)]", "[(two)]"])

    rc, lines, err = run_metta(cetta, work, live_files, ["--lang", "petta"])
    check_eq("live-module PeTTa rc", (rc, err), (0, ""))
    check_eq("live-module PeTTa isolates &m copy", lines[-2:], ["()", "()"])

    types = {
        "m.metta": "(: declared-example DeclaredChild)\n",
        "main.metta": (
            "!(import! &self m)\n!(import! &m m)\n"
            "!(collapse (get-type declared-example))\n"
            "!(add-atom &m (:< DeclaredChild DeclaredParent))\n"
            "!(collapse (get-type declared-example))\n"
            "!(remove-atom &m (:< DeclaredChild DeclaredParent))\n"
            "!(collapse (get-type declared-example))\n"
        ),
    }
    rc, lines, err = run_metta(cetta, work, types, ["--lang", "he", "--profile", "extended"])
    check_eq("live-module HE type reads", (rc, err), (0, ""))
    check_eq("imported subtype appears and disappears after a module edit",
             [line for line in lines if line.startswith("[(Declared")],
             ["[(DeclaredChild)]", "[(DeclaredChild DeclaredParent)]", "[(DeclaredChild)]"])


def test_renaming(cetta: Path, work: Path):
    # Full import-as! signature morphism across =, =%, :, :<, =e, =e>, =e<,
    # bodies, quoted code, shared namespace stripping, and data constructors.
    files = {
        "renmod.metta": (
            "(: RSuper Type)\n"
            "(: RSub Type)\n"
            "(:< RSub RSuper)\n"
            "(:< RNum Number)\n"
            "(: RBox (-> Number RSuper))\n"
            "(: r-fn (-> Number Number))\n"
            "(= (r-helper $x) (+ $x 1))\n"
            "(= (r-fn $x) (r-helper (* $x 2)))\n"
            "(= (r-const) 42)\n"
            "(=% (r-dir $x) (+ $x 2))\n"
            "(=e> r-cold r-warm)\n"
            "(= (r-temp r-cold) chilly)\n"
            "(= (r-quote) (quote (r-fn 10)))\n"
            "(= (r-wrap $x) (PlainTag $x))\n"
        ),
        "nsmod.metta": (
            "(: ns:base (-> Number Number))\n"
            "(= (ns:base $x) (+ $x 100))\n"
            "(=e ns:zero ns:nil)\n"
        ),
        "main.metta": (
            "!(import-as! &self renmod p)\n"
            "!(import-as! &self nsmod q)\n"
            "!(p:r-fn 5)\n"
            "!(r-fn 5)\n"
            "!(+ (p:r-const) 1)\n"
            "!(p:r-dir 5)\n"
            "!(r-dir 5)\n"
            "!(get-type p:RBox)\n"
            "!(get-type RBox)\n"
            "!(collapse (match &self (:< p:RSub $t) $t))\n"
            "!(collapse (match &self (:< RSub $t) $t))\n"
            "!(collapse (match &self (:< p:RNum $t) $t))\n"
            "!(eq:same &self p:r-cold p:r-warm)\n"
            "!(eq:same &self r-cold r-warm)\n"
            "!(eq:norm &self p:r-cold)\n"
            "!(p:r-temp p:r-warm)\n"
            "!(r-temp r-cold)\n"
            "!(p:r-quote)\n"
            "!(p:r-wrap 7)\n"
            "!(q:base 5)\n"
            "!(eq:same &self q:zero q:nil)\n"
            "!(eq:same &self ns:zero ns:nil)\n"
        ),
    }

    rc, lines, err = run_metta(cetta, work, files, ["--lang", "he", "--profile", "extended"])
    check_eq("renaming HE-ext rc", (rc, err), (0, ""))
    check_eq(
        "renaming HE-ext results",
        lines[-20:],
        [
            "[11]",
            "[(r-fn 5)]",
            "[43]",
            "[7]",
            "[(r-dir 5)]",
            "[(-> Number p:RSuper)]",
            "[%Undefined%]",
            "[(p:RSuper)]",
            "[()]",
            "[(Number)]",
            "[True]",
            "[False]",
            "[p:r-warm]",
            "[chilly]",
            "[(r-temp r-cold)]",
            "[(quote (p:r-fn 10))]",
            "[(PlainTag 7)]",
            "[105]",
            "[True]",
            "[False]",
        ],
    )

    rc, lines, err = run_metta(cetta, work, files, ["--lang", "petta", "--profile", "extended"])
    check_eq("renaming PeTTa-ext rc", (rc, err), (0, ""))
    check_eq(
        "renaming PeTTa-ext results",
        lines[-20:],
        [
            "11",
            "(r-fn 5)",
            "43",
            "7",
            "(r-dir 5)",
            "(-> Number p:RSuper)",
            "%Undefined%",
            "(p:RSuper)",
            "()",
            "(Number)",
            "true",
            "false",
            "p:r-warm",
            "chilly",
            "(r-temp r-cold)",
            "(p:r-fn 10)",
            "(PlainTag 7)",
            "105",
            "true",
            "false",
        ],
    )


def test_commuting(cetta: Path, work: Path):
    # Independent modules including overlapping =e classes, cross-module =e>
    # preference cycles, and head aliases commute up to bag order.
    mods = {
        "ma.metta": (
            "(fact a)\n"
            "(=e> Cold Warm)\n"
            "(=e f g)\n"
            "(= (f Cold) ok-a)\n"
        ),
        "mb.metta": (
            "(fact b)\n"
            "(=e> Warm Cold)\n"
            "(= (g Warm) ok-b)\n"
        ),
    }
    tail = (
        "!(eq:norm &self Warm)\n"
        "!(collapse (eq:class &self Warm))\n"
        "!(collapse (match &self (fact $x) $x))\n"
        "!(collapse (g Cold))\n"
    )
    ab = {**mods, "main.metta": "!(import! &self ma)\n!(import! &self mb)\n" + tail}
    ba = {**mods, "main.metta": "!(import! &self mb)\n!(import! &self ma)\n" + tail}

    for name, flags, is_he in [
        ("HE-ext", ["--lang", "he", "--profile", "extended"], True),
        ("PeTTa-ext", ["--lang", "petta", "--profile", "extended"], False),
    ]:
        rc1, l1, err1 = run_metta(cetta, work, ab, flags)
        rc2, l2, err2 = run_metta(cetta, work, ba, flags)
        check_eq(f"commuting {name} rc", (rc1, err1, rc2, err2), (0, "", 0, ""))
        # eq:norm and eq:class are order-independent canonical outputs.
        check_eq(f"commuting {name} eq:norm", l1[-4], l2[-4])
        check_eq(f"commuting {name} eq:class", l1[-3], l2[-3])
        check_bag_line(f"commuting {name} facts AB", l1[-2], ["a", "b"], is_he)
        check_bag_line(f"commuting {name} facts BA", l2[-2], ["a", "b"], is_he)
        check_bag_line(f"commuting {name} g AB", l1[-1], ["ok-a", "ok-b"], is_he)
        check_bag_line(f"commuting {name} g BA", l2[-1], ["ok-a", "ok-b"], is_he)


def test_removal_and_cycles(cetta: Path, work: Path):
    # Removal of an imported atom: protected in HE, removed in PeTTa.
    rem_files = {
        "rmod.metta": "(rfact 1)\n(= (rfn 1) ok)\n",
        "main.metta": (
            "!(import! &self rmod)\n"
            "!(remove-atom &self (rfact 1))\n"
            "!(remove-atom &self (= (rfn 1) ok))\n"
            "!(collapse (match &self (rfact $x) $x))\n"
            "!(collapse (rfn 1))\n"
        ),
    }
    rc, lines, err = run_metta(cetta, work, rem_files, ["--lang", "he"])
    check_eq("removal HE rc", (rc, err), (0, ""))
    check_eq("removal HE preserves imported atoms", lines[-2:], ["[(1)]", "[(ok)]"])

    rc, lines, err = run_metta(cetta, work, rem_files, ["--lang", "petta"])
    check_eq("removal PeTTa rc", (rc, err), (0, ""))
    check_eq("removal PeTTa removes imported atoms", lines[-2:], ["()", "((rfn 1))"])

    # HE: removing an own duplicate removes only the own copy, preserving the module's.
    dup_files = {
        "rmod.metta": "(rfact 1)\n",
        "main.metta": (
            "!(import! &self rmod)\n"
            "!(add-atom &self (rfact 1))\n"
            "!(collapse (match &self (rfact $x) $x))\n"
            "!(remove-atom &self (rfact 1))\n"
            "!(collapse (match &self (rfact $x) $x))\n"
        ),
    }
    rc, lines, err = run_metta(cetta, work, dup_files, ["--lang", "he"])
    check_eq("removal-dup HE rc", (rc, err), (0, ""))
    check_eq("removal-dup HE keeps module copy", lines[-3:], ["[(1 1)]", "[()]", "[(1)]"])

    # Import cycles: refused with ModuleImportCycle in HE, no-op re-entry in PeTTa.
    cyc_files = {
        "ca.metta": "!(import! &self cb)\n(from-a 1)\n(= (fa) a-ok)\n",
        "cb.metta": "!(import! &self ca)\n(from-b 2)\n(= (fb) b-ok)\n",
        "main.metta": (
            "!(import! &self ca)\n"
            "!(fa)\n"
            "!(fb)\n"
            "!(collapse (match &self (from-a $x) $x))\n"
            "!(collapse (match &self (from-b $x) $x))\n"
        ),
    }
    rc, lines, err = run_metta(cetta, work, cyc_files, ["--lang", "he"])
    assert any("ModuleImportCycle" in ln for ln in lines) or "ModuleImportCycle" in err, (
        f"cycle HE should report ModuleImportCycle, got rc={rc}, out={lines}, err={err}"
    )

    rc, lines, err = run_metta(cetta, work, cyc_files, ["--lang", "petta"])
    check_eq("cycle PeTTa rc", (rc, err), (0, ""))
    check_eq("cycle PeTTa loads both", lines[-4:], ["a-ok", "b-ok", "(1)", "(2)"])

    # A linked back edge to &self succeeds without exposing the half-loaded
    # module. Asking for an actual handle or a link into a different space
    # still requires a completed module, and a missing source still raises.
    guarded = {
        "main.metta": (
            "!(import! &self na)\n"
            "!(collapse (match &self (after $x) $x))\n"
        ),
        "na.metta": "(during private)\n!(import! &self nb)\n(after ok)\n",
        "nb.metta": (
            "!(println! (catch (import! &fresh ./na.metta)))\n"
            "!(bind! &other (new-space))\n"
            "!(println! (catch (import! &other ./na.metta)))\n"
            "!(println! (catch (import! &self ./absent.metta)))\n"
            "!(println! (catch (import! &self ./na.metta)))\n"
            "!(println! (collapse (match &self (during $x) $x)))\n"
        ),
    }
    rc, lines, err = run_metta(cetta, work, guarded, ["--lang", "petta", "--petta-linked-import"])
    check_eq("cycle PeTTa-linked rc", (rc, err), (0, ""))
    check_eq("cycle PeTTa-linked boundaries", lines, [
        '(Error (import! &fresh ./na.metta) (ModuleImportCycle "na.metta"))',
        '(Error (import! &other ./na.metta) (ModuleImportCycle "na.metta"))',
        "(Error (existence_error source_sink ./absent.metta) (context import! ./absent.metta))",
        "true", "()", "true", "(ok)",
    ])


def test_equations_across_modules(cetta: Path, work: Path):
    # 3-module chain joining classes, composing preferences, cross-module head
    # alias, directional =% + =e, and base isolation.
    files = {
        "ebase.metta": (
            "(=e> Cold Cool)\n"
            "(= (label Cold) chilly)\n"
            "(=% (dprobe Cold) dir-ok)\n"
            "(= (f $x) (+ $x 10))\n"
            "(sensor Cold)\n"
        ),
        "emid.metta": (
            "!(import! &self ebase)\n"
            "(=e> Cool Warm)\n"
            "(=e f g)\n"
        ),
        "main.metta": (
            "!(import! &self emid)\n"
            "!(import! &base ebase)\n"
            "(=e> Warm Balmy)\n"
            "!(eq:norm &self Cold)\n"
            "!(collapse (eq:class &self Cold))\n"
            "!(label Balmy)\n"
            "!(dprobe Balmy)\n"
            "!(g 5)\n"
            "!(collapse (eq:match &self (sensor Balmy) ok))\n"
            "!(eq:same &base Cold Balmy)\n"
        ),
    }

    rc, lines, err = run_metta(cetta, work, files, ["--lang", "he", "--profile", "extended"])
    check_eq("equations-across-modules HE-ext rc", (rc, err), (0, ""))
    check_eq(
        "equations-across-modules HE-ext results",
        lines[-7:],
        [
            "[Balmy]",
            "[(Balmy Cold Cool Warm)]",
            "[chilly]",
            "[dir-ok]",
            "[15]",
            "[(ok)]",
            "[False]",
        ],
    )

    rc, lines, err = run_metta(cetta, work, files, ["--lang", "petta", "--profile", "extended"])
    check_eq("equations-across-modules PeTTa-ext rc", (rc, err), (0, ""))
    check_eq(
        "equations-across-modules PeTTa-ext results",
        lines[-7:],
        [
            "Balmy",
            "(Balmy Cold Cool Warm)",
            "chilly",
            "dir-ok",
            "15",
            "(ok)",
            "false",
        ],
    )


def test_import_vs_include_and_linked_petta(cetta: Path, work: Path):
    """Law 8: `import!` (linked space) vs `include` (atoms into current space)
    across HE, PeTTa default, and PeTTa `--petta-linked-import`."""
    # `include` puts atoms directly into the current space in both plain HE
    # and plain PeTTa (so remove-atom on &self removes them directly).
    inc_files = {
        "inc_mod.metta": (
            "(inc-fact 10)\n"
            "(= (inc-fn $x) (+ $x 100))\n"
        ),
        "main.metta": (
            "!(include inc_mod)\n"
            "!(inc-fn 7)\n"
            "!(collapse (match &self (inc-fact $x) $x))\n"
            "!(let $_ (remove-atom &self (inc-fact 10))\n"
            "   (collapse (match &self (inc-fact $x) $x)))\n"
        ),
    }
    rc, lines, err = run_metta(cetta, work, inc_files, ["--lang", "he"])
    check_eq("include HE rc", (rc, err), (0, ""))
    check_eq("include HE results", lines[-3:], ["[107]", "[(10)]", "[()]"])

    rc, lines, err = run_metta(cetta, work, inc_files, ["--lang", "petta"])
    check_eq("include PeTTa rc", (rc, err), (0, ""))
    check_eq("include PeTTa results", lines[-3:], ["107", "(10)", "()"])

    rc, lines, err = run_metta(
        cetta, work, inc_files, ["--lang", "petta", "--petta-linked-import"]
    )
    check_eq("include PeTTa-linked rc", (rc, err), (0, ""))
    check_eq("include PeTTa-linked results", lines[-3:], ["107", "(10)", "()"])

    # Under `--petta-linked-import`, `import!` links the module in its own
    # space (live writes on &m visible in &self; remove-atom on &self cannot
    # delete module's own atoms), matching HE's linked-module semantics.
    linked_files = {
        "m.metta": "(orig 1)\n(= (f 1) one)\n",
        "main.metta": (
            "!(import! &self m)\n"
            "!(import! &m m)\n"
            "!(add-atom &m (added-live 2))\n"
            "!(add-atom &m (= (f 2) two))\n"
            "!(let $_ (remove-atom &self (orig 1))\n"
            "   (collapse (match &self (orig $x) $x)))\n"
            "!(collapse (match &self (added-live $x) $x))\n"
            "!(collapse (f 2))\n"
        ),
    }
    rc, lines, err = run_metta(cetta, work, linked_files, ["--lang", "he"])
    check_eq("linked-import HE rc", (rc, err), (0, ""))
    check_eq("linked-import HE results", lines[-3:], ["[(1)]", "[(2)]", "[(two)]"])

    rc, lines, err = run_metta(
        cetta, work, linked_files, ["--lang", "petta", "--petta-linked-import"]
    )
    check_eq("linked-import PeTTa-linked rc", (rc, err), (0, ""))
    check_eq("linked-import PeTTa-linked results", lines[-3:], ["(1)", "(2)", "(two)"])


def test_import_as_shared_state_and_fresh_constructor(cetta: Path, work: Path):
    """Law 9: `import-as!` renames and shares one module instance under several
    prefixes (setup runs once; state is shared across prefixes) in both HE and
    PeTTa, while fresh independent instances come from a constructor around
    `new-space`."""
    # Stateful counter stored in a module-private space bound once at load time.
    stateful_files = {
        "counter.metta": (
            "!(bind! &cnt (new-space))\n"
            "!(add-atom &cnt (val 0))\n"
            "!(add-atom &self (init-ran tick))\n"
            "(= (cur) (match &cnt (val $n) $n))\n"
            "(= (bump)\n"
            "   (let $n (match &cnt (val $x) $x)\n"
            "     (let $_ (remove-atom &cnt (val $n))\n"
            "       (let $next (+ $n 1)\n"
            "         (let $_ (add-atom &cnt (val $next))\n"
            "           $next)))))\n"
        ),
        "main.metta": (
            "!(import-as! &self counter a)\n"
            "!(import-as! &self counter b)\n"
            "!(import-as! &self counter a)\n"
            "!(a:cur)\n"
            "!(a:bump)\n"
            "!(b:cur)\n"
            "!(b:bump)\n"
            "!(a:cur)\n"
            "!(collapse (match &self (init-ran $t) $t))\n"
        ),
    }
    rc, lines, err = run_metta(
        cetta, work, stateful_files, ["--lang", "he", "--profile", "extended"]
    )
    check_eq("import-as shared-state HE rc", (rc, err), (0, ""))
    check_eq(
        "import-as shared-state HE results",
        lines[-6:],
        ["[0]", "[1]", "[1]", "[2]", "[2]", "[(tick)]"],
    )

    rc, lines, err = run_metta(
        cetta, work, stateful_files, ["--lang", "petta"]
    )
    check_eq("import-as shared-state PeTTa rc", (rc, err), (0, ""))
    check_eq(
        "import-as shared-state PeTTa results",
        lines[-6:],
        ["0", "1", "1", "2", "2", "(tick)"],
    )

    # Also test a second stateful import-as! in HE using `new-state` / `change-state!`,
    # directly covering HE's historical failure on repeated stateful import-as!.
    he_state_cell_files = {
        "state_mod.metta": (
            "!(bind! &cell (new-state 0))\n"
            "(= (read-cell) (get-state &cell))\n"
            "(= (bump-cell)\n"
            "   (let $n (get-state &cell)\n"
            "     (let $_ (change-state! &cell (+ $n 1))\n"
            "       (get-state &cell))))\n"
        ),
        "main.metta": (
            "!(import-as! &self state_mod p)\n"
            "!(import-as! &self state_mod q)\n"
            "!(p:read-cell)\n"
            "!(p:bump-cell)\n"
            "!(q:read-cell)\n"
            "!(q:bump-cell)\n"
            "!(p:read-cell)\n"
        ),
    }
    rc, lines, err = run_metta(
        cetta, work, he_state_cell_files, ["--lang", "he", "--profile", "extended"]
    )
    check_eq("import-as new-state HE rc", (rc, err), (0, ""))
    check_eq(
        "import-as new-state HE results",
        lines[-5:],
        ["[0]", "[1]", "[1]", "[2]", "[2]"],
    )

    # The instance's own space under its own name and under prefixes: a write
    # through any name is read through every other, and a write addressed to
    # a prefix's space is made to the instance in the module's own names.
    # HE: a fresh `import!` token denotes the instance, a fresh `import-as!`
    # token the prefix's space.
    named_files = {
        "named.metta": (
            "(= (known) 0)\n"
            "(= (learn $x) (add-atom &self (= (known) $x)))\n"
        ),
        "main.metta": (
            "!(import-as! &self named t)\n"
            "!(import-as! &self named u)\n"
            "!(import! &m named)\n"
            "!(add-atom &m (= (known) 7))\n"
            "!(collapse (t:known))\n"
            "!(import-as! &v named w)\n"
            "!(add-atom &v (= (w:known) 8))\n"
            "!(collapse (match &m (= (known) $x) $x))\n"
            "!(t:learn 9)\n"
            "!(collapse (u:known))\n"
            "!(remove-atom &v (= (w:known) 0))\n"
            "!(collapse (match &m (= (known) $x) $x))\n"
            "!(collapse (match &v (= (w:known) $x) $x))\n"
        ),
    }
    rc, lines, err = run_metta(
        cetta, work, named_files, ["--lang", "he", "--profile", "extended"]
    )
    check_eq("import-as one instance HE rc", (rc, err), (0, ""))
    check_eq(
        "import-as one instance HE results",
        [lines[i] for i in (4, 7, 9, 11, 12)],
        ["[(0 7)]", "[(0 7 8)]", "[(0 7 8 9)]", "[(9 7 8)]", "[(9 7 8)]"],
    )
    # PeTTa, its imports linked: `import!` links the instance under its own
    # names, which the module's own code and the prefixes share.
    petta_named_main = (
        "!(import-as! &self named t)\n"
        "!(import! &self named)\n"
        "!(learn 5)\n"
        "!(collapse (t:known))\n"
        "!(t:learn 6)\n"
        "!(collapse (known))\n"
        "!(import-as! &self named u)\n"
        "!(collapse (u:known))\n"
    )
    rc, lines, err = run_metta(
        cetta, work, {**named_files, "main.metta": petta_named_main},
        ["--lang", "petta", "--petta-linked-import"]
    )
    check_eq("import-as one instance PeTTa-linked rc", (rc, err), (0, ""))
    check_eq(
        "import-as one instance PeTTa-linked results",
        [lines[i] for i in (3, 5, 7)],
        ["(0 5)", "(0 5 6)", "(0 5 6)"],
    )
    # PeTTa's import! copies: the copy is the importer's own, and the
    # prefixes still name the one instance.
    rc, lines, err = run_metta(
        cetta, work, {**named_files, "main.metta": petta_named_main},
        ["--lang", "petta"]
    )
    check_eq("import-as one instance PeTTa rc", (rc, err), (0, ""))
    check_eq(
        "import-as one instance PeTTa results",
        [lines[i] for i in (3, 5, 7)],
        ["(0)", "(0 5)", "(0 6)"],
    )
    # Through a prefix the module's definition has the prefix's name; a write
    # that spells it by the module's own name is refused, in HE too, and
    # writes nothing (PeTTa: tests/petta/import_as_view_writes.metta).
    he_private_main = (
        "!(import-as! &v named w)\n"
        "!(add-atom &v (= (w:known) 8))\n"
        "!(collapse (match &v (= (w:known) $x) $x))\n"
        "!(add-atom &v (= (known) 9))\n"
    )
    rc, lines, err = run_metta(
        cetta, work, {**named_files, "main.metta": he_private_main},
        ["--lang", "he", "--profile", "extended"]
    )
    check_eq("import-as private name HE rc", (rc, err), (0, ""))
    check_eq("import-as private name HE written", lines[2], "[(0 8)]")
    # The refusal names the space as the program does, by its token.
    check_eq("import-as private name HE refusal",
             lines[3] if len(lines) > 3 else "",
             "[(Error (add-atom &v (= (known) 9)) (permission_error modify"
             " private_procedure (/ known 0)))]")

    # Fresh independent instances via an exported constructor around `new-space`.
    factory_files = {
        "counter_factory.metta": (
            "(= (make-counter)\n"
            "   (let $s (new-space)\n"
            "     (let $_ (add-atom $s (val 0)) $s)))\n"
            "(= (counter-cur $s) (match $s (val $n) $n))\n"
            "(= (counter-bump $s)\n"
            "   (let $n (match $s (val $x) $x)\n"
            "     (let $_ (remove-atom $s (val $n))\n"
            "       (let $next (+ $n 1)\n"
            "         (let $_ (add-atom $s (val $next))\n"
            "           $next)))))\n"
        ),
        "main.metta": (
            "!(import! &self counter_factory)\n"
            "!(let $c1 (make-counter)\n"
            "   (let $c2 (make-counter)\n"
            "     (let $_1 (counter-bump $c1)\n"
            "       (let $_2 (counter-bump $c1)\n"
            "         ((counter-cur $c1) (counter-cur $c2))))))\n"
        ),
    }
    rc, lines, err = run_metta(cetta, work, factory_files, ["--lang", "he"])
    check_eq("fresh-constructor HE rc", (rc, err), (0, ""))
    check_eq("fresh-constructor HE results", lines[-1:], ["[(2 0)]"])

    rc, lines, err = run_metta(cetta, work, factory_files, ["--lang", "petta"])
    check_eq("fresh-constructor PeTTa rc", (rc, err), (0, ""))
    check_eq("fresh-constructor PeTTa results", lines[-1:], ["(2 0)"])


def main():
    if len(sys.argv) < 2:
        sys.exit("usage: test_space_theory_module_laws_v1.py <path-to-cetta>")
    cetta = Path(sys.argv[1]).resolve()
    if not cetta.exists():
        sys.exit(f"cetta binary not found: {cetta}")

    work = Path(tempfile.mkdtemp(prefix="cetta-module-laws-"))
    try:
        test_sharing(cetta, work)
        test_idempotence(cetta, work)
        test_protection(cetta, work)
        test_renaming(cetta, work)
        test_commuting(cetta, work)
        test_removal_and_cycles(cetta, work)
        test_equations_across_modules(cetta, work)
        test_import_vs_include_and_linked_petta(cetta, work)
        test_import_as_shared_state_and_fresh_constructor(cetta, work)
    finally:
        shutil.rmtree(work, ignore_errors=True)
    print("PASS: test_space_theory_module_laws_v1 (all 9 module laws across HE and PeTTa)")


if __name__ == "__main__":
    main()
