#!/usr/bin/env python3
"""Capability-based head sealing tests across HE and PeTTa.

Verifies that:
  1. Sealing a head symbol via `seal:seal-head` returns an opaque write facet
     from `lib/seal` and rejects ordinary writes (`add-atom`, `remove-atom`,
     top-level definitions, and `=e` equations naming the sealed head) with
     `(SealFault ...)`.
  2. An importer attempting to extend a sealed head inherited from a module
     gets `(SealFault ...)`, while unrelated unsealed heads remain writable.
  3. A holder of the write facet extends and removes definitions on the sealed
     head via `seal:head-add` / `seal:head-remove`.
  4. Attenuating the write facet (`seal:attenuate $w none`) drops write
     authority (`(SealFault missing-right)`), and a facet of another brand
     faults (`(SealFault wrong-facet)`).
  5. An import into a sealed importer that would show it atoms on a sealed
     head is refused as their write would be, linked or copied, under the
     module's names or a prefix's; unsealed heads import.
  6. Under a prefix, the module instance's seal holds on the name the prefix
     gives its head: the importer's extension faults, the facet's holder
     extends it.
  7. A refusal's error term names the space as the program does, by the
     token bound to it, never by an address.
  8. A transaction, which may write a copy of the space, is refused what the
     space refuses, and a seal it makes holds once it commits.
  9. A refused write answers its error on every way the program can reach it,
     under `eval` and in the value of a `chain` too, and changes nothing.
 10. Writes of several atoms, transfers between spaces and what an ordered
     space takes in or gives out meet the seal as `add-atom` and
     `remove-atom` do; one sealed atom refuses the whole write.
"""

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def run_case(cetta: Path, work_dir: Path, files: dict, flags: list,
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


def strip_brackets(line: str, is_he: bool) -> str:
    if is_he and line.startswith("[") and line.endswith("]"):
        return line[1:-1]
    return line


def test_importer_refused_and_holder_allowed(cetta: Path, work: Path,
                                             label: str, flags: list, is_he: bool):
    sealed_mod = (
        "!(import! &self seal)\n"
        "(= (secret 1) initial)\n"
        "!(let $w (seal:seal-head &self secret secret-brand)\n"
        "   (bind! &secret-writer (new-state $w)))\n"
        "(= (secret-writer) (get-state &secret-writer))\n"
    )

    # Program 1: Importer attempts unauthorized extensions via add-atom,
    # equation aliasing, attenuated facet, and wrong-brand facet.
    # Unrelated unsealed head `open-fn` continues accepting ordinary writes.
    if is_he:
        unauth_main = (
            "!(import! &self sealed_api)\n"
            "!(import! &self seal)\n"
            "!(seal:head-sealed? &self secret)\n"
            "!(seal:head-sealed? &self open-fn)\n"
            "!(case (add-atom &self (= (secret 2) hijacked))\n"
            "   (((Error $c (SealFault $why)) (add-fault $why)) ($r (add-ok $r))))\n"
            "!(case (add-atom &self (=e secret evil-alias))\n"
            "   (((Error $c (SealFault $why)) (eq-fault $why)) ($r (eq-ok $r))))\n"
            "!(let $ro (seal:attenuate (secret-writer) none)\n"
            "   (case (seal:try-head-add $ro &self (= (secret 2) atten))\n"
            "     (((Error $c (SealFault $why)) (atten-fault $why)) ($r (atten-ok $r)))))\n"
            "!(let (seal:facets $other-s $other-u) (seal:new other-brand)\n"
            "   (case (seal:try-head-add $other-s &self (= (secret 2) wrong))\n"
            "     (((Error $c (SealFault $why)) (wrong-fault $why)) ($r (wrong-ok $r)))))\n"
            "!(let $_ (add-atom &self (= (open-fn 1) open-ok))\n"
            "   (open-fn 1))\n"
            "!(secret 1)\n"
            "!(secret 2)\n"
        )
    else:
        unauth_main = (
            "!(import! &self sealed_api)\n"
            "!(import! &self seal)\n"
            "!(seal:head-sealed? &self secret)\n"
            "!(seal:head-sealed? &self open-fn)\n"
            "!(case (catch (add-atom &self (= (secret 2) hijacked)))\n"
            "   (((Error $c (SealFault $why)) (add-fault $why)) ($r (add-ok $r))))\n"
            "!(case (catch (add-atom &self (=e secret evil-alias)))\n"
            "   (((Error $c (SealFault $why)) (eq-fault $why)) ($r (eq-ok $r))))\n"
            "!(let $ro (seal:attenuate (secret-writer) none)\n"
            "   (case (seal:try-head-add $ro &self (= (secret 2) atten))\n"
            "     (((Error $c (SealFault $why)) (atten-fault $why)) ($r (atten-ok $r)))))\n"
            "!(let (seal:facets $other-s $other-u) (seal:new other-brand)\n"
            "   (case (seal:try-head-add $other-s &self (= (secret 2) wrong))\n"
            "     (((Error $c (SealFault $why)) (wrong-fault $why)) ($r (wrong-ok $r)))))\n"
            "!(let $_ (add-atom &self (= (open-fn 1) open-ok))\n"
            "   (open-fn 1))\n"
            "!(secret 1)\n"
            "!(collapse (secret 2))\n"
        )

    rc, lines, err = run_case(
        cetta, work, {"sealed_api.metta": sealed_mod, "main.metta": unauth_main}, flags
    )
    check_eq(f"{label} unauth rc", (rc, err), (0, ""))
    tail = [strip_brackets(ln, is_he) for ln in lines[-9:]]
    check_eq(
        f"{label} unauth results",
        tail,
        [
            "True" if is_he else "true",
            "False" if is_he else "false",
            "(add-fault head-sealed)",
            "(eq-fault head-sealed)",
            "(atten-fault missing-right)",
            "(wrong-fault wrong-facet)",
            "open-ok",
            "initial",
            "(secret 2)" if is_he else "()",
        ],
    )

    # Program 2: Top-level static definition in importer attempting to extend
    # a sealed head is refused with SealFault.
    top_level_hijack = (
        "!(import! &self sealed_api)\n"
        "(= (secret 2) hijacked)\n"
        "!(secret 2)\n"
    )
    rc2, lines2, err2 = run_case(
        cetta, work, {"sealed_api.metta": sealed_mod, "main.metta": top_level_hijack}, flags
    )
    combined = "\n".join(lines2) + "\n" + err2
    assert rc2 != 0 or "SealFault" in combined, (
        f"{label} top-level hijack should refuse with SealFault, got rc={rc2}, out={lines2}, err={err2}"
    )
    assert "hijacked" not in lines2 and "[hijacked]" not in lines2, (
        f"{label} top-level hijack evaluated: {lines2}"
    )

    # Program 3: Holder of the write facet extends the sealed head and removes
    # its added definition through the facet.
    holder_main = (
        "!(import! &self sealed_api)\n"
        "!(import! &self seal)\n"
        "!(let $w (secret-writer)\n"
        "   (let $_ (seal:head-add $w &self (= (secret 2) authorized))\n"
        "     ((secret 1) (secret 2))))\n"
        "!(let $w (secret-writer)\n"
        "   (let $_ (seal:head-remove $w &self (= (secret 2) authorized))\n"
        "     (collapse (secret 2))))\n"
    )
    rc3, lines3, err3 = run_case(
        cetta, work, {"sealed_api.metta": sealed_mod, "main.metta": holder_main}, flags
    )
    check_eq(f"{label} holder rc", (rc3, err3), (0, ""))
    tail3 = [strip_brackets(ln, is_he) for ln in lines3[-2:]]
    check_eq(
        f"{label} holder results",
        tail3,
        [
            "(initial authorized)",
            "((secret 2))" if is_he else "()",
        ],
    )


def test_import_into_sealed_importer(cetta: Path, work: Path, label: str,
                                     flags: list, is_he: bool):
    """An import that would show a sealed importer atoms on its sealed heads
    is refused as a write of them would be, however the import shows them:
    linked (HE, PeTTa with linked imports, import-as!) or copied (PeTTa,
    also from an instance import-as! loaded).  Unsealed heads import."""
    files = {
        "opener.metta": (
            "(= (secret 2) from-module)\n"
            "(= (open-fn 1) open-from-module)\n"
        ),
        "harmless.metta": "(= (open-fn 2) harmless)\n",
    }
    catch = (lambda call: call) if is_he else (lambda call: f"(catch {call})")

    def guarded(call: str, tag: str) -> str:
        return (f"!(case {catch(call)}\n"
                f"   (((Error $c (SealFault $why)) ({tag}-fault $why)) ($r ({tag}-ok))))\n")

    main = (
        "!(import! &self seal)\n"
        "(= (secret 1) initial)\n"
        "!(let $w (seal:seal-head &self secret secret-brand)\n"
        "   (bind! &secret-writer (new-state $w)))\n"
        "!(let $w (seal:seal-head &self q:secret q-brand)\n"
        "   (bind! &q-writer (new-state $w)))\n"
        + guarded("(import! &self opener)", "import")
        + "!(collapse (secret 2))\n"
        + "!(collapse (open-fn 1))\n"
        + guarded("(import! &self harmless)", "harmless")
        + "!(open-fn 2)\n"
        + guarded("(import-as! &self opener o)", "renamed")
        + "!(o:secret 2)\n"
        + guarded("(import-as! &self opener q)", "sealed-name")
        + "!(collapse (q:secret 2))\n"
        + guarded("(import! &self opener)", "again")
        + "!(collapse (secret 2))\n"
    )
    rc, lines, err = run_case(cetta, work, {**files, "main.metta": main}, flags)
    check_eq(f"{label} sealed import rc", (rc, err), (0, ""))
    tail = [strip_brackets(ln, is_he) for ln in lines[-11:]]
    check_eq(
        f"{label} sealed import results",
        tail,
        [
            "(import-fault head-sealed)",
            "((secret 2))" if is_he else "()",
            "((open-fn 1))",
            "(harmless-ok)",
            "harmless",
            "(renamed-ok)",
            "from-module",
            "(sealed-name-fault head-sealed)",
            "((q:secret 2))",
            "(again-fault head-sealed)",
            "((secret 2))" if is_he else "()",
        ],
    )


def test_sealed_module_under_prefix(cetta: Path, work: Path, label: str,
                                    flags: list, is_he: bool):
    """A prefix names the module's one instance, so the instance's seal on a
    head seals the name the prefix gives it.  The importer may not spell that
    name, so its extension is refused, whatever its authority; the facet's
    holder extends the head through the name, in the instance."""
    sealed_mod = (
        "!(import! &self seal)\n"
        "(= (secret 1) initial)\n"
        "(= (home) &self)\n"
        "!(let $w (seal:seal-head &self secret secret-brand)\n"
        "   (bind! &secret-writer (new-state $w)))\n"
        "(= (secret-writer) (get-state &secret-writer))\n"
    )
    def attempt(call):
        return call if is_he else f"(catch {call})"
    refusals = (
        "(((Error (permission_error modify static_procedure $pi) $ctx)"
        " (add-refused $pi))"
        " ((Error $c (SealFault $why)) (add-fault $why)) ($r (add-ok $r)))"
    )
    main = (
        "!(import-as! &self sealed_api t)\n"
        "!(import! &self seal)\n"
        "!(seal:head-sealed? &self t:secret)\n"
        f"!(case {attempt('(add-atom &self (= (t:secret 2) hijacked))')}\n"
        f"   {refusals})\n"
        "!(let $w (t:secret-writer)\n"
        f"   (case {attempt('(seal:head-add $w &self (= (t:secret 3) mine))')}\n"
        f"     {refusals}))\n"
        "!(let $w (t:secret-writer)\n"
        "   (let $_ (seal:head-add $w (t:home) (= (t:secret 2) authorized))\n"
        "     (t:secret 2)))\n"
        "!(t:secret 1)\n"
    )
    rc, lines, err = run_case(
        cetta, work, {"sealed_api.metta": sealed_mod, "main.metta": main}, flags
    )
    check_eq(f"{label} sealed prefix rc", (rc, err), (0, ""))
    tail = [strip_brackets(ln, is_he) for ln in lines[-5:]]
    check_eq(
        f"{label} sealed prefix results",
        tail,
        [
            "True" if is_he else "true",
            "(add-refused (/ t:secret 1))",
            "(add-refused (/ t:secret 1))",
            "authorized",
            "initial",
        ],
    )


def test_transactions_keep_seals(cetta: Path, work: Path, label: str,
                                 flags: list, is_he: bool):
    """A transaction may write the space through a copy of its own.  A seal
    holds there as in the space: only the facet's holder writes the sealed
    head, and a seal made inside a transaction holds once it commits."""
    catch = (lambda call: call) if is_he else (lambda call: f"(catch {call})")

    def guarded(call: str, tag: str) -> str:
        return (f"!(case {catch(f'(transaction {call})')}\n"
                f"   (((Error $c (SealFault $why)) ({tag}-fault $why)) ($r ({tag}-ok))))\n")

    main = (
        "!(import! &self seal)\n"
        "(= (secret 1) initial)\n"
        "(= (open-fn 1) open)\n"
        "!(let $w (seal:seal-head &self secret secret-brand)\n"
        "   (bind! &secret-writer (new-state $w)))\n"
        + guarded("(add-atom &self (= (secret 2) hijacked))", "add")
        + "!(collapse (secret 2))\n"
        + guarded("(remove-atom &self (= (secret 1) initial))", "remove")
        + "!(secret 1)\n"
        + guarded("(add-atom &self (= (open-fn 2) open-too))", "open")
        + "!(open-fn 2)\n"
        + guarded("(seal:head-add (get-state &secret-writer) &self"
                  " (= (secret 2) authorized))", "holder")
        + "!(secret 2)\n"
        + guarded("(let $w (seal:seal-head &self open-fn open-brand) sealed)", "seal")
        + guarded("(add-atom &self (= (open-fn 3) late))", "late")
        + "!(seal:head-sealed? &self open-fn)\n"
    )
    for threads in ("1", "4"):
        rc, lines, err = run_case(
            cetta, work, {"main.metta": main}, [*flags, "--num-threads", threads])
        check_eq(f"{label} transactions rc on {threads}", (rc, err), (0, ""))
        tail = [strip_brackets(ln, is_he) for ln in lines[-11:]]
        check_eq(
            f"{label} transactions on {threads}",
            tail,
            [
                "(add-fault head-sealed)",
                "((secret 2))" if is_he else "()",
                "(remove-fault head-sealed)",
                "initial",
                "(open-ok)",
                "open-too",
                "(holder-ok)",
                "authorized",
                "(seal-ok)",
                "(late-fault head-sealed)",
                "True" if is_he else "true",
            ],
        )


def test_refusal_terms_name_spaces(cetta: Path, work: Path, label: str,
                                   flags: list, is_he: bool):
    def attempt(call):
        return call if is_he else f"(catch {call})"
    # HE runs an expression it returns, so its branch keeps the call quoted.
    call = "(quote $c)" if is_he else "$c"
    main = (
        "!(import! &self seal)\n"
        "!(bind! &sealed (new-space))\n"
        "!(add-atom &sealed (= (secret 1) initial))\n"
        "!(let $w (seal:seal-head &sealed secret secret-brand)\n"
        "   (bind! &w (new-state $w)))\n"
        f"!(case {attempt('(add-atom &sealed (= (secret 2) hijacked))')}\n"
        f"   (((Error $c $why) (refused {call} $why)) ($r (ok $r))))\n"
        f"!(case {attempt('(remove-atom &sealed (= (secret 1) initial))')}\n"
        f"   (((Error $c $why) (refused {call} $why)) ($r (ok $r))))\n"
        "!(let $ro (seal:attenuate (get-state &w) none)\n"
        "   (case (seal:try-head-add $ro &sealed (= (secret 2) atten))\n"
        "     (((Error ($f $facet $s $atom) $why) (refused $f $s $why)) ($r (ok $r)))))\n"
    )
    rc, lines, err = run_case(cetta, work, {"main.metta": main}, flags)
    check_eq(f"{label} refusal terms rc", (rc, err), (0, ""))
    tail = [strip_brackets(ln, is_he) for ln in lines[-3:]]
    check_eq(
        f"{label} refusal terms",
        tail,
        [
            "(refused (quote (add-atom &sealed (= (secret 2) hijacked))) (SealFault head-sealed))"
            if is_he else
            "(refused (add-atom &sealed (= (secret 2) hijacked)) (SealFault head-sealed))",
            "(refused (quote (remove-atom &sealed (= (secret 1) initial))) (SealFault head-sealed))"
            if is_he else
            "(refused (remove-atom &sealed (= (secret 1) initial)) (SealFault head-sealed))",
            # The library function's call, by the name the program wrote.
            "(refused seal:try-head-add &sealed (SealFault missing-right))",
        ],
    )


def test_transaction_respects_seals(cetta: Path, work: Path, label: str,
                                    flags: list):
    program = (
        "!(import! &self seal)\n"
        "(= (secret 1) initial)\n"
        "!(let $w (seal:seal-head &self secret secret-brand)\n"
        "   (bind! &secret-writer (new-state $w)))\n"
        "!(transaction (seal:head-sealed? &self secret))\n"
        "!(case (catch (transaction (add-atom &self (= (secret 2) hijacked))))\n"
        "   (((Error $c (SealFault $why)) (add-fault $why)) ($r (add-ok $r))))\n"
        "!(case (catch (transaction (remove-atom &self (= (secret 1) initial))))\n"
        "   (((Error $c (SealFault $why)) (remove-fault $why)) ($r (remove-ok $r))))\n"
        "!(let $_ (transaction (add-atom &self (= (open-fn 1) open-ok)))\n"
        "   (open-fn 1))\n"
        "!(collapse (secret 1))\n"
        "!(collapse (secret 2))\n"
    )
    rc, lines, err = run_case(cetta, work, {"main.metta": program}, flags)
    check_eq(f"{label} transaction rc", (rc, err), (0, ""))
    check_eq(
        f"{label} transaction results",
        lines[-6:],
        [
            "true",
            "(add-fault head-sealed)",
            "(remove-fault head-sealed)",
            "open-ok",
            "(initial)",
            "()",
        ],
    )


def test_refused_write_answers_error(cetta: Path, work: Path, label: str,
                                     flags: list, is_he: bool):
    writes = {
        "add": "(add-atom &self (rate 2))",
        "add-eval": "(eval (add-atom &self (rate 3)))",
        "add-chain": "(chain (eval (add-atom &self (rate 4))) $v (Chain $v))",
        "add-let": "(let $x (rate 5) (add-atom &self $x))",
        "remove": "(remove-atom &self (rate 1))",
        "remove-eval": "(eval (remove-atom &self (rate 1)))",
        "remove-chain": "(chain (eval (remove-atom &self (rate 1))) $v (Chain $v))",
    }
    program = (
        "!(import! &self seal)\n"
        "!(add-atom &self (rate 1))\n"
        "!(seal:seal-head &self rate mine)\n"
    )
    for name, write in writes.items():
        tried = write if is_he else f"(catch {write})"
        program += (f"!(case {tried} (((Error $c (SealFault $why)) ({name} $why))"
                    f" ($r ({name} answered $r))))\n")
    program += "!(collapse (match &self (rate $x) $x))\n"
    rc, lines, err = run_case(cetta, work, {"main.metta": program}, flags)
    check_eq(f"{label} refused write rc", (rc, err), (0, ""))
    check_eq(
        f"{label} refused write results",
        [strip_brackets(ln, is_he) for ln in lines[-len(writes) - 1:]],
        [f"({name} head-sealed)" for name in writes] + ["(1)"],
    )


def test_every_write_meets_the_seal(cetta: Path, work: Path, label: str,
                                    flags: list, is_he: bool):
    writes = {
        "written": "(add-atoms &self ((other 3) (rate 2)))",
        "equation": "(add-atoms &self ((other 3) (= (rate $x) $x)))",
        "declaration": "(add-atoms &self ((other 3) (: rate Number)))",
        "collected": "(add-atoms &self (collapse (get-atoms &from)))",
        "held": "(let $held (collapse (get-atoms &from)) (add-atoms &self $held))",
        "mapped": "(let $made (map-atom (2 3) $x (rate $x)) (add-atoms &self $made))",
        "next": "(space:queue:pop &line)",
        "rest": "(space:queue:truncate &line 0)",
    }
    if is_he:
        writes["reduct"] = "(add-reduct &self (rate 2))"
        writes["push"] = "(space-push &line (rate 2))"
    program = (
        "!(import! &self seal)\n"
        "!(bind! &from (new-space))\n"
        "!(add-atom &from (other 3))\n"
        "!(add-atom &from (rate 2))\n"
        "!(bind! &line (new-space queue))\n"
        "!(add-atom &line (rate 1))\n"
        "!(add-atom &line (other 4))\n"
        "!(add-atom &self (rate 1))\n"
        "!(seal:seal-head &self rate mine)\n"
        "!(seal:seal-head &line rate mine)\n"
    )
    for name, write in writes.items():
        tried = write if is_he else f"(catch {write})"
        program += (f"!(case {tried} (((Error $c (SealFault $why)) ({name} $why))"
                    f" ($r ({name} answered $r))))\n")
    program += (
        "!(state (collapse (match &self (rate $x) $x))"
        " (collapse (match &self (other $x) $x)) (collapse (get-atoms &line)))\n"
        "!(let $done (add-atoms &self ((other 3) (more 5)))"
        " (let $cut (space:queue:truncate &line 1)"
        " (state (collapse (match &self (other $x) $x))"
        " (collapse (match &self (more $x) $x)) (collapse (get-atoms &line)))))\n"
    )
    rc, lines, err = run_case(cetta, work, {"main.metta": program}, flags)
    check_eq(f"{label} every write rc", (rc, err), (0, ""))
    check_eq(
        f"{label} every write results",
        [strip_brackets(ln, is_he) for ln in lines[-len(writes) - 2:]],
        [f"({name} head-sealed)" for name in writes]
        + ["(state (1) () ((rate 1) (other 4)))",
           "(state (3) (5) ((rate 1)))"],
    )


def main() -> int:
    if len(sys.argv) < 2:
        sys.exit("usage: test_space_head_sealing_v1.py <path-to-cetta>")
    cetta = Path(sys.argv[1]).resolve()
    work = Path(tempfile.mkdtemp(prefix="cetta-head-sealing-"))
    try:
        test_importer_refused_and_holder_allowed(
            cetta, work, "HE", ["--lang", "he"], is_he=True
        )
        test_importer_refused_and_holder_allowed(
            cetta, work, "PeTTa-default", ["--lang", "petta"], is_he=False
        )
        test_importer_refused_and_holder_allowed(
            cetta, work, "PeTTa-linked", ["--lang", "petta", "--petta-linked-import"], is_he=False
        )
        test_import_into_sealed_importer(
            cetta, work, "HE", ["--lang", "he", "--profile", "extended"], is_he=True
        )
        test_import_into_sealed_importer(
            cetta, work, "PeTTa-default", ["--lang", "petta"], is_he=False
        )
        test_import_into_sealed_importer(
            cetta, work, "PeTTa-linked", ["--lang", "petta", "--petta-linked-import"], is_he=False
        )
        test_sealed_module_under_prefix(
            cetta, work, "PeTTa-default", ["--lang", "petta"], is_he=False
        )
        test_sealed_module_under_prefix(
            cetta, work, "PeTTa-linked", ["--lang", "petta", "--petta-linked-import"], is_he=False
        )
        test_transactions_keep_seals(
            cetta, work, "HE", ["--lang", "he", "--profile", "extended"], is_he=True
        )
        test_transactions_keep_seals(
            cetta, work, "PeTTa", ["--lang", "petta"], is_he=False
        )
        test_refusal_terms_name_spaces(
            cetta, work, "HE", ["--lang", "he"], is_he=True
        )
        test_refusal_terms_name_spaces(
            cetta, work, "PeTTa-default", ["--lang", "petta"], is_he=False
        )
        test_transaction_respects_seals(
            cetta, work, "PeTTa-default", ["--lang", "petta"]
        )
        test_refused_write_answers_error(
            cetta, work, "HE", ["--lang", "he"], is_he=True
        )
        test_refused_write_answers_error(
            cetta, work, "PeTTa-default", ["--lang", "petta"], is_he=False
        )
        test_every_write_meets_the_seal(
            cetta, work, "HE", ["--lang", "he", "--profile", "extended"], is_he=True
        )
        test_every_write_meets_the_seal(
            cetta, work, "PeTTa", ["--lang", "petta", "--profile", "extended"], is_he=False
        )
    finally:
        shutil.rmtree(work, ignore_errors=True)
    print("PASS: test_space_head_sealing_v1 (HE + PeTTa default & linked: importer SealFault, holder write/remove, attenuation, brand isolation, imports into a sealed importer, a sealed head under a prefix, refusal terms that name their space, transactions, refused writes under eval and chain, writes of several atoms, transfers and ordered spaces)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
