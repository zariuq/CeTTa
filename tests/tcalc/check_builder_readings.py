#!/usr/bin/env python3
"""Check finite module builders through the ordinary higher-order compiler."""

import argparse
import json
from pathlib import Path
import subprocess

from check_scoped_hypotheses import ask
from transform_program import ROOT, check_program, trees


# A default composition, a named page, an application, and an application
# with a client-supplied catalog. These need the core declaration grammar.
READINGS = {
    "weaken": ("module_values/BindingValues", '"BindingWeaken"'),
    "copy": ("module_values/BindingValues", '"BindingCopy"'),
    "reference": ("module_values/BindingValues", '"BindingReference"'),
    "arithmetic": ("module_values/RewriteBundles", '("Arithmetic" "Naturals")'),
    "composed": ("module_values/ComposedDerived", '""'),
    "ordered": ("ordered_module/OrderedRealizations", '("Ordered" "Naturals")'),
}


def compile_images(binary, work, host):
    driver = ['!(import! &self "lib/tcalc_gslt_transform.metta")', '!(import! &self fs)']
    for label, (page, selector) in READINGS.items():
        dest = work / f"{host}-{label}.tcalc"
        dest.unlink(missing_ok=True)
        driver.append(f'''!(println! (case (gslt:compile-transform "tests/{page}.module" {selector}
                                 (LCons "tests/module_values" LNil))
         (((Compiled $rules $frames $text)
           (let () (fs:write {json.dumps(str(dest))} $text) (+ $rules $frames)))
          ($issue $issue))))''')
    # A missing transport cannot authorize name capture. Rebuilding the
    # whole request must also preserve the caller's library.
    unresolved = ('(gslt:compile-transform "tests/module_values/BindingValues.module" '
                  '"BindingEscape" (LCons "tests/module_values" LNil))')
    driver.append(f"!(println! {unresolved})")
    result = subprocess.run([binary, "--lang", host, "--profile", "extended", "--no-results",
                             "-e", "\n".join(driver)], cwd=ROOT, text=True, capture_output=True,
                            timeout=180)
    assert result.returncode == 0 and not result.stderr, (host, result.stderr)
    lines = result.stdout.splitlines()
    assert len(lines) == len(READINGS) + 1 and lines[-1] == unresolved, (host, lines)
    images = {}
    for (label, (page, selector)), count in zip(READINGS.items(), lines[:-1], strict=True):
        assert count.isdecimal() and int(count) > 0, (label, count)
        text = (work / f"{host}-{label}.tcalc").read_text()
        check_program(text, page, selector, int(count))
        images[label] = text
    return images


def execute(runner, images):
    def results(label, sort, value):
        goal = f'(focus "{sort}" (env. {value}) (k. (@ (answer (@apply k unit)))))'
        return ask(runner, images[label], goal)

    # Read the binder labels from the result. A free name or accidental
    # capture by the inner binder fails regardless of the printer's names.
    term = '("Lam" (p. ("Ref" p)))'
    for label in ("weaken", "composed"):
        [[lam, [outer, [inner_lam, [inner, ref]]]]] = results(label, "Expr", term)
        assert lam == inner_lam == '"Lam"' and outer != inner and outer.endswith("."), (outer, inner)
        assert ref == ['"Ref"', outer[:-1]], ref
    [[lam, [name, pair]]] = results("copy", "Expr", term)
    assert name.endswith(".") and lam == '"Lam"'
    assert pair == ['"Pair"', ['"Ref"', name[:-1]], ['"Ref"', name[:-1]]], pair
    [[lam, [_, body]]] = results("reference", "Expr", term)
    assert lam == '"Lam"' and body == ['"Zero"']
    assert results("reference", "Expr", '("Lam" (p. ("Zero")))') == []
    for label in ("arithmetic", "composed"):
        answer = results(label, "Nat", '("NatAdd" ("NatZ") ("NatS" ("NatZ")))')
        assert answer == trees('("NatS" ("NatZ"))'), answer
    # Duplicate origins may agree on an answer. The additional nonlinear
    # law must also survive the imported and applied theory.
    assert sorted(results("ordered", "Nat", '("NatAdd" ("NatZ") ("NatZ"))')) == sorted(
        trees('("NatZ") ("NatS" ("NatZ"))'))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    cli.add_argument("runner", type=Path)
    cli.add_argument("work", type=Path)
    options = cli.parse_args()
    directory = options.work.resolve()
    directory.mkdir(exist_ok=True, parents=True)
    petta, he = [compile_images(options.binary.resolve(), directory, h) for h in ("petta", "he")]
    assert petta == he
    execute(options.runner.resolve(), petta)
    print("Both hosts agree on builder imports, application, weakening, copying and reference matching.")
