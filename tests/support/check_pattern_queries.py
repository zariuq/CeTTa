#!/usr/bin/env python3
"""Directional queries retain joint permissions, atoms and occurrence bags."""
import argparse
import os
from pathlib import Path
import re
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument("binary", type=Path)
args = parser.parse_args()
binary = str(args.binary.resolve())
checks = 0


def run(language, source, *, imported=True, profile="extended", reference=False,
        environment=None):
    env = dict(os.environ)
    env["CETTA_OPEN_EQUATIONS_REFERENCE"] = str(int(reference))
    env["CETTA_HE_SHARED_EXECUTION"] = str(int(not reference))
    env.update(environment or {})
    command = [binary, "--lang", language]
    if profile:
        command += ["--profile", profile]
    if imported:
        source = "!(import! &self pat)\n" + source
    return subprocess.run(command + ["-e", source], env=env, capture_output=True,
                          text=True, timeout=40)


def check(language, source, answers, **options):
    global checks
    result = run(language, source, **options)
    values = (["()" if language == "he" else "true"]
              if options.get("imported", True) else []) + answers
    expected = "".join(f"[{v}]\n" if language == "he" else v + "\n" for v in values)
    assert (result.returncode, result.stdout, result.stderr) == (0, expected, ""), (
        language, source, result.returncode, result.stdout, result.stderr, expected)
    checks += 1


def images(query, template):
    return f"(collapse (let (pat:hit $atoms $w) {query} (pat:apply $w {template})))"


for language in ("he", "petta"):
    for reference in (False, True):
        options = dict(reference=reference)
        atoms = "(edge $stored b)\n(edge a b)\n(edge a b)\n"
        check(language, atoms + "!" + images("(pat:query &self match% (edge a $y))", "$y"),
              ["(b b)"], **options)
        check(language, atoms + "!(collapse (match &self (edge a $y) $y))", ["(b b b)"], **options)
        for policy in ("%match", "unify"):
            check(language, atoms + "!" + images(f"(pat:query &self {policy} (edge a b))", "hit"),
                  ["(hit hit hit)"], **options)
        check(language, atoms + "!" + images("(pat:query &self variant (edge $q b))", "hit"),
              ["(hit)"], **options)
        check(language, "(p a) (p b) (q a) (q b)\n!" +
              images("(pat:query &self match% (, (p $x) (q $x)))", "$x"), ["(a b)"], **options)
        check(language, "(p a) (q b)\n!" +
              images("(pat:query &self match% (, (p $x) (q $x)))", "$x"), ["()"], **options)
        # A protected variable captured at an earlier leg never becomes flexible.
        for family in ("(, (p $x) (q $x))", "(, (q $x) (p $x))"):
            check(language, "(p $u) (q a)\n!" +
                  images(f"(pat:query &self match% {family})", "bad"), ["()"], **options)
        check(language, "(p $u) (q a)\n!" +
              images("(pat:query &self unify (, (p $x) (q $x)))", "$x"), ["(a)"], **options)
        # Repeated query variables constrain a global bijection across atoms.
        check(language, "(p $u) (q $v)\n!" +
              images("(pat:query &self variant (, (p $x) (q $x)))", "bad"), ["()"], **options)
        check(language, "(p $u) (q $v)\n!" +
              images("(pat:query &self variant (, (p $x) (q $y)))", "hit"), ["(hit)"], **options)
        check(language, "(p a) (p a) (q a) (q a) (q a)\n!" +
              images("(pat:query &self match% (, (p $x) (q $x)))", "$x"),
              ["(a a a a a a)"], **options)
        check(language, "!" + images("(pat:query &self match% (,))", "unit"), ["(unit)"], **options)
        check(language, "(f $u $u) (f $u $v)\n!" +
              images("(pat:query &self match% (f $x $x))", "hit"), ["(hit)"], **options)
        check(language, "(f $u $u) (f $u $v)\n!" +
              images("(pat:query &self %match (f a b))", "hit"), ["(hit)"], **options)
        check(language, "(= (danger) (trace! forbidden boom))\n(atom (danger))\n!" +
              images("(pat:query &self match% (atom $x))", "($x $x)"),
              ["(((danger) (danger)))"], **options)
        # The selected original and instantiated atoms are both usable.
        check(language, "(edge $stored b)\n!(collapse (let "
              "(pat:hit ((pat:atom $id $raw $view)) $w) (pat:query &self %match (edge a b)) "
              "(pat:apply $w $raw)))", ["((edge a b))"], **options)
        check(language, "(p a) (q a)\n(= (client $ignored) (let (pat:hit $atoms $w) "
              "(pat:query &self match% (, (p $x) (q $x))) (pat:apply $w (answer $x))))\n"
              "!(client first)\n!(client second)", ["(answer a)", "(answer a)"], **options)

        if language == 'petta':
            # Public call preparation owns the strict space operand. The
            # native ready-query child must not prepare that call again.
            prepared = run(language, '(edge a b)\n'
                '(= (query-space) (let $_ (println! SpaceOnce) &self))\n!'
                + images('(pat:query (query-space) match% (edge a $y))', '$y'), **options)
            assert (prepared.returncode, prepared.stdout, prepared.stderr) == \
                (0, 'SpaceOnce\ntrue\n(b)\n', ''), prepared
            checks += 1
            # Bypassing repeated internal preparation must not turn a native
            # fault into successful empty relational search.
            fault = run(language, '(edge a b)\n!(pat:query &self unknown (edge a b))', **options)
            assert fault.returncode == 2 and 'UnknownMatchingPolicy' in fault.stderr, fault
            checks += 1

    # PeTTa requires an import; HE additionally requires its extended profile.
    call = "(pat:query &self match% (p a))"
    # HE reads &self into the form even when its unknown head remains data;
    # PeTTa keeps the named-space symbol.
    inert = call.replace("&self", "ModuleSpace(GroundingSpace-top)") if language == "he" else call
    for reference in (False, True):
        check(language, "!" + call, [inert], imported=False, reference=reference)
        if language == "he":
            check(language, "!" + call, [inert], profile="he", reference=reference)
        else:
            check(language, "(p a)\n!" + images(call, "ready"), ["(ready)"],
                  profile=None, reference=reference)
        late = ("(p a)\n(= (late-query) " + call + ")\n!(late-query)\n"
                "!(import! &self pat)\n!" + images("(late-query)", "ready") +
                ("\n!" + images("(let $code (late-query) (eval $code))", "ready")
                 if language == "petta" else "") +
                "\n(= (fresh-query) " + call + ")\n!" + images("(fresh-query)", "ready"))
        # PeTTa keeps the authored occurrence's translation-time Data role.
        # Explicit eval and a definition written after import see the new
        # native operation; HE interprets the original equation live too.
        retained = "(ready)" if language == "he" else "()"
        check(language, late,
              [inert, "()" if language == "he" else "true", retained,
               *(["(ready)"] if language == "petta" else []), "(ready)"],
              imported=False, reference=reference)
    if language == 'petta':
        check(language, '(p a)\n!(collapse (pat:match% &self (p $x) (found $x)))',
              ['((found a))'], profile=None)

    # Equal atoms remain distinguishable occurrences, stable within this read.
    result = run(language, "(atom a) (atom a)\n!(pat:query &self match% (atom a))")
    assert result.returncode == 0 and not result.stderr, result
    ids = re.findall(r"\(pat:occurrence (\d+) (\d+) (\d+)\)", result.stdout)
    assert len(ids) == 2 and ids[0][:2] == ids[1][:2] and ids[0][2] != ids[1][2], ids
    checks += 1

print(f"PASS: {checks} directional query, witness, scope and occurrence controls")
