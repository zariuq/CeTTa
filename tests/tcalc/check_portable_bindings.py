#!/usr/bin/env python3
"""Replay explicit occurrence arguments on both sides and inside a premise."""

import argparse
import json
from pathlib import Path
import subprocess

from check_scoped_hypotheses import ask
from transform_program import ROOT, check_program, trees


T = '(TBase "T")'


def spine(*items):
    result = "LNil"
    for item in reversed(items):
        result = f"(LCons {item} {result})"
    return result


def operator(label, *fields):
    slots = spine(*(f'(TermSimple "a{i}" {T})' if field == T else
                    f'(TermAbstraction (BSome "q") "body" (TArrow {T} {T}))'
                    for i, field in enumerate(fields)))
    return f'(GrammarRuleV2 "{label}" "T" {slots} LNil EvalNone AlgebraNone)'


def app(name, *args):
    return f'(PApp "{name}" {spine(*args)})'


def binding(body):
    return app('Bind', f'(PLam BNone {body})')


def step(name, params, guards, lhs, rhs, spec="RuleBindingNone"):
    context = spine(*(f'(TypeBinding "{v}" {T})' for v in params))
    return f'(ScopedRewriteRuleV1 "{name}" {context} {spine(*guards)} {lhs} {rhs} {spec})'


def occurrence(side, path, *indices):
    args = spine(*(f'(Var {x})' for x in indices))
    return f'(RuleOccurrence "f" {side} {spine(*path)} {args})'


def dependency(*addresses):
    deps = spine(f'(RuleDependency "f" {spine(T, T)})')
    return f'(RuleBindingSome (RuleBindingSpec {deps} {spine(*addresses)}))'


def document(*steps):
    terms = spine(operator("A"), operator("B"), operator("Bind", "binder"),
                  operator("Pair", T, T), operator("Probe", T))
    types = spine('(TypeDecl "T" CarrierAst)')
    return f'(module:document (LanguageDefV2 "Probe" {types} {terms} LNil {spine(*steps)}))'


def pages():
    f, x, y = '(FVar "f")', '(FVar "x")', '(FVar "y")'
    first = step("First", "xy", [], app("Pair", x, y), x)
    probe = app("Probe", binding(binding(f)))
    lhs = occurrence("RuleLeft", [0] * 5, 1, 0)
    guard = f'(ScopedStep {spine(T, T)} {T} {f} (Var 0))'
    site = "(RulePremise 0 0 0)"
    for name, pos, args in [("Flipped", site, (0, 1)), ("Plain", site, (1, 0)),
                            ("BadPort", "(RulePremise 0 1 0)", (0, 1)),
                            ("BadIndex", site, (1, 3))]:
        mapped = dependency(lhs, occurrence(pos, [], *args))
        yield name, document(first, step("Check", "f", [guard], probe, app("B"), mapped))
    swapped = dependency(lhs, occurrence("RuleRight", [0] * 4, 0, 1))
    yield "Swapped", document(step("Flip", "f", [], probe, binding(binding(f)), swapped))


def compile_pages(host, work, binary):
    requests = ['!(import! &self "lib/tcalc_gslt_transform.metta")', '!(import! &self fs)']
    for name, data in pages():
        source, image = work / f"{name}.module", work / f"{name}-{host}.tcalc"
        source.write_text(data)
        image.unlink(missing_ok=True)
        requests.append(f'''!(println! (case (gslt:compile-transform {json.dumps(str(source))} "" LNil)
          (((Compiled $rules $n $text) (let () (fs:write {json.dumps(str(image))} $text) (+ $rules $n)))
           ((gslt:invalid $reason $_) $reason) ($other $other))))''')
    run = subprocess.run([binary, "--lang", host, "--profile", "extended", "--no-results",
                          "-e", "\n".join(requests)], cwd=ROOT, timeout=120, text=True, capture_output=True)
    assert run.returncode == 0 and not run.stderr, (host, run.stderr)
    results = {}
    diagnostics = {"BadPort": "the occurrence does not name a variable at that premise position",
                   "BadIndex": "a premise binder argument has the wrong sort"}
    for (name, _), reply in zip(pages(), run.stdout.splitlines(), strict=True):
        image = work / f"{name}-{host}.tcalc"
        if name in diagnostics:
            assert not image.exists() and reply.strip('"') == diagnostics[name], (host, name, reply)
        else:
            assert reply.isdecimal(), (host, name, reply)
            results[name] = image.read_text()
            check_program(results[name], "Probe", name, int(reply))
    return results


def verify(programs, runner):
    for pair, succeeds in [('a b', 'Flipped'), ('b a', 'Plain'), ('("A") b', None)]:
        term = f'("Probe" ("Bind" (a. ("Bind" (b. ("Pair" {pair}))))))'
        focus = f'(focus "T" (e. {term}) (k. (@ (answer (@apply k unit)))))'
        for name in ("Flipped", "Plain"):
            assert ask(runner, programs[name], focus) == (trees('("B")') if succeeds == name else []), (name, pair)
        [[op, [u, [inner, [v, body]]]]] = ask(runner, programs["Swapped"], focus)
        assert op == inner == '"Bind"' and u.endswith(".") and v.endswith(".") and u != v
        expected = {'a': v[:-1], 'b': u[:-1]}
        assert body == ['"Pair"', *[expected.get(x, x) if isinstance(x, str) else x
                                   for x in trees(f'({pair})')[0]]], (body, u, v, pair)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    cli.add_argument("runner", type=Path)
    cli.add_argument("work", type=Path)
    args = cli.parse_args()
    directory = args.work.resolve()
    directory.mkdir(exist_ok=True, parents=True)
    petta, he = [compile_pages(h, directory, args.binary.resolve()) for h in ("petta", "he")]
    assert petta == he
    verify(petta, args.runner.resolve())
    print("Explicit premise and result permutations, malformed addresses and wrong sorts checked.")
