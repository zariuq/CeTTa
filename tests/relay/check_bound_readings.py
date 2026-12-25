"""Independent finite checks for examples/relay/bounds.metta.

Optional: --pgf Informath.pgf [--gf gf], --pyash DIR, --ilmentufa DIR.
Run from the CeTTa root. No external language tool is needed by Relay.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
import json
import subprocess

from conformance import Relay


DIGITS = "no pa re ci vo mu xa ze bi so".split()
START = """!(import-as! &self "examples/relay/bound_readings.metta" bounds)
!(import! &self langdef)
!(import! &self nat)
!(import! &self vectors (Cons Nil))
!(bind! &r (bounds:reader))
!(bind! &box (let* (($x (nat:term 7)) ($y (nat:term 9)))
    (quote (Cons Nat (succ zero) $x (Cons Nat zero $y (Nil Nat))))))
"""
END = "!(langdef:close-parser &r)"


def run(r, rows):
    # Reuse the compiled reader, bounding the size of each CLI argument.
    for i in range(0, len(rows), 80):
        part = rows[i:i+80]
        source = START + "".join(f"!{expr}\n" for expr, _ in part) + END
        r.check(source, *(want for _, want in part), "True", args=("--quiet",))


def read(text):
    return f"(bounds:read &r {json.dumps(text)})"


def preview(text):
    return f'(bounds:preview 20 {read(text)} "box" &box)'


def pyash(a, b, slot):
    for guard in (f"ob num {a} be tiny from num {b}",
                  f"ob num {b} be giant from num {a}",
                  f"from num {b} ob num {a} be tiny",
                  f"from num {a} ob num {b} be giant"):
        yield f"{guard} then ob name box at num {slot} be read to name blue do"


def examples(r):
    rows, commands, sentences = [], [], []
    for a, b in product(range(10), repeat=2):
        claim = f"(LessThan {a} {b})"
        direct = f"li {DIGITS[a]} mleca li {DIGITS[b]}"
        converse = f"li {DIGITS[b]} se mleca li {DIGITS[a]}"
        sentences.extend([direct, converse])
        for s in (f"{a} is less than {b}", f"{b} is greater than {a}", direct, converse):
            rows.append((read(s), claim))
        decision = f"(Proved {claim} vectors::end)" if a < b else f"(Refuted {claim} (Lam (idx 0)))"
        rows.append((f"(bounds:decide 20 {claim})", decision))
        rows.append((f"(bounds:say &r Lojban {claim})", json.dumps(direct)))
        slot = (a+b) % 2
        words = f"if {a} is less than {b} then read index {slot} of box into blue"
        request = f'(When {claim} (ReadAt "box" {slot} "blue"))'
        rows.append((read(words), request))
        rows.append((f"(bounds:say &r Pyash {read(words)})", json.dumps(next(pyash(a, b, slot)))))
        for s in pyash(a, b, slot):
            rows.append((f"(bounds:say &r English {read(s)})", json.dumps(words)))
            value = [7, 9][slot] if a < b else None
            commands.append([s, value])
            expected = f'(Propose "blue" {value})' if a < b else f"(Skipped {claim})"
            rows.append((preview(s), expected))
    run(r, rows)
    return commands, sentences


def controls(r):
    safe = next(pyash(1, 2, 1))
    unsafe = next(pyash(1, 2, 2))
    named = 'Adj2Prop Lt_Adj2 (TermExp (IdentTerm (StrIdent "1"))) (TermExp (NumberTerm 2))'
    macro = named.replace("IdentTerm (StrIdent", "MacroTerm (StringMacro")
    sensor = '(fn arg (if (== arg (Name "1")) (Number 3) arg))'
    rows = [
        (read(named), '(NeedsContext (Lt) (Name "1") (Number 2))'),
        (f"(bounds:under {sensor} {read(named)})", "(LessThan 3 2)"),
        (f"(bounds:under {sensor} {read(macro)})", '(NeedsContext (Lt) (Macro "1") (Number 2))'),
        (f"(bounds:under {sensor} (LessThan 1 2))", "(LessThan 1 2)"),
        (preview(unsafe), "(OutsideVector (LessThan 2 2))"),
        (preview(safe.replace("box", "bag")), '(NoVector "bag")'),
        (f'(bounds:say &r Pyash {read(safe)})', json.dumps(safe)),
        ("(bounds:say &r Pyash (LessThan 1 2))", "(NoReading Pyash)"),
        (f"(bounds:say &r Lojban {read(safe)})", "(NoReading Lojban)"),
        ("(bounds:say &r Lojban (LessThan 3 10))", "(NoReading Lojban)"),
        ("(bounds:decide 2 (LessThan 1 2))", "(Deferred (LessThan 1 2))"),
        ("(bounds:decide 20 (LessThan -1 2))", "(OutsideNat (LessThan -1 2))"),
        (f'(case (bounds:preview 20 {read(safe)} "box" (quote (Cons Nat (succ zero) zero (Nil Nat)))) '
         '(((Unchecked (Rejected $why $term)) Declined) ($else $else)))', "Declined"),
    ]
    for bad in ["li pa mleca li", "li pa te mleca li re", "1 is less than", safe[:-3]]:
        rows.append((read(bad), f"(NotRead {json.dumps(bad)})"))
    run(r, rows)

    r.check(START + """(: mystery (Opaque Nat (succ zero)))
!(bounds:preview 20 (When (LessThan 1 2) (ReadAt "box" 0 "blue"))
    "box" (quote (Cons Nat zero (Ref mystery) (Nil Nat))))
""" + END, "UnknownValue", "True", args=("--quiet",))


def informath(r, gf, pgf):
    # GF accepts spaces around the math delimiters. Two grammatical
    # forms, with each argument independently a numeral, name or macro.
    def terms(i):
        quoted = json.dumps(str(i))
        return [(f"(TermExp (NumberTerm {i}))", f"(Number {i})"),
                (f"(TermExp (IdentTerm (StrIdent {quoted})))", f"(Name {quoted})"),
                (f"(TermExp (MacroTerm (StringMacro {quoted})))", f"(Macro {quoted})")]

    commands, answers, rows = [], [], []
    for a, b in product(range(10), repeat=2):
        claim = f"(LessThan {a} {b})"
        for left, rel, right, word in [(a, "Lt", b, "less"), (b, "Gt", a, "greater")]:
            sentence = f"$ {left} $ is {word} than $ {right} $"
            commands.append(f'p -lang=InformathEng -cat=Prop "{sentence}"')
            readings = {}
            for (x, xv), (y, yv) in product(terms(left), terms(right)):
                both = "NumberTerm" in x and "NumberTerm" in y
                meaning = claim if both else f"(NeedsContext ({rel}) {xv} {yv})"
                readings[f"Adj2Prop {rel}_Adj2 {x} {y}"] = meaning
                readings[f"AdjProp (Adj2Adj {rel}_Adj2 {y}) {x}"] = meaning
            answers.append(readings)
        canonical = f"Adj2Prop Lt_Adj2 (TermExp (NumberTerm {a})) (TermExp (NumberTerm {b}))"
        rows.append((f"(bounds:say &r Informath {claim})", json.dumps(canonical)))
        commands.append(f"l -lang=InformathEng ({canonical})")
        answers.append(f"$ {a} $ is less than $ {b} $")
    output = subprocess.run([gf, "-run", str(pgf)], input="\n".join(commands) + "\n",
                            capture_output=True, text=True, timeout=90, check=True)
    total = 0
    for cmd, expected, group in zip(commands, answers, output.stdout.strip().split("\n\n"), strict=True):
        if isinstance(expected, str):
            if group != expected:
                raise AssertionError((cmd, group, expected))
        else:
            trees = group.splitlines()
            if Counter(trees) != Counter(expected.keys()):
                raise AssertionError((cmd, trees))
            rows.extend((read(t), expected[t]) for t in trees)
            total += len(trees)
    run(r, rows)
    print(f"Informath: {total} parses and 100 renderings matched")


def check_js(directory, rows, program):
    subprocess.run(["node", "--input-type=module", "-e", """
import fs from "node:fs";
import assert from "node:assert/strict";
const rows = JSON.parse(fs.readFileSync(0, "utf8"));
""" + program], input=json.dumps(rows), cwd=directory, text=True, timeout=90, check=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default="cetta")
    parser.add_argument("--pgf", type=Path)
    parser.add_argument("--gf", default="gf")
    parser.add_argument("--pyash", type=Path)
    parser.add_argument("--ilmentufa", type=Path)
    args = parser.parse_args()
    r = Relay(args.binary)
    controls(r)
    commands, sentences = examples(r)
    if args.pyash:
        check_js(args.pyash, commands, """
import {parse} from "./program/understand/index.mjs";
import {interpret} from "./program/bridge/index.mjs";
import {remember, forget} from "./program/remember/index.mjs";
for (const [command, value] of rows) {
    forget();
    await interpret(parse("exists su name box ob ve num 7 9 be vector ya"));
    await interpret(parse(command));
    const blue = remember("blue");
    if (value === null) assert.ok(blue == null, command);
    else assert.equal(blue.ob.num, value, command);
}
console.log("Pyash:", rows.length, "guarded reads matched");
""")
    if args.ilmentufa:
        check_js(args.ilmentufa, sentences, """
import camxes from "./camxes.js";
for (const text of rows) {
    const tree = camxes.parse(text);
    assert.equal(tree[0], "text", text);
    assert.equal(JSON.stringify(tree).includes('"SE_clause"'), text.includes(" se "), text);
}
console.log("camxes:", rows.length, "sentences parsed with expected SE marking");
""")
    if args.pgf:
        informath(r, args.gf, args.pgf)
    print("PASS: strict bounds, proof polarity, readings and guarded lookups")


if __name__ == "__main__":
    main()
