#!/usr/bin/env python3
"""Replay Relay's emitted goal/proof data with the Lean reader.

Only read the fixed proof alphabet: constructors, quoted names and
natural indices. The reader does not evaluate any submitted source.
"""
import argparse
import copy
from collections import Counter
import json
from pathlib import Path
import re
import subprocess

from check_lean_beta import execute, ROOT


def decode(text):
    tokens = re.findall(r'"[^"\\]*"|[()]|\w+|\S', text)
    stack = [[]]
    for token in tokens:
        if token == "(":
            stack.append([])
        elif token == ")":
            head, *rest = stack.pop()
            stack[-1].append([head[0], *rest])
        elif token.startswith('"'):
            stack[-1].append(json.loads(token))
        elif token.isdigit():
            stack[-1].append(int(token))
        elif token.isalnum():
            stack[-1].append([token])
        else:
            raise ValueError(token)
    [[item]] = stack
    return item


def cases():
    for k in range(5):
        body = "(succ " * k + "x" + ")" * k
        f = f"(fn x Nat {body})"
        for i in range(4):
            value = "(succ " * i + "zero" + ")" * i
            result = "(succ " * (k+i) + "zero" + ")" * (k+i)
            direct = f"(App {f} {value})"
            staged = f"(Unquote (CodeApp (quote {f}) (quote {value})))"
            left = f"(Fst (Pair {direct} zero))"
            right = f"(Snd (Pair zero {staged}))"
            yield staged, "Nat"
            yield f"(Refl {result})", f"(Id Nat {left} {right})"
            yield f"(Unquote (quote {left}))", "Nat"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    opening = """!(import-as! &self inference il)
        !(import-as! &self receipts proof)
        !(bind! &rules (proof:admit))
        """
    decl = execute(binary, opening + "!(inference:source &rules)")[-1]
    batch, expected = [], []
    for term, ty in cases():
        program = opening + f"""
        !(bind! &claim (quote {term}))
        !(bind! &type (quote {ty}))
        !(bind! &a (proof:request &claim &type))
        !(proof:replay &rules &claim &type &a)
        !(let (Article $x $t $p) &a
            (Packet (il:term (quote (Has $x $t))) (il:proof $p)))
        """
        *_, local, data = execute(binary, program)
        if not local.startswith("[(Accepted "):
            raise AssertionError((term, ty, local))
        tag, goal, proof = decode(data[1:-1])
        if tag != "Packet":
            raise ValueError(tag)
        wrong = ["PApp", "Has", ["LCons", ["PApp", "Nat", ["LNil"]], goal[2][2]]]
        bad = copy.deepcopy(proof)

        def substitute(tree):
            if isinstance(tree, list) and tree[:2] == ["GRuleInst", "applyV"]:
                operand = tree[2][2][2][2]
                operand[1] = ["PApp", "succ", ["LCons", operand[1], ["LNil"]]]
                return True
            return isinstance(tree, list) and any(substitute(child) for child in tree)

        if not substitute(bad):
            raise AssertionError(term)
        batch.extend([[goal, proof], [wrong, proof], [goal, [*proof[:2], ["PrNil"]]],
                      [goal, bad], [goal]])
        expected.extend(["Accepted", "Rejected", "Rejected", "Rejected", "Malformed"])
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_natural_receipts.lean"]
    result = subprocess.run(command, cwd=args.lean_project, timeout=180, check=True, text=True,
                            capture_output=True, input="".join(json.dumps(x) + "\n" for x in batch))
    inventory, *answers = result.stdout.splitlines()
    if decl != "[" + inventory + "]":
        raise AssertionError(("rule inventory mismatch", decl[:120], inventory[:120]))
    for i, (actual, wanted) in enumerate(zip(answers, expected, strict=True)):
        if actual != wanted:
            raise AssertionError((i, actual, wanted))
    print("PASS: natural receipt inventory and independent replay", dict(Counter(answers)))


if __name__ == "__main__":
    main()
