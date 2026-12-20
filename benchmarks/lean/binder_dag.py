"""Generate the alternating application/lambda DAG from the Arena app-lam workload.

The shared form applies a binary constant to the same lambda twice. The linear
control applies a unary constant once. Both bodies mention every outer binder.
The open Lean profile admits the abstract type and constants used by this input.
"""
import argparse
import json
import sys


def generate(depth, shared, out):
    def emit(row):
        print(json.dumps(row, separators=(",", ":")), file=out)

    emit({"meta": {"format": {"version": "3.1.0"}, "exporter": {"name": "lean4export", "version": "3.1.0"}}})
    emit({"il": 1, "succ": 0})
    names = {}

    def name(text):
        if text not in names:
            names[text] = len(names) + 1
            emit({"in": names[text], "str": {"pre": 0, "str": text}})
        return names[text]

    exprs = {}

    def expr(tag, data):
        key = (tag, json.dumps(data, sort_keys=True))
        if key not in exprs:
            exprs[key] = len(exprs)
            emit({"ie": exprs[key], tag: data})
        return exprs[key]

    def binder(tag, dom, body, variable):
        return expr(tag, {"name": name(variable), "type": dom, "body": body, "binderInfo": "default"})

    def axiom(text, ty):
        idx = name(text)
        emit({"axiom": {"name": idx, "levelParams": [], "type": ty, "isUnsafe": False}})
        return expr("const", {"name": idx, "us": []})

    def apply(fn, arg):
        return expr("app", {"fn": fn, "arg": arg})

    ty = axiom("TestType", expr("sort", 1))
    endo = binder("forallE", ty, ty, "x")
    combine = axiom("combine", binder("forallE", ty, endo, "y"))
    wrapped = binder("forallE", endo, ty, "f")
    wrap = axiom("wrap", binder("forallE", endo, wrapped, "g") if shared else wrapped)
    body = expr("bvar", depth - 1)
    for var in reversed(range(depth - 1)):
        body = apply(apply(combine, body), expr("bvar", var))
    for k in reversed(range(depth)):
        lam = binder("lam", ty, body, f"x{k}")
        body = apply(wrap, lam)
        if shared:
            body = apply(body, lam)
    root = name("binderDag" if shared else "binderSpine")
    emit({"def": {"all": [root], "name": root, "levelParams": [], "type": ty,
                  "value": body, "safety": "safe", "hints": {"regular": 0}}})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("depth", type=int)
    parser.add_argument("--linear", action="store_true")
    args = parser.parse_args()
    if args.depth < 1:
        parser.error("depth must be positive")
    generate(args.depth, not args.linear, sys.stdout)
