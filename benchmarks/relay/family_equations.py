#!/usr/bin/env python3
"""Measure equation elaboration against loading already elaborated source.

The second route independently writes the method and all open laws. Both
install the result, run both readings and check their outputs. Compare
the complete scoped modules outside the timed interval.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
import subprocess

from normalize import measure


def inputs(size):
    labels = [f"z{i}" for i in range(size)]
    pairs = list(zip(labels, labels[1:] + labels[:1]))
    ctors = " ".join(f"({x} Mark)" for x in labels)
    decl = f"(Record (: Mark (Inductive 0 (Sort 0) (Constructors {ctors}))))"
    ty = "(Pi t Mark Mark)"
    spec = f"(Record (: rec.next {ty}))"
    clauses = [f"(Record (= (rec.next {x}) {y}))" for x, y in pairs]
    cases = " ".join(f"(Case {x} {y})" for x, y in pairs)
    body = f"(fn t (IndG Mark (Params) (fn v Mark) (Cases {cases}) (Indices) t))"
    definition = f"(Record (: rec.next (Definition {ty} {body})))"
    laws = [f"(Record (: rec.next.{x} (Opaque (Id Mark (Ref rec.next {x}) {y}) (Refl {y}))))"
            for x, y in pairs]
    reference = " ".join([decl, spec, *clauses, definition, *laws])
    return {
        "equations": f"""!(import! &self relay_family_equations)
!(bind! &base (module:install (quote (Source {decl}))))
!(bind! &doc (quote (Source {spec} {' '.join(reversed(clauses))})))
!(bind! &m (ind:install &base Mark &doc))""",
        "prepared": f"!(bind! &m (module:install (quote (Source {reference}))))",
    }


def encoded(binary, source):
    # Produce a trusted fixture from these equations, not an external
    # program. Supply only string literals to the timed reader.
    run = subprocess.run([binary, "--lang", "relay", "--expr", source +
                          "\n!(import! &self relay_image) !(image:pack (module:inspect &m))"],
                         text=True, capture_output=True, check=True, timeout=60)
    prefix = "[(RelayImage 1 "
    rendered = run.stdout.splitlines()[-1]
    if not rendered.startswith(prefix):
        raise AssertionError("image unavailable")
    decoder = json.JSONDecoder()
    key, pos = decoder.raw_decode(rendered, len(prefix))
    body, end = decoder.raw_decode(rendered, pos+1)
    if rendered[end:] != ")]" or key != sha256(body.encode()).hexdigest():
        raise AssertionError("malformed fixture")
    return ("!(import! &self relay_image)\n!(bind! &m (image:load "
            f"(RelayImage 1 {json.dumps(key)} {json.dumps(body)})))")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--sizes", nargs="+", type=int, default=[2, 8, 24, 48])
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    if args.repeat < 1 or min(args.sizes) < 2:
        parser.error("supply positive repetitions and at least two constructors")
    binary = args.binary.resolve(strict=True)
    print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("constructors source instructions peak_KiB")
    tests = """
!(module:query &m (quote (rec.next z0)))
!(module:query &m (quote (Ref rec.next z0)))"""
    for size in args.sizes:
        sources = inputs(size)
        sources['image'] = encoded(binary, sources['equations'])
        samples = {key: [] for key in sources}
        forms = []
        for source in sources.values():
            run = subprocess.run([binary, "--lang", "relay", "--expr",
                                  source+"\n!(module:scoped &m)"],
                                 text=True, capture_output=True, check=True, timeout=60)
            forms.append(run.stdout.splitlines()[-1])
        if len(set(forms)) != 1 or not forms[0].startswith("[(ScopedRecords "):
            raise AssertionError((size, "different scoped modules"))
        for i in range(args.repeat):
            for key in list(sources)[::1 if i % 2 == 0 else -1]:
                want = "[()]\n" * {"equations": 4, "prepared": 1, "image": 2}[key] + "[(Answers (z1))]\n"*2
                samples[key].append(measure(binary, sources[key]+tests, want))
        for key, group in samples.items():
            print(size, key, *(median(xs) for xs in zip(*group)), flush=True)


if __name__ == "__main__":
    main()
