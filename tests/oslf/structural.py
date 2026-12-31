"""Law recognition under renaming, independent extensions and individual mutations."""
import argparse
from collections import defaultdict
from itertools import combinations_with_replacement, permutations, product
import json
from pathlib import Path
import re
import random
import subprocess
import tempfile

from spatial import bag, batch, require


def run(cmd, *args, data="", ok=True):
    p = subprocess.run([*cmd, *args], input=data, capture_output=True, timeout=90, text=True)
    assert p.returncode == (0 if ok else 2), (args, p.returncode, p.stderr)
    return p.stdout if ok else p.stderr


def read_theories():
    source = Path("langdef/oslf/Processes.module").read_text()
    for name, body in re.findall(r"^  Theory (\w+)\(\) \{(.*?)^  \}", source, re.M | re.S):
        yield name, f"Module Test {{\n  Theory {name}() {{{body}  }}\n  theory {name}()\n}}\n"


def probe(cmd, file, rows, flags=()):
    stdin = "".join(f"{query} | {subject} | {rounds}\n" for query, subject, rounds, _ in rows)
    out = run(cmd, "--batch", file, *flags, data=stdin)
    results = [json.loads(row) for row in out.splitlines()]
    assert len(rows) == len(results)
    for (q, s, _, expected), result in zip(rows, results):
        assert result["answer"] == expected, (file, q, s, result)
    return out


def subst(mapping, text):
    return re.sub(r"\b[A-Za-z][A-Za-z0-9_]*\b", lambda m: mapping.get(m[0], m[0]), text)


def witness_graph(base, record):
    """Compare observations modulo bag order and exchange of restricted names.

    Concrete path indices refer to each program's chosen presentation. The
    proof checker validates those indices before comparison by rule and
    by source and target class. Repeated derivations remain repeated.
    """
    from independent import forms

    laws = base["structural"]
    restriction = json.dumps(laws.get("restriction")) if laws.get("exchange") else None
    bags = {json.dumps(c["operator"]) for c in base["spatial"] if c["collection"] == "bag"}

    def normalized(term, indices=()):
        if isinstance(term, str):
            if term.startswith("^"):
                return f"^{indices[int(term[1:])]}"
            return term
        head, *items = term
        if head == restriction:
            count = 0
            while term[0] == restriction:
                assert term[1][0] == "lam"
                term = term[1][1]
                count += 1
            rest = tuple(i+count for i in indices)
            return (head, count, min((normalized(term, p + rest) for p in permutations(range(count))),
                                     key=repr))
        if head == "lam":
            indices = (0,) + tuple(i+1 for i in indices)
        items = [normalized(x, indices) for x in items]
        if head in bags or isinstance(head, tuple) and head[0] == "HashBag":
            items.sort(key=repr)
        return (head, *items)

    observations = []
    for row in record["observations"]:
        start = normalized(forms(row["term"])[0])
        assert len(row["edges"]) == len(row["targets"])
        edges = []
        for proof, target in zip(row["edges"], row["targets"]):
            rules = re.findall(r'\(rewrite "([^"]+)"', proof)
            assert rules
            edges.append((rules, normalized(forms(target)[0])))
        observations.append((row["direction"], row["complete"], start, sorted(edges, key=repr)))
    return record["answer"], sorted(observations, key=repr)


def rename(cmd, folder, module, rows, definitions=None, runner=None, checked=None):
    original = folder / "First.module"
    original.write_text(module)
    base = json.loads(run(cmd, "--ntt", original))
    words = {c["head"] for c in base["constructors"]} | set(base["sorts"])
    words.update(r["name"] for r in base["rules"])
    words.update([base["theory"], "Body", "x0", "x1"])
    before = probe(cmd, original, rows, [f"definitions={definitions}"] if definitions else [])
    mappings = [{word: f"New{word}" for word in words}]
    if checked is not None:
        mappings.append({word: f"R{i:04d}" for i, word in enumerate(sorted(words, reverse=True))})
    for pass_number, mapping in enumerate(mappings):
        reverse = {value: key for key, value in mapping.items()}
        copy = folder / "Renamed.module"
        copy.write_text(subst(mapping, module))
        image_text = run(cmd, "--ntt", copy)
        image = json.loads(subst(reverse, image_text))
        assert image["structural"] == base["structural"], image["structural"]
        assert image["constructors"] == base["constructors"]
        assert ([r.get("structural_law") for r in image["rules"]] ==
                [r.get("structural_law") for r in base["rules"]])
        changed = []
        if definitions:
            path = folder / "defs"
            path.write_text(subst(mapping, definitions.read_text()))
            changed.append(f"definitions={path}")
        questions = [(subst(mapping, q), subst(mapping, s), n, e) for q, s, n, e in rows]
        after = probe(cmd, copy, questions, changed)
        if not pass_number:
            # Equal canonical positions require exactly the same proofs.
            assert before == subst(reverse, after), (base["theory"], before[:800], after[:800])
            continue
        image = json.loads(image_text)
        if runner:
            from replay import program, check
            for record in map(json.loads, after.splitlines()):
                for row in record["observations"]:
                    for edge in row["edges"]:
                        source = program(image, record, row)
                        if (source, edge) in checked:
                            continue
                        check(runner, source, edge[6:-1], "checked")
                        checked.add((source, edge))
        for index, (old, new) in enumerate(zip(before.splitlines(), after.splitlines())):
            left = witness_graph(base, json.loads(old))
            right = witness_graph(base, json.loads(subst(reverse, new)))
            assert left == right, (base["theory"], rows[index], str(left)[:600], str(right)[:600])
    return len(rows)


def corpus(cmd, folder, root, runner):
    files = ("Pi", "CCS", "CCSRep", "CCSRec", "AmbientNu", "AmbientComm")
    rows = defaultdict(list)
    for table in ("matrix", "acceptance"):
        for line in (root / f"{table}.txt").read_text().splitlines():
            fields = [x.strip() for x in line.split("|")]
            if fields[0] in {f"{x}.module" for x in files}:
                name, formula, term, rounds, expected, *_ = fields
                verdict = {"P": "established", "R": "refuted"}.get(expected.split()[0], expected)
                rows[name].append((formula, term, rounds, verdict))
    count, checked = 0, set()
    for stem in files:
        name = f"{stem}.module"
        assert rows[name]
        module = (root / name).read_text()
        definitions = root / "CCSRec.defs" if stem == "CCSRec" else None
        count += rename(cmd, folder, module, rows[name], definitions, runner, checked)
    print(f"All {count} answers and witnesses agree under both orders of the six renamed signatures")
    if runner:
        assert checked
        print(f"Replayed {len(checked)} distinct claims after reversing constructor order")


def controls(cmd, folder):
    theories = dict(read_theories())
    assert len(theories) == 6
    samples = {
        "PiCalc": "(bag (PiInp (fvar a) (lam PiNil)) (PiOut (fvar a) (fvar b)))",
        "CCS": "(CSum (bag (CTau CNil)))",
        "CCSRep": "(CRep (CSum (bag (CTau CNil))))",
        "CCSRec": "(CCall CZ CArgNil)",
        "MobileAmbientsNu": "(bag (AOpen (fvar a) AZero) (AAmb (fvar a) AZero))",
        "MobileAmbientsComm": "(bag (ACap (CapOpen (fvar a)) AZero) (AAmb (fvar a) AZero))",
    }
    definitions = folder / "recursive.defs"
    definitions.write_text("0 | (CTau CNil)\n")
    for lang, term in samples.items():
        rows = [("(dia top)", term, 4, "established"), ("(box bot)", term, 4, "refuted")]
        rename(cmd, folder, theories[lang], rows, definitions if lang == "CCSRec" else None)
    print("Six renamed signatures, laws, rules, binder names and definition tables preserve witnesses")

    pi = theories["PiCalc"]
    file = folder / "Variant.module"
    def variant(text):
        file.write_text(text)
        image = json.loads(run(cmd, "--ntt", file))
        return image["structural"]

    def omit(law):
        changed, count = re.subn(rf'^ *"{law}" .*\n', '', pi, flags=re.M)
        assert count == 1
        return changed

    # An extension that is neither a renaming nor one of the source theories.
    other = pi.replace("Terms {", 'Terms { "Sleep" . |- : Proc;')
    other = other.replace('"PiNu"(^."PiNil") = "PiNil"', '"PiNil" = "PiNu"(^."PiNil")')
    other = other.replace('P:Proc, rest:HashBag(Proc)', 'rest:HashBag(Proc), P:Proc')
    other = other.replace('{P, "PiRep"(P)}', '{"PiRep"(P), P}')
    assert variant(other)["vacuity"]
    probe(cmd, file, [("(is Sleep)", "(PiNu (lam Sleep))", 1, "established")])
    # Dropping one required equation leaves the other laws in force.
    for law in ("ScopeExtrusion", "RestrictionNil"):
        data = variant(omit(law))
        assert not data["vacuity"] and data["exchange"]
        p = "(PiOut (fvar a) (fvar b))"
        probe(cmd, file, [(f"(is {p})", f"(PiNu (lam {p}))", 1, "refuted")])
    assert not variant(omit("RestrictionExchange"))["exchange"]
    assert "guarded_copy_bound" not in variant(omit("ReplicationUnfold"))
    # A well-typed reflexive equation named RestrictionExchange cannot
    # exchange names. Without exchange the order of extrusions matters.
    # Without either law the two bound positions remain distinguishable.
    left = "(PiNu (lam (PiNu (lam (PiOut (bvar 0) (bvar 1))))))"
    right = "(PiNu (lam (PiNu (lam (PiOut (bvar 1) (bvar 0))))))"
    for text, law, answer in [(pi, True, "established"), (pi, False, "suspended"),
                              (omit("ScopeExtrusion"), False, "refuted")]:
        if not law:
            text = text.replace('^x1."PiNu"(^x0.P)', '^x0."PiNu"(^x1.P)')
        assert variant(text)["exchange"] is law
        probe(cmd, file, [(f"(is {right})", left, 1, answer)])
    # A captured formal and an ill-typed equation are both malformed.
    for mutation in [pi.replace('^x0. {P, ...rest}', '^P. {P, ...rest}'),
                     pi.replace('P:Proc, rest:HashBag(Proc)', 'P:Name, rest:HashBag(Proc)')]:
        assert mutation != pi
        file.write_text(mutation)
        assert "at byte" in run(cmd, "--ntt", file, ok=False)
    print("Independent extension, reversed equations and missing or malformed law controls passed")


def components(pairs):
    """Count connected components in the incidence graph of the private names."""
    groups = []
    for edge in pairs:
        touching = [part for part in groups if part.intersection(edge)]
        groups = [part for part in groups if part not in touching]
        groups.append(set(edge).union(*touching))
    return len(groups)


def scoped_splits(cmd, folder):
    pi = dict(read_theories())["PiCalc"]
    file = folder / "Scopes.module"
    file.write_text(pi)

    def bind(body, count=1):
        for _ in range(count):
            body = f"(PiNu (lam {body}))"
        return body

    def output(i, j):
        return f"(PiOut (bvar {i}) (bvar {j}))"

    two = "(split bag (nonEmpty bag) (nonEmpty bag))"
    three = f"(split bag (nonEmpty bag) {two})"
    controls = []
    for edges in combinations_with_replacement(product(range(3), repeat=2), 3):
        value = bind(bag(*(output(i, j) for i, j in edges)), 3)
        exchanged = bind(bag(*(output((i+1) % 3, (j+1) % 3) for i, j in reversed(edges))), 3)
        count = components(edges)
        controls += [(two, value, count >= 2), (three, value, count >= 3), (f"(is {exchanged})", value, True)]
    recv = "(PiInp (bvar 0) (lam (PiOut (bvar 1) (bvar 0))))"
    other = "(PiOut (fvar a) (fvar z))"
    controls += [
        (two, bind(bag(recv, output(0, 0))), False),
        (two, bind(bag(recv, other)), True),
        (require(bind(recv), other), bind(bag(recv, other)), True),
        (f"(is {bind(output(0, 0))})", bind(output(1, 0), 2), False),
        ("(dia top)", bind(bag(recv, output(0, 0))), True),
        ("(dia top)", bind(bag(recv, other)), False),
        ("(dia top)", bind(bag(recv, output(1, 0)), 2), False),
        (f"(is {bind(bag(output(0, 0), output(1, 1)), 2)})",
         bag(bind(output(0, 0)), bind(output(0, 0))), True),
    ]
    batch(cmd, file, controls)
    hard = bind(bag(output(0, 1), output(1, 2), output(2, 0)), 3)
    batch(cmd, file, [(f"(is {hard})", hard, None)], "work=1")
    print(f"{len(controls)} split, exchange and scope tests, including connected private names")

    def least(edges):
        return min(tuple(sorted((perm[i], perm[j]) for i, j in edges)) for perm in permutations(range(4)))

    def private(edges):
        return bind(bag(*(output(i, j) for i, j in edges)), 4)

    # Compare against all 24 renamings of directed incidence graphs,
    # including regular graphs whose vertices share the same local marks.
    rng = random.Random(901)
    orbits = []
    for _ in range(120):
        edges = [(rng.randrange(4), rng.randrange(4)) for _ in range(5)]
        alternative = [(rng.randrange(4), rng.randrange(4)) for _ in range(5)]
        perm = rng.sample(range(4), 4)
        mapped = [(perm[i], perm[j]) for i, j in reversed(edges)]
        orbits.append((f"(is {private(mapped)})", private(edges), True))
        orbits.append((f"(is {private(alternative)})", private(edges), least(edges) == least(alternative)))
    cycle = [(0, 1), (1, 2), (2, 3), (3, 0)]
    doubled = [(0, 1), (1, 0), (2, 3), (3, 2)]
    orbits.append((f"(is {private(cycle)})", private(doubled), False))
    for identical in (True, False):
        labels = [f"(fvar k{0 if identical else i})" for i in range(14)]
        wide = bind(bag(*(f"(PiOut (bvar {i}) {label})" for i, label in enumerate(labels))), 14)
        pieces = bag(*(bind(f"(PiOut (bvar 0) {label})") for label in reversed(labels)))
        orbits.extend([(f"(is {pieces})", wide, True), (three, wide, True)])
    batch(cmd, file, orbits)
    print(f"{len(orbits)} private-name comparisons and splits, including fourteen independent scopes")

    repeat = f"(PiRep {other})"
    cases = [(two, repeat, True), (three, repeat, True),
             (f"(split bag (is {repeat}) (is {repeat}))", repeat, True),
             ("(split bag (dia top) (empty bag))", repeat, None),
             ("(everySplit bag (empty bag) (empty bag))", repeat, False),
             (two, bind(f"(PiRep {output(0, 0)})"), False)]
    for k in range(7):
        finite = bag(*([other] * k))
        cases += [(f"(split bag (is {finite}) (is {repeat}))", repeat, True),
                  (f"(split bag (is {finite}) (is {finite}))", repeat, False),
                  (f"(everySplit bag (isNot {finite}) (isNot {finite}))", repeat, True),
                  (require(*([other] * k)), repeat, True)]
    rows = batch(cmd, file, cases)
    assert rows[3]["splits"][0]["method"] == "replication-prefix"
    assert rows[7]["splits"][0]["method"] == "replication-cutoff"

    # Three occurrences are needed in this extension. No binary prefix
    # bound or assumption about a particular process calculus suffices.
    triple = pi.replace("Rewrites {", 'Rewrites { "Triple" . x:Name, z:Name |- '
                        '{"PiOut"(x,z), "PiOut"(x,z), "PiOut"(x,z), ...rest} ~> {...rest};')
    file.write_text(triple)
    data = json.loads(run(cmd, "--ntt", file))
    assert data["structural"]["guarded_copy_bound"] == 3
    batch(cmd, file, [("(dia top)", repeat, True), ("(dia top)", bag(other, other), False)])
    file.write_text(re.sub(r'^ *"ReplicationUnfold" .*\n', '', triple, flags=re.M))
    batch(cmd, file, [("(dia top)", repeat, False)])
    print(f"{len(cases)} replication queries, a three-way interaction and a deleted unfolding law")

    # A wrapper carrying no reactive slot may hide a redex under an
    # unbounded number of copies. No absence follows from its bare form.
    wrapped = pi.replace("Terms {", 'Terms { "Hold" . p:Proc |- : Proc;')
    wrapped = wrapped.replace("Rewrites {", 'Rewrites { "Peek" . a:Name, b:Name |- '
                              '"Hold"({"PiOut"(a,b), ...r}) ~> "PiNil";')
    term = f"(Hold {repeat})"
    file.write_text(wrapped)
    batch(cmd, file, [("(dia top)", term, None), ("(box bot)", term, None)])
    file.write_text(wrapped.replace("Rewrites {", 'Rewrites { Enter : if a ~> b then "Hold"(a) ~> "Hold"(b);'))
    batch(cmd, file, [("(dia (is PiNil))", term, True)])


def unit_aliases(cmd, folder):
    source = Path("tests/oslf/Votes.module").read_text()
    extra = '"AlsoZero" . |- : Space; "EmptySpace" . |- : Space; "Granted" . |- : What;'
    source = source.replace("Terms {", "Terms { " + extra)
    query = "(Vote Ann Yes)"
    rows = [("(empty bag)", "AlsoZero", True), ("(empty bag)", "Nil", True),
            ("(nonEmpty bag)", "EmptySpace", False),
            (f"(is {query})", f"(bag AlsoZero {query})", True),
            (f"(is {query})", "(bag (Vote Ann Granted) EmptySpace)", True),
            ("(split bag (nonEmpty bag) (nonEmpty bag))", f"(bag EmptySpace {query})", False),
            ("(box (is (Vote Ann No)))", "(bag AlsoZero (Vote Ann Granted))", True),
            ("(dia (is (Vote Ann No)))", "(bag EmptySpace (Vote Ann Granted))", True)]
    variant = folder / "Aliases.module"
    for edges in [[("AlsoZero", "Nil"), ("EmptySpace", "AlsoZero"), ("Granted", "Yes")],
                  [("AlsoZero", "EmptySpace"), ("Nil", "EmptySpace"), ("Yes", "Granted")]]:
        equations = " ".join(f'"Alias{i}" . |- "{x}" = "{y}";' for i, (x, y) in enumerate(edges))
        variant.write_text(source.replace("Rewrites {", "Equations { " + equations + " } Rewrites {"))
        results = batch(cmd, variant, rows)
        assert all(obs["complete"] for r in results for obs in r["observations"])
    print("Aliased units, chained names, directed pattern matching and scoped exposure passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--corpus", type=Path)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    command = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    with tempfile.TemporaryDirectory(dir="runtime") as directory:
        if args.corpus:
            corpus(command, Path(directory), args.corpus, args.runner)
        else:
            controls(command, Path(directory))
            scoped_splits(command, Path(directory))
            unit_aliases(command, Path(directory))


if __name__ == "__main__":
    main()
