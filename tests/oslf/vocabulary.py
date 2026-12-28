"""Reopen the generated sorted predicate modules and check their argument types."""
import argparse
import json
from pathlib import Path
import tempfile

from structural import run


def examples(source, terms):
    """Choose one closed, well-sorted input wherever the signature supplies one."""
    values = {}
    if "string_sort" in source:
        values[source["string_sort"]] = '"a"'
    for c in source["constructors"]:
        if not c["arguments"]:
            values.setdefault(c["result"], json.dumps(c["head"]))
    for s in source.get("spatial", []):
        values.setdefault(s["carrier"], f'({s["collection"]})')
    for c in source["constructors"]:
        for arg in c["arguments"]:
            if "binds" in arg:
                values.setdefault(arg["binds"], "(fvar parameter)")
    while True:
        size = len(values)
        for c in source["constructors"]:
            if c["result"] in values:
                continue
            args = []
            for p in c["arguments"]:
                if p.get("binds") == p["sort"]:
                    args.append("(lam (bvar 0))")
                elif p["sort"] in values:
                    arg = values[p["sort"]]
                    args.append(f"(lam {arg})" if "binds" in p else arg)
                else:
                    break
            else:
                values[c["result"]] = "(" + " ".join([json.dumps(c["head"]), *args]) + ")"
        if len(values) == size:
            break
    subjects = {"Pred" + s: values[s] for s in source["sorts"] if s in values}
    for s in source.get("spatial", []):
        pred = terms["empty:" + s["operator"]]["result"]
        subjects[pred] = values[s["carrier"]]
    return subjects


def executable_pairs(command, path, source, terms):
    """Test the two polarities at the same subject, budget and installation."""
    subjects = examples(source, terms)
    dual = {"top": "bot", "and": "or", "mu": "nu", "built": "everyBuilt",
            "empty": "nonEmpty", "single": "everySingle", "split": "everySplit",
            "dia": "box", "before": "alwaysBefore", "inRelation": "notInRelation"}

    def instance(head, polarity):
        call = [json.dumps(head)]
        for arg in terms[head]["arguments"]:
            body = ("top:" if polarity else "bot:") + arg["sort"].removeprefix("Pred")
            if "binds" in arg:
                if arg["binds"] == arg["sort"]:
                    body = "(bvar 0)"
                body = f"(lam {body})"
            call.append(body)
        return "(" + " ".join(call) + ")" if len(call) > 1 else call[0]

    rows = []
    for head, declaration in terms.items():
        op, label = head.split(":", 1)
        if op not in dual:
            continue
        neg = f"{dual[op]}:{label}"
        assert neg in terms and terms[neg]["arguments"] == declaration["arguments"]
        sort = declaration["result"]
        if sort in subjects:
            rows.append((instance(head, True), instance(neg, False), subjects[sort], sort))
    if not rows:
        return 0, 0
    data = "".join(f"{p} | {subject} | 1\n" for a, b, subject, _ in rows for p in (a, b))
    reply = run(command, "--batch", path, "threads=3", data=data)
    records = [json.loads(x) for x in reply.splitlines()]
    assert len(records) == 2*len(rows)
    counterpart = {"established": "refuted", "refuted": "established", "suspended": "suspended"}
    settled = 0
    for row, left, right in zip(rows, records[::2], records[1::2]):
        assert left["predicate_sort"] == row[-1] == right["predicate_sort"]
        assert left["answer"] == counterpart[right["answer"]], (path, row, left, right)
        if left["answer"] == "suspended":
            assert "relation-interpretation" in left["limits"], (path, row, left.get("limits"))
            assert "relation-interpretation" in right["limits"], (path, row, right.get("limits"))
        settled += left["answer"] != "suspended"
    return len(rows), settled


def check(command, path, generated):
    source = json.loads(run(command, "--ntt", path))
    generated.write_text(run(command, "--ntt-module", path))
    vocabulary = json.loads(run(command, "--ntt", generated))
    terms = {item["head"]: item for item in vocabulary["constructors"]}
    domains = {arg["binds"] for c in source["constructors"]
               for arg in c["arguments"] if "binds" in arg}
    for domain in domains:
        for op in ("bound", "notBound"):
            head = terms[f"{op}:{domain}"]
            assert head["result"] == "Pred" + domain
            assert [x["sort"] for x in head["arguments"]] == ["Obj" + domain]

    def signature(head, result, *arguments):
        item = terms[head]
        assert item["result"] == "Pred" + result, (path, head, result, item)
        assert [x["sort"] for x in item["arguments"]] == ["Pred" + s for s in arguments], (head, item)

    for name in source["sorts"]:
        for op in ("top", "bot"):
            signature(op + ":" + name, name)
        for op in ("and", "or"):
            signature(op + ":" + name, name, name, name)
        for op in ("mu", "nu"):
            signature(op + ":" + name, name, name)
            assert terms[op + ":" + name]["arguments"][0]["binds"] == "Pred" + name
    for rule in source["rules"]:
        if rule["kind"] == "equation":
            continue
        name, first, last = rule["name"], rule["source"], rule["target"]
        for op in ("dia", "box"):
            signature(op + ":" + name, first, last)
        for op in ("before", "alwaysBefore"):
            signature(op + ":" + name, last, first)
    for c in source["constructors"]:
        name, carrier = c["head"], c["result"]
        args = [p["sort"] for p in c["arguments"]]
        bare = any("collection" in p for p in c["arguments"])
        wrapped = len(args) == 1 and args[0].startswith(("(HashBag ", "(HashSet ", "(Vec "))
        if bare or wrapped:
            element = args[0] if bare else json.loads(args[0].split(" ", 1)[1][:-1])
            part = carrier if bare else terms["empty:" + name]["result"].removeprefix("Pred")
            for op in ("empty", "nonEmpty"):
                signature(op + ":" + name, part)
            for op in ("single", "everySingle"):
                signature(op + ":" + name, part, element)
            for op in ("split", "everySplit"):
                signature(op + ":" + name, part, part, part)
            if bare:
                continue
            assert part not in source["sorts"]
            args = [part]
        for op in ("built", "everyBuilt"):
            key = op + ":" + name
            signature(key, carrier, *args)
            for actual, old in zip(terms[key]["arguments"], c["arguments"]):
                assert actual["name"] == old["name"] and actual.get("binder_name") == old.get("binder_name")
                if "binds" in old:
                    assert actual["binds"] == "Obj" + old["binds"]
    return len(terms), *executable_pairs(command, path, source, terms)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    command = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    guests = sorted(args.directory.glob("*.module"))
    assert guests, args.directory
    with tempfile.TemporaryDirectory(dir="runtime") as directory:
        generated = Path(directory) / "NativeTypes.module"
        count = pairs = settled = 0
        for guest in guests:
            source = str(guest) + ("#RegexDerivatives" if guest.stem == "RegexCore" else "")
            formers, tests, decided = check(command, source, generated)
            count += formers
            pairs += tests
            settled += decided
        print(f"Reopened {len(guests)} predicate modules with {count} typed formers")
        print(f"Executed {pairs} dual pairs at one round, {settled} settled in both polarities")


if __name__ == "__main__":
    main()
