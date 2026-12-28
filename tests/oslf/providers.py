"""One interface can take a private supply or a visible, finite pool of names."""
import argparse
import json
from pathlib import Path
import tempfile

from independent import forms
from readings import BASE, EXT, PUBLIC, config, new, send
from spatial import bag, batch
from structural import run


def pool_state(text):
    """Project a configuration to the ordered world and a multiset of sites."""
    def atom(value):
        sort, name = value
        assert sort == ("Free", '"Name"')
        return json.loads(name)

    (conf,) = forms(text)
    head, world, parallel = conf
    assert head == '"Config"' and parallel[0] == '"PPar"'
    occupied = []
    while world != ('"World0"',):
        head, world, handle = world
        assert head == '"WorldExtend"'
        occupied.append(atom(handle))
    sites = []
    for process in parallel[1:]:
        pending = process[0] == '"PNew"'
        if pending:
            assert process[1][0] == "lam"
            process = process[1][1]
        head, name, tag = process
        assert head == '"POutput"'
        if pending:
            assert name == "^0"
        index = 0
        while tag != ('"PZero"',):
            head, channel, tag = tag
            assert head == '"POutput"' and channel == ('"NQuote"', ('"PZero"',))
            index += 1
        sites.append((index, "" if pending else atom(name)))
    return tuple(reversed(occupied)), tuple(sorted(sites))


def pool_graph(tags, handles):
    """Choose one unused name and an unserved occurrence at every move."""
    graph = {}
    todo = [((), tuple((i, "") for i in tags))]
    while todo:
        key = todo.pop()
        if key in graph:
            continue
        world, sites = key
        targets = set()
        for i, (tag, issued) in enumerate(sites):
            if issued:
                continue
            for name in handles - set(world):
                step = (*sites[:i], (tag, name), *sites[i+1:])
                targets.add(((*world, name), tuple(sorted(step))))
        graph[key] = targets
        todo.extend(targets)
    return graph


def parallel_pool(cmd, folder, layer, provider):
    """Each complete assignment has six orders for three distinct requests.
    The declared world is a list, so those orders remain separately visible."""
    table = folder / "parallel.table"
    table.write_text("".join(f"(PoolName (fvar {x}))\n" for x in "abc"))
    tasks = [(0, 1, 2), (0, 0, 0), (0, 1, 2, 3), (0, 1)]
    handles = {f"var:{x}" for x in "abc"}

    def site(i):
        tag = "PZero"
        for _ in range(i):
            tag = send(PUBLIC, tag)
        return new(send("(bvar 0)", tag))

    rows = [("(box (box (box (box bot))))", config(bag(*map(site, tags))), True)
            for tags in tasks]
    results = batch(cmd, layer, rows, f"tables={table}", provider, "threads=2")
    states = edges = 0
    for tags, result in zip(tasks, results):
        assert all(o["complete"] for o in result["observations"])
        actual = {pool_state(o["term"]): {pool_state(t) for t in o["targets"]}
                  for o in result["observations"]}
        expected = pool_graph(tags, handles)
        assert actual == expected, (tags, len(actual), len(expected))
        finished = [(w, assignments) for (w, assignments), moves in actual.items() if not moves]
        assert all(sum(not name for _, name in jobs) == max(0, len(tags)-3) for _, jobs in finished)
        if tags == (0, 1, 2):
            assert len(finished) == 36 and len({jobs for _, jobs in finished}) == 6
        states += len(actual)
        edges += sum(map(len, actual.values()))
    print(f"Finite parallel pools agree at {states} states and {edges} edges, including exhaustion")


def pool(cmd, folder):
    # Reuse the authored pool and both of its imports unchanged.
    for source in (BASE, EXT, Path("tests/tcalc/fresh_pool.module")):
        (folder / source.name).write_bytes(source.read_bytes())
    layer = folder / "fresh_pool.module"
    table = folder / "pool.table"
    table.write_text("# Two public handles\n(PoolName (fvar a))\n(PoolName (fvar b))\n")
    facts = f"tables={table}"
    provider = "via=FreshAtom:FreshAt"
    parallel_pool(cmd, folder, layer, provider)
    first = config(new(send("(bvar 0)")))
    reserved = "(WorldExtend World0 (fvar a))"
    full = f"(WorldExtend {reserved} (fvar b))"
    again = config(new(send("(bvar 0)")), reserved)
    double = config(new(new(send("(bvar 1)", "(PDrop (bvar 0))"))))
    exhausted = config(new("PZero"), full)
    aba = "(WorldExtend (WorldExtend World0 (fvar a)) (fvar a))"
    target = config(send("(fvar a)", "(PDrop (fvar b))"), full)
    capture = config(send("(fvar b)", "(PDrop (fvar b))"), full)
    rows = [
        ("(atLeast 2 top)", first, True), ("(atLeast 3 top)", first, False),
        (f"(dia (is {config(send('(fvar a)'), reserved)}))", first, True),
        ("(atLeast 2 top)", again, False), ("(dia top)", again, True),
        ("(dia top)", exhausted, False), ("(box bot)", exhausted, True),
        ("(dia top)", config(new("PZero"), aba), False),
        (f"(dia (dia (is {target})))", double, True),
        (f"(dia (dia (is {capture})))", double, False),
        ("(dia (dia (dia top)))", config(new(new(new("PZero")))), False),
        ("(inRelation PoolName)", "(NQuote (PDrop (fvar a)))", True),
        ("(notInRelation PoolName)", "(NQuote (PDrop (fvar z)))", True),
    ]
    answers = batch(cmd, layer, rows, facts, provider, "threads=3")
    assert len(set(answers[0]["observations"][0]["targets"])) == 2
    assert "fresh-proof" in answers[4]["observations"][0]["edges"][0]
    batch(cmd, layer, [("(dia top)", first, None), ("(box bot)", first, None)], provider)
    batch(cmd, layer, [("(dia top)", first, None)], facts)
    batch(cmd, EXT, [("(atLeast 2 top)", first, False)], "allocate=FreshAtom")
    image = json.loads(run(cmd, "--ntt", layer, facts, provider))
    relations = {r["name"]: r for r in image["relations"]}
    assert len(relations["PoolName"]["rows"]) == 2 and relations["FreshAtom"]["via"] == "FreshAt"
    assert '(step (sorts "PoolRequest" "Name")' in image["transform"]
    assert "(relation-step" in image["transform"] and "(fresh " in image["transform"]
    if "--oslf" in cmd:
        edge = answers[4]["observations"][0]["edges"][0][6:-1]
        proof = folder / "pool.tcalc"
        proof.write_text(image["transform"] + f"(check-proof {edge})\n")
        assert run(cmd[:1], "--lang", "tcalc", proof).startswith("(proof checked ")
        table.write_text("(PoolName (fvar a))\n")
        program = run(cmd, "--transform", layer, facts, provider)
        proof.write_text(program + f"(check-proof {edge})\n")
        assert run(cmd[:1], "--lang", "tcalc", proof).startswith("(proof invalid-witness ")
    assert "refused" in run(cmd, "--ntt", layer, "via=FreshAtom:PNew", facts, ok=False)
    assert "refused" in run(cmd, "--ntt", layer, "via=FreshAtom:PDrop", facts, ok=False)
    # A caller uses its own import aliases. A look-alike declaration
    # from another file does not establish a transport of the interface.
    original = layer.read_text()
    layer.write_text(original.replace("as rho", "as other").replace("rho.RhoCalc", "other.RhoCalc"))
    batch(cmd, layer, [("(dia top)", first, True)], facts, provider)
    (folder / "Wrong.module").write_text(BASE.read_text().replace("PZero", "Changed"))
    layer.write_text(original.replace('import "Rho.module"', 'import "Wrong.module"'))
    assert "different theory argument" in run(cmd, "--ntt", layer, facts, provider, ok=False)
    print("Finite allocation choices, exhaustion, hidden inputs, typed provider and import scopes passed")


def closures(cmd, folder):
    src = folder / "Gate.module"
    src.write_text('''Module Gate {
  Theory Gate() {
    Types { Person; State; }
    Terms {
      "Alice" . |- : Person;
      "Bob" . |- : Person;
      "Pending" . p:Person |- : State;
      "Yes" . |- : State;
      "No" . |- : State;
    }
    Rewrites {
      Good . p:Person | "Permit"(p) |- "Pending"(p) ~> "Yes";
      Bad . p:Person | "Deny"(p) |- "Pending"(p) ~> "No";
    }
  }
  theory Gate()
}''')
    table = folder / "gate.table"
    settings = f"tables={table}"
    a, b = "(Pending Alice)", "(Pending Bob)"
    table.write_text("(Permit Alice)\n")
    batch(cmd, src, [("(dia (is Yes))", a, True), ("(box (is Yes))", a, None),
                     ("(box bot)", b, None), ("(notInRelation Deny)", "Alice", None)], settings)
    table.write_text("closed Permit Deny\n(Permit Alice)\n")
    batch(cmd, src, [("(box (is Yes))", a, True), ("(dia (is No))", b, True),
                     ("(inRelation Permit)", "Bob", False), ("(inRelation Deny)", "Bob", True),
                     ("inRelation:Permit", "Bob", False), ("notInRelation:Permit", "Bob", True),
                     ("(dia:Good built:Yes)", a, True), ("(dia:Bad built:No)", b, True),
                     ("(notInRelation Permit)", "Bob", True)], settings)
    table.write_text("closed Permit Deny\n")
    batch(cmd, src, [("(dia (is Yes))", a, False), ("(dia (is No))", a, True)], settings)
    for invalid in ["(Permit Yes)", "(Permit Alice Bob)", "(eq Alice Bob)",
                    "closed Permit Deny\n(Deny Bob)", "closed Permit Deny\nclosed Permit Again",
                    "closed Permit Permit", "(Permit (bvar 0))", "(Permit Alice)\0(Deny Bob)"]:
        table.write_text(invalid)
        assert "refused" in run(cmd, "--ntt", src, settings, ok=False)
    print("Relation rows distinguish an unavailable test from a closed negative test")


def binder_guard(cmd, folder):
    source = folder / "Scopes.module"
    text = Path("tests/oslf/ScopedOutput.module").read_text()
    text = text.replace('X:Term, Y:Term | "eq"(X, Y)', 'X:Term | "InspectUnder"("Lam"(^.X))')
    source.write_text(text.replace('"Lam"(^.Y);', '"a";'))
    table = folder / "guards.table"
    flags = f"tables={table}"
    outer = "(Lam (lam outer (f (bvar 0))))"
    table.write_text("(InspectUnder (Lam (lam inner (bvar 0))))\n")
    # The actual guard has index one under its added abstraction.
    # Capturing the index would make this unrelated identity row match.
    answer, = batch(cmd, source, [("(dia top)", outer, False)], flags)
    assert "outer" in answer["surface"]["subject"]
    table.write_text("(InspectUnder (Lam (lam inner a)))\n")
    batch(cmd, source, [("(dia top)", "(f a)", True),
                        ("(dia top)", "(Lam (lam outer (f a)))", True),
                        ("(dia top)", outer, False)], flags)
    print("A structured guard distinguishes the outer source from the inner binder")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    cmd = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    with tempfile.TemporaryDirectory(dir="runtime") as directory:
        pool(cmd, Path(directory))
        closures(cmd, Path(directory))
        binder_guard(cmd, Path(directory))


if __name__ == "__main__":
    main()
