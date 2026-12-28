"""Fresh worlds and reflective delivery use explicit, independently selected readings."""
import argparse
import json
from pathlib import Path
import tempfile

from spatial import bag, batch
from structural import run, subst

ROOT = Path("tests/tcalc/modules/gslt")
BASE, EXT = ROOT / "Rho.module", ROOT / "RhoWithNew.module"
ALLOC, REFLECT = "allocate=FreshAtom", "reflect=Comm"
PUBLIC = "(NQuote PZero)"


def get(channel, body="PZero"):
    return f"(PInput {channel} (lam {body}))"


def send(channel, payload="PZero"):
    return f"(POutput {channel} {payload})"


def new(body):
    return f"(PNew (lam {body}))"


def config(process, world="World0"):
    return f"(Config {world} {process})"


def comm(body, value="PZero"):
    return bag(get(PUBLIC, body), send(PUBLIC, value))


def delivery(command):
    z, latent = "PZero", f"(PDrop {PUBLIC})"
    active = comm("(PDrop (bvar 0))")
    target = "(dia (is PZero))"
    before = batch(command, BASE, [(target, active, False), (f"(dia (is {latent}))", active, True)])
    assert "@received" not in before[0]["observations"][0]["edges"][0]
    nested = get(PUBLIC, "(PDrop (bvar 1))")
    controls = [
        (target, active, True), (f"(dia (is {latent}))", active, False),
        (target, comm(latent), False), (f"(dia (is {latent}))", comm(latent), True),
        (f"(dia (is {send(PUBLIC)}))", comm("(PDrop (bvar 0))", send(PUBLIC)), True),
        (f"(dia (is {get(PUBLIC)}))", comm(nested), True),
        (f"(dia (is {get(PUBLIC, '(PDrop (bvar 0))')}))", comm(get(PUBLIC, "(PDrop (bvar 0))")), True),
        (target, comm("(PDrop (NQuote (PDrop (bvar 0))))"), True),
        ("(dia (is (PDrop (fvar a))))", comm("(PDrop (bvar 0))", "(PDrop (fvar a))"), True),
        (f"(dia (is {send(PUBLIC)}))", comm(send("(bvar 0)")), True),
        (f"(is {z})", latent, False), ("(dia top)", latent, False),
        (f"(is {PUBLIC})", f"(NQuote {latent})", True),
        ("(nu X (box X))", active, True), ("(mu X (or (empty bag) (dia X)))", active, True),
    ]
    tested = batch(command, BASE, controls, REFLECT)
    first = tested[0]["observations"][0]
    assert "@received" in first["edges"][0] and first["targets"] == ['("PZero")']
    unsafe = get(PUBLIC, send("(NQuote (POutput (bvar 0) PZero))"))
    assert "refused" in run(command, BASE, "top", unsafe, REFLECT, ok=False)
    assert "refused" in run(command, "--ntt", BASE, "reflect=ParCong", ok=False)
    print("Explicit delivery executes only received quotations and respects the inner binder")


def parallel_code(command):
    drop = "(PDrop (bvar 0))"
    copy = get(PUBLIC, bag(drop, drop, send(PUBLIC, drop)))
    growing = bag(copy, send(PUBLIC, copy))
    rearranged = bag("PZero", send(PUBLIC, copy), bag(copy, "PZero"))
    two = "(split bag (nonEmpty bag) (nonEmpty bag))"
    pair = "(split bag (built PInput top top) (built POutput top top))"
    cases = [(two, growing, True), (pair, growing, True),
             (f"(dia {two})", growing, True),
             (f"(dia (is {bag(copy, growing)}))", growing, True)]
    for channel, equal in [(rearranged, True), (copy, False)]:
        redex = bag(get(f"(NQuote {growing})"), send(f"(NQuote {channel})"))
        cases += [("(dia (empty bag))", redex, equal), ("(box (nonEmpty bag))", redex, not equal),
                  (pair, redex, True)]
    batch(command, BASE, cases, REFLECT)
    print("Self-copying communication and distinct or rearranged quoted channels passed")


def dependent_binders(command):
    domain = "(Srt SortType)"
    constant = f"(Lam {domain} (lam z (Lam {domain} (lam y (bvar 1)))))"
    rows = []
    for op in ("Lam", "Pi"):
        start = f"({op} {domain} (lam x (App {constant} (bvar 0))))"
        for index in (0, 1):
            target = f"({op} {domain} (lam x (Lam {domain} (lam y (bvar {index})))))"
            rows.append((f"(dia (under {op}Body (rule Beta)) (is {target}))", start, index == 1))
    results = batch(command, "tests/tcalc/modules/oslf/Peano.module", rows)
    assert all("lam x" in row["surface"]["subject"] for row in results)
    print("Pi and lambda bodies keep their outer reference and source spelling")


def allocation(command):
    pair = new(bag(get("(bvar 0)"), send("(bvar 0)")))
    triple = new(new(send("(bvar 1)", "(PDrop (bvar 0))")))
    done = "(built Config top (empty bag))"
    after2 = "(dia (dia top))"
    disclosure = new(bag(send(PUBLIC, "(PDrop (bvar 0))"), get("(bvar 0)")))
    undisclosed = new(bag(send(PUBLIC), get("(bvar 0)")))
    listener = get(PUBLIC, send("(bvar 0)"))
    private = bag(new(send("(bvar 0)")), listener)
    public = bag(new(send(PUBLIC)), listener)
    active = "(bvar 0)"
    parallel = bag(new(send(active)), new(get(active)))
    rows = [
        ("(dia top)", config(pair), True),
        ("(atLeast 2 top)", config(pair), False),
        (f"(dia (dia {done}))", config(pair), True),
        (after2, config(triple), True),
        (after2, config(private), False),
        (after2, config(public), True),
        (f"(dia (dia (dia {done})))", config(bag(disclosure, listener)), True),
        (f"(dia (dia (dia {done})))", config(bag(undisclosed, listener)), False),
        ("(atLeast 2 top)", config(parallel), True),
        ("(dia (dia (dia top)))", config(parallel), False),
        (after2, config(bag(new(send(active)), get("(fvar new:0)"))), False),
        ("(dia top)", config(new("PZero"), "(WorldExtend World0 (fvar x))"), True),
    ]
    for flags in [(), (ALLOC,), (ALLOC, REFLECT)]:
        results = batch(command, EXT, rows, *flags)
        assert results == batch(command, EXT, rows, *flags)
        first = results[0]["observations"][0]
        assert first["complete"] and "FreshAtom" in first["provider"]
        assert len(first["edges"]) == 2 and len(set(first["targets"])) == 1
        assert {k for k in ("Allocate", "AllocatePar") if any(f'"{k}"' in x for x in first["edges"])} == {
            "Allocate", "AllocatePar"}
        twice = results[3]["observations"]
        expected = '("POutput" ((Free "Name") "new:0") ("PDrop" ((Free "Name") "new:1")))'
        assert any(expected in edge for step in twice for edge in step["targets"])
        assert "new:1" in results[-1]["observations"][0]["provider"]
    for world in ("(WorldExtend World0 (NQuote PZero))", "(WorldExtend (WorldExtend World0 (fvar a)) (fvar a))"):
        assert "distinct atoms" in run(command, EXT, "(dia top)", config(pair, world), ALLOC, ok=False)
    assert "refused" in run(command, "--ntt", EXT, "allocate=Absent", ok=False)
    print("Fresh private handles, simultaneous requests, disclosure and non-reuse passed")
    return rows


def old_forward(command):
    """Compare old terms and formulas in an extension that only adds configuration steps."""
    out = send(PUBLIC)
    redex = comm("PZero")
    states = ["PZero", out, get(PUBLIC), redex, bag(redex, out), comm("(PDrop (bvar 0))"),
              send(PUBLIC, redex), comm(send("(bvar 0)")), bag(redex, redex), comm(get(PUBLIC))]
    queries = ["(dia top)", "(box bot)", "(dia (is PZero))", "(atLeast 2 top)", "(nu X (box X))",
               "(split bag (nonEmpty bag) (nonEmpty bag))", "(mu X (or (empty bag) (dia X)))"]
    for flags in [(), (REFLECT,)]:
        data = "".join(f"{query} | {state} | 6\n" for state in states for query in queries)
        before = run(command, "--batch", BASE, *flags, data=data)
        after = run(command, "--batch", EXT, *flags, ALLOC, data=data)
        original = [json.loads(row) for row in before.splitlines()]
        extended = [json.loads(row) for row in after.splitlines()]
        assert len(original) == len(extended) == len(states) * len(queries)
        for left, right in zip(original, extended):
            assert left["answer"] == right["answer"] != "suspended", (left, right)
            assert [r["edges"] for r in left["observations"]] == [r["edges"] for r in right["observations"]]
    print("140 old forward observations preserved in the configuration extension")


def variants(command, folder, rows):
    mapping = {word: f"Z{word}" for word in (
        "PNew", "Config", "World0", "WorldExtend", "World", "Configuration", "Proc", "Name", "PInput",
        "POutput", "NQuote", "PDrop", "PPar", "PZero", "Comm", "QuoteDrop", "Allocate", "AllocatePar",
        "FreshAtom", "Compute", "ParCong", "Allocation", "Supply")}
    (folder / "Rho.module").write_text(subst(mapping, BASE.read_text()))
    src = folder / "Layer.module"
    src.write_text(subst(mapping, EXT.read_text()))
    renamed = [(subst(mapping, f), subst(mapping, n), answer) for f, n, answer in rows]
    batch(command, src, renamed, "reflect=ZComm")
    batch(command, src, renamed, "allocate=ZFreshAtom", "reflect=ZComm")
    (folder / "Rho.module").write_text(BASE.read_text())
    # Without a declaration the relation is open until supplied explicitly.
    src.write_text("\n".join(line for line in EXT.read_text().splitlines() if "Strategy Supply" not in line))
    first = config(new("PZero"))
    batch(command, src, [("(dia top)", first, None), ("(box bot)", first, None)])
    batch(command, src, [("(dia top)", first, True)], ALLOC)
    for old, changed in [('WorldExtend"(w,n)', 'WorldExtend"(w,"NQuote"("PZero"))'),
                         ('{[n/#0]p,...r}', '{[n/#0]p}'),
                         ('"FreshAtom"(w,n)', '"FreshAtom"(n,w)')]:
        text = EXT.read_text().replace(old, changed)
        assert text != EXT.read_text()
        src.write_text(text)
        assert "refused" in run(command, "--ntt", src, ALLOC, ok=False)
    broken = "BaseExtension"
    src.write_text(f'''import "Rho.module" as rho
Module {broken} {{
  Theory Extra() {{
    rho.RhoCalc()
    Terms {{ "Wake" . |- : Proc; }}
    Rewrites {{ Motion : "PZero" ~> "Wake"; }}
  }}
  theory Extra()
}}''')
    batch(command, BASE, [("(dia top)", "PZero", False)])
    batch(command, src, [("(dia top)", "PZero", True)])
    print("Reinterpreted a renamed extension, rejected malformed rules and detected a change to old steps")


def recursive_calls(command, folder):
    source = "tests/tcalc/modules/oslf/CCSRec.module"
    table = folder / "offers"
    flag = f"definitions={table}"
    call = "(CCall CZ (CArgCons (bvar 0) CArgNil))"

    def scoped(p):
        return f"(CNu (lam {p}))"

    def guard(i, p="CNil"):
        return f"(CSum (bag (CAct (bvar {i}) {p})))"

    closed = scoped(call)
    offered = scoped(bag(call, "(CSum (bag (CCoAct (bvar 0) CNil)))"))
    other = scoped(bag(call, "(CSum (bag (CCoAct (fvar a) CNil)))"))
    table.write_text(f"1 | (CAct (bvar 0) {call})\n")
    batch(command, source, [(f"(dia (is {closed}))", offered, True),
                            ("(dia top)", other, False), ("(dia top)", closed, False)], flag)
    batch(command, source, [("(dia top)", offered, None)])

    table.write_text(f"1 | (CTau {scoped(guard(1, guard(0)))})\n")
    correct = scoped(scoped(guard(1, guard(0))))
    capture = scoped(scoped(guard(0, guard(0))))
    got = batch(command, source, [(f"(dia (is {correct}))", closed, True),
                                  (f"(dia (is {capture}))", closed, False)], flag)
    assert "(relation-step" in got[0]["definitions"]
    edge = got[0]["observations"][0]["edges"][0]
    assert "(scope (sorts" in edge and "^1" in edge
    program = run(command, "--transform", source, flag)
    assert program.endswith(got[0]["definitions"])
    if "--oslf" in command:
        claim = edge[6:-1]
        for result, witness in (("checked", claim), ("invalid-witness", claim.replace("^1", "^0"))):
            proof = folder / "call.tcalc"
            proof.write_text(program + f"(check-proof {witness})\n")
            answer = run(command[:1], "--lang", "tcalc", proof)
            assert answer.startswith("(proof " + result), answer
    print("Guarded recursive calls under a private binder preserve the outer reference")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    command = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    delivery(command)
    parallel_code(command)
    dependent_binders(command)
    rows = allocation(command)
    old_forward(command)
    with tempfile.TemporaryDirectory(dir="runtime") as directory:
        variants(command, Path(directory), rows)
        recursive_calls(command, Path(directory))


if __name__ == "__main__":
    main()
