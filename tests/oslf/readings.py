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
    assert all("lam x" in row["input"]["subject"] for row in results)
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
    # A whole-store replacement can issue a fresh atom, even though
    # it no longer admits the parallel frame of the original rule.
    dropped = EXT.read_text().replace('{[n/#0]p,...r}', '{[n/#0]p}')
    src.write_text(dropped)
    allocation = json.loads(run(command, "--ntt", src, ALLOC))["allocation"]
    assert not allocation["parallel"]
    assert any(site.get("retains_remainders") is False for site in allocation["sites"])
    subject = config(bag(new("PZero"), send(PUBLIC)))
    empty = "(dia (built Config top (empty bag)))"
    batch(command, EXT, [(empty, subject, False)], ALLOC)
    batch(command, src, [(empty, subject, True)], ALLOC)
    for old, changed in [('WorldExtend"(w,n)', 'WorldExtend"(w,"NQuote"("PZero"))'),
                         ('"WorldExtend"(w,n)', 'w'),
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


def guarded_replies(cmd, folder):
    """Observe the supporting moves and the scopes in which they fired."""
    src = Path("tests/gslt/Guards.module")
    release = "(is (Single (lam u (Signed u))))"
    rows = []
    for x, y in (("x", "y"), ("y", "x")):
        for author in (x, y):
            term = f"(Panel (lam {x} (lam {y} (Open (Signed {author})))))"
            for label, kept in (("First", x), ("Second", y)):
                rows.append((f"(dia (under {label} (rule Reveal)) {release})", term, kept == author))
    for term, ok in [("(Signed (fvar ann))", False), ("(Signed (fvar bob))", True),
                     ("(Signed (fvar var:ann))", True), ("(Single (lam ann (Signed ann)))", True)]:
        rows.append(("(dia (rule Anonymous) top)", f"(Check {term})", ok))
    closed = "(dia (under Closed (rule Reveal)) top)"
    rows += [(closed, "(Panel (lam x (lam y (Open Done))))", True),
             (closed, "(Panel (lam x (lam y (Open (Signed x)))))", False)]
    answers = batch(cmd, src, rows)
    if "--oslf" in cmd:
        program = run(cmd, "--transform", src)
        edge = answers[3]["observations"][0]["edges"][0][6:-1]
        assert 'rewrite "Second"' in edge and '(scope (sorts "Person" "Person")' in edge
        out = folder / "release.tcalc"
        for claim, result in [(edge, "checked"), (edge.replace('"Second"', '"First"'), "invalid-witness")]:
            out.write_text(program + f"(check-proof {claim})\n")
            assert run(cmd[:1], "--lang", "tcalc", out).startswith(f"(proof {result} ")
    batch(cmd, "examples/PeerReview.module#Trials", [
        ("(judges (independent ? Kai))", "Mira", True),
        ("(judges (independent ? Mira))", "Mira", False),
    ])
    batch(cmd, "tests/tcalc/local_premises.module#Local", [
        ("(dia (under Confirm (rule Beta)) (is Ready))", "Gate", True),
    ])
    batch(cmd, "tests/tcalc/modules/names/EndSorts.module#Annotated", [
        ("(dia (under Go (rule TossH)) top)", "(Ask Toss)", True),
        ("(dia top)", "(Ask Spare)", False),
    ])
    each = "(dia (under AllOk (rule ZeroOk)) top)"
    results = batch(cmd, "tests/tcalc/modules/gslt/AllOk.module#Scoped", [
        (each, "(Check (bag Zero Zero))", True),
        (each, "(Check (bag Zero (Succ Zero)))", False),
        ("(dia (is Ok))", "(Check (bag))", True),
        (each, "(Check (bag))", False),
        ("(dia (under AllUnder (rule ZeroOk)) top)", "(All (lam c (bag Zero)))", True),
    ])
    assert results[0]["observations"][0]["edges"][0].count('rewrite "ZeroOk"') == 2
    member = "tests/tcalc/member_values.module#"
    go = "(dia (rule Go) top)"
    batch(cmd, member + "Own", [(go, "(bag A B)", True)])
    batch(cmd, member + "Common", [(go, "(Pair (bag A A) B)", True), (go, "(Pair (bag A B) B)", False)])
    for theory in ("Same", "Turned"):
        batch(cmd, f"tests/tcalc/modules/names/SiblingTests.module#{theory}", [
            (go, "(Pair (bag A) (bag B))", True),
            (go, "(Pair (bag B) (bag A))", True),
            (go, "(Pair (bag C) (bag A))", False),
        ])
    for theory in ("TestedTwice", "TestedBelow", "TestedRest", "TestedVoid"):
        batch(cmd, member + theory, [
            (go, "(bag)", True), (go, "(bag A B)", theory in ("TestedBelow", "TestedRest")),
            (go, "(bag (Var (fvar n)))", False), (go, "(bag (Var (fvar k)))", theory != "TestedVoid"),
        ])
    # Void has no inhabitants. A shared parameter is required even if
    # both inputs are empty. A private one needs an actual pair of members.
    values = "tests/tcalc/modules/names/TestedValues.module#"
    for theory in ("Nested", "TwoTests"):
        batch(cmd, values + theory, [
            (go, f"(Pair {left} {right})", theory == "Nested" and "(bag)" in (left, right))
            for left in ("(bag)", "(bag A)") for right in ("(bag)", "(bag B)")])
    batch(cmd, values + "OneTest", [(go, "(bag A)", None)], "work=1")
    # Substitution fills only the second argument. A member can also
    # carry the forbidden name independently of the substituted body.
    batch(cmd, "tests/tcalc/modules/names/TestsOnValues.module#ValueInTestEach", [
        (go, f"(Pair (Two (lam x (lam y (Var {slot})))) (Pair (bag {item}) (Var (fvar {name}))))",
         item == "A" and (slot == "x" or name != "k"))
        for slot in ("x", "y") for name in ("k", "j") for item in ("A", "(Var (fvar k))")])
    batch(cmd, "tests/tcalc/modules/names/SlotsMore.module#DropPair", [
        (go, f"(Two (lam x (lam y (Pair (Var {left}) (Var {right})))))", left == right == "y")
        for left in ("x", "y") for right in ("x", "y")])
    batch(cmd, "tests/tcalc/modules/names/PlacesMore.module#RestTest", [
        (go, "(Lam (lam a (bag (Var a))))", False), (go, "(Lam (lam a (bag)))", True)])
    bad = "tests/tcalc/freshness_scopes.module#Contradiction"
    assert "contains excluded name" in run(cmd, "--transform", bad, ok=False)
    print("Shared and per-member replies, support, path labels and two same-sort binder choices passed")


def collection_arguments(cmd):
    module = "tests/gslt/BatchScopes.module"
    votes, counted = "(bag Ann Bob Ann)", "(bag Ann Ann Bob)"
    read = f"(Read {votes} Bob)"
    ok = f"(dia (under Accept (rule Offer)) (is (Count {counted} Bob)))"
    rows = [
        (ok, read, True), (ok, f"(Read {votes} Ann)", False),
        (ok, "(Read (bag Ann Bob) Bob)", False),
        ("(dia (is (Count (bag) Bob)))", "(Read (bag) Bob)", True),
        (f"(dia (is (Count {counted} Ann)))", f"(Fill (lam x x) {votes})", True),
        ("(dia (is (Count (bag Bob) Ann)))", f"(Fill (lam x (bag Bob)) {votes})", True),
        ("(dia (is (Count (fvar z) Ann)))", "(Fill (lam x x) (fvar z))", True),
        ("(dia (is (Count (bag) Ann)))", "(Fill (lam x x) (fvar z))", False),
        ("(judges (copy ?))", "(lam x x)", True),
        ("(judges (copy ?))", "(lam x (bag))", False),
    ]
    answers = batch(cmd, module, rows)
    edge = answers[0]["observations"][0]["edges"][0]
    assert 'rewrite "Accept"' in edge and 'rewrite "Offer"' in edge
    for bad in ["(Read (vec Ann) Bob)", "(Fill (lam x (bag x)) (bag))", "(Reply (lam x Ann))"]:
        assert "refused" in run(cmd, module, "top", bad, ok=False)
    # The outer bag can be reordered. Each vector inside keeps its own order.
    paths = "(Fill (lam v v) (bag (vec Ann Bob) (vec Ann)))"
    batch(cmd, module + "#Routes", [
        ("(dia (is (Count (bag (vec Ann) (vec Ann Bob)) Ann)))", paths, True),
        ("(dia (is (Count (bag (vec Ann) (vec Bob Ann)) Ann)))", paths, False),
    ])
    # Exchanging two distinct slots matters even though their sorts agree.
    batch(cmd, module + "#Voters", [
        ("(dia (is (Save (set Ann) Bob)))", f"(Select (lam x (lam y {body})) (set Ann Ann) (set Bob))", holds)
        for body, holds in [("x", False), ("y", True), ("(bvar 1)", False), ("(bvar 0)", True)]
    ])
    print("Premise functions receive whole collections, preserving inner order and outer multiplicities")


def dependencies(cmd, folder):
    src = Path("tests/oslf/Dependencies.module")
    pair = "(Both (lam x (lam y (Pair x y))))"
    other = "(Both (lam x (lam y (Pair y x))))"
    ident = "(Abs (lam p p))"
    rows = [
        (f"(dia (rule Swap) (is {other}))", pair, True),
        (f"(dia (rule Swap) (is {pair}))", pair, False),
        (f"(dia (rule Build) (is {pair}))", "Start", True),
        (f"(dia (rule Enter) (is {pair}))", ident, True),
        ("(dia (rule Identity) (is One))", ident, True),
        ("(dia (rule Identity) top)", "(Abs (lam p One))", False),
        ("(dia (rule Eliminate) (is (Abs (lam p (Pair p One)))))", pair, True),
        ("(dia (rule Outer) (is (Abs (lam p (Pair One p)))))", pair, True),
        (f"(dia (rule Inspect) (is {ident}))", "(Abs (lam q (Pair q q)))", True),
        ("(dia (rule Inspect) top)", "(Abs (lam q (Pair q One)))", False),
        (f"(is {other})", "(Both (lam x (lam x (Pair x (bvar 1)))))", True),
        (f"(is {pair})", "(Both (lam x (lam x (Pair x (bvar 1)))))", False),
    ]
    batch(cmd, src, rows)
    batch(cmd, f"{src}#Escape", [
        ("(dia (is (Pair One One)))", "(Abs (lam p One))", True),
        ("(dia top)", ident, False),
        ("(dia top)", "(Abs (lam p (Pair One p)))", False),
    ])
    for name in ("MissingArgument", "Domain", "Dangling"):
        assert "refused" in run(cmd, "--ntt", f"{src}#{name}", ok=False)

    # The tracked field may appear after ordinary data. The same holds
    # for the old world in an extension. Neither port has a fixed index.
    variant = folder / "Reversed.module"
    variant.write_text('''Module Resource {
      Theory Heap() {
        Types { Heap; Cell; Id; Names; Flag; }
        Terms {
          "NoIds" . |- : Names;
          "Add" . p:Id, old:Names |- : Names;
          "Empty" . |- : Cell; "Full" . p:Id |- : Cell;
          "Alive" . |- : Flag;
          "Heap" . cell:Cell, names:Names, tag:Flag |- : Heap;
        }
        Rewrites {
          "Reserve" . w:Names, x:Id, tag:Flag | "Issue"(w,x) |-
             "Heap"("Empty",w,tag) ~> "Heap"("Full"(x),"Add"(x,w),tag);
          "Clear" . w:Names, y:Id, tag:Flag |-
             "Heap"("Full"(y),w,tag) ~> "Heap"("Empty",w,tag);
        }
      }
      theory Heap()
    }''')
    flags = "allocate=Issue"
    info = json.loads(run(cmd, "--ntt", variant, flags))["allocation"]
    assert info["supply_slot"] == info["prior_slot"] == 1
    assert info["sites"] == [{"rule": "Reserve", "opens": []}]
    assert "binder" not in info
    start = "(Heap Empty NoIds Alive)"
    reply, = batch(cmd, variant, [("(dia (dia (dia (built Heap (built Full top) top top))))",
                                    start, True)], flags)
    assert '"new:1"' in reply["observations"][0]["targets"][0]
    initial = variant.read_text()
    for before, after in [('~> "Heap"("Empty",w,tag)', '~> "Heap"("Empty","NoIds",tag)'),
                          ('"Add"(x,w)', '"Add"(x,"NoIds")'),
                          ('"Issue"(w,x)', '"Issue"(w,x), "Issue"(w,x)')]:
        assert before in initial
        variant.write_text(initial.replace(before, after))
        assert "refused" in run(cmd, "--ntt", variant, flags, ok=False)
    print("Lexical dependency order and two independent supply port orders passed")


def ownership(cmd, folder):
    """The same five actions under a scoped name or an explicit supply."""
    scoped = Path("examples/oslf/OwningScope.module")
    explicit = Path("examples/oslf/OwningHO.module")
    good = "(Run (New (lam p (Lend p (lam x (Back x (Write p (Free p Done))))))))"
    indexed = "(Run (New (lam (Lend (bvar 0) (lam (Back (bvar 0) (Write (bvar 1) (Free (bvar 1) Done))))))))"
    shadow = "(Run (New (lam p (New (lam p (Free p Done))))))"
    leak = "(Run (New (lam p Done)))"
    stuck = [f"(Run (New (lam p (Lend p (lam x ({op} p (Back x Done)))))))"
             for op in ("Free", "Write")]

    def must(goal):
        return f"(mu X (or (and (box bot) {goal}) (and (dia top) (box X))))"

    def ask(src, query, term, expect, *flags):
        out = run(cmd, src, query, term, "18", "work=500000", f"expect={expect}", *flags)
        return json.loads(out)

    p, q = "(fvar owner)", "(fvar neighbour)"
    def use(a, b):
        return f"(Run (Lend {a} (lam x (Lend {b} (lam y (Back y (Back x Done)))))))"

    for src, flags in [(scoped, []), (explicit, [ALLOC])]:
        supply = src == explicit
        def start(*processes):
            return f"(World None {bag(*processes)})" if supply else (
                processes[0] if len(processes) == 1 else bag(*processes))

        def complete(*processes):
            post = f"(is {bag(*processes)})"
            return must(f"(built World top {post})" if supply else post)

        image = json.loads(run(cmd, "--ntt", src, *flags))
        if supply:
            sites = image["allocation"]["sites"]
            assert [(s["rule"], s["opens"]) for s in sites] == [
                ("DoNew", ["New"]), ("DoLend", ["Lend"])]
            assert all(s["retains_remainders"] for s in sites)
            assert "binder" not in image["allocation"]
            batch(cmd, src, [("(dia top)", start(good), None)])
        else:
            assert image["structural"]["parallel_closure"] == "retained-remainder"
        finish = complete("(Run Done)")
        clean = ask(src, finish, start(good), "established", *flags)
        assert clean["progress"]["bound"] == 5
        assert clean["input"]["subject"] == start(good)
        for alternate in (indexed, good.replace(" p", " a").replace(" x", " b")):
            other = ask(src, finish, start(alternate), "established", *flags)
            assert clean["observations"] == other["observations"]
        for program in stuck:
            bad = ask(src, finish, start(program), "refuted", *flags)
            assert [s["rule"] for s in bad["path"]["steps"]] == ["DoNew", "DoLend"]
            assert '"Lent"' in bad["path"]["steps"][-1]["to"]
        for program, length in [(leak, 1), (shadow, 3)]:
            bad = ask(src, finish, start(program), "refuted", *flags)
            assert bad["path"]["length"] == length
            term = bad["path"]["steps"][-1]["to"]
            assert term.count('"Owned"') == 1 and '"Done"' in term
            assert ('"Owned" ((Free "Name") "new:0")' if supply else '"Owned" ^0') in term
        two = ask(src, complete("(Run Done)", "(Run Done)"), start(good, good), "established", *flags)
        assert two["progress"]["bound"] == 10
        shared = [f"(Owned {p})", f"(Owned {q})"]
        both = complete(*shared, "(Run Done)", "(Run Done)")
        left = use(p, q)
        ok = ask(src, both, start(*shared, left, left), "established", *flags)
        assert ok["progress"]["bound"] == 8
        dead = ask(src, both, start(*shared, left, use(q, p)), "refuted", *flags)
        assert [s["rule"] for s in dead["path"]["steps"]] == ["DoLend", "DoLend"]

    # Without the scope laws, parallel flattening and the unit still
    # apply. The two unused binders remain visible to the observer.
    noeq = folder / "NoEquations.module"
    begin, _, suffix = scoped.read_text().partition("    Equations {")
    noeq.write_text(begin + "    Rewrites {" + suffix.split("    Rewrites {")[1])
    raw = "(PiNu (lam (PiNu (lam (Run Done)))))"
    ask(noeq, must(f"(is {raw})"), good, "established")
    ask(noeq, must("(is (Run Done))"), good, "refuted")
    noeq.write_text(scoped.read_text().replace('{"Run"(k), ...rest};', '{"Run"(k)};'))
    unsettled = ask(noeq, "(box bot)", "(Run Done)", "suspended")
    assert "structural-coverage" in unsettled["limits"]
    print("Lexical and supplied owners agree on reuse, shadowing, races, early free, illegal writes and leaks")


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
    collection_arguments(command)
    with tempfile.TemporaryDirectory(dir="runtime") as directory:
        variants(command, Path(directory), rows)
        dependencies(command, Path(directory))
        guarded_replies(command, Path(directory))
        ownership(command, Path(directory))
        recursive_calls(command, Path(directory))


if __name__ == "__main__":
    main()
