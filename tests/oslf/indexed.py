"""Dependent telescope formation, instantiation, scoped observations and replay."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from proof import ask, replay
from structural import run

FAMILIES = Path("tests/gslt/IndexedFibre.module")
OPERATIONS = "tests/tcalc/indexed_formation.module#Operations"
STEPS = "tests/tcalc/dependent_steps.module#Dependent"
JUDGMENTS = "tests/tcalc/judgment_telescopes.module#Data"
TRAVERSAL = "tests/tcalc/indexed_traversal.module#Vectors"
PRODUCTS = f"{FAMILIES}#Products"
EXCHANGE = f"{FAMILIES}#Exchange"
BLOCKS = f"{FAMILIES}#Blocks"
SCOPED = "tests/tcalc/sort_scope.module#Scoped"
INFERRED = "tests/tcalc/undeclared_names.module#IndexedUndeclared"
MULTI = "tests/tcalc/modules/ordered/IndexedTransitions.module"


def number(n):
    return "(Succ " * n + "Zero" + ")" * n


def fibres(cmd, folder):
    checked = 0
    for n in range(5):
        d = number(n)
        word = f"(Word Bit {d})"
        for k, expected in ((2 ** n, "established"), (2 ** n + 1, "refuted")):
            ask(cmd, FAMILIES, f"(countOf {k} w {word} top)", "", expected)
            checked += 1
        law = (f"(forall w {word} (exists p (Stamp Bit {d} (var w)) "
               f"(equal (var p) (Signed Bit {d} (var w)))))")
        ask(cmd, FAMILIES, law, "", "established")
        checked += 1
    for a in ("On", "Off"):
        for b in ("On", "Off"):
            ask(cmd, FAMILIES, f"(inhabited (Diagonal {a} {b}) top)", "",
                "established" if a == b else "refuted")
            checked += 1
    singleton = "(Push Bit Zero On (Empty Bit))"
    ask(cmd, FAMILIES, "(typed (Word Bit (Succ Zero)))", singleton, "established")
    ask(cmd, FAMILIES, "(typed (Word Bit Zero))", singleton, "refuted")
    ask(cmd, FAMILIES, "(inhabited (Word Nat (Succ Zero)) top)", "", "established")
    ask(cmd, FAMILIES, "(forall n Nat (exists v (Word Bit (var n)) top))", "", "suspended")
    ask(cmd, FAMILIES, "(forall w (Word Bit (Succ Zero)) top)", "", "suspended", flags=("work=1",))
    for malformed in ("(Push Bit Zero Zero (Empty Bit))", "(Push Bit (Succ Zero) On (Empty Bit))",
                      "(Push Bit Zero On (Empty Nat))", "(Signed Bit Zero (Empty Nat))",
                      "(Word Bit On)", "(Word Bit)", "(Diagonal Zero On)"):
        assert "refused" in run(cmd, FAMILIES, "top", malformed, ok=False)
    for malformed in ("(inhabited Word top)", "(forall x (Word On Zero) top)",
                      "(exists x (Word Bit On) top)", "(countOf 1 w (Word Bit) top)"):
        assert "refused" in run(cmd, "--ask", FAMILIES, malformed, ok=False)
    text = FAMILIES.read_text()
    edited = folder / "Edited.module"
    for old, new in (("Word A (Succ n)", "Word Bit (Succ n)"),
                     ("Word A Zero;", "Word A;"),
                     ("Word A Zero;", "Word A On;"),
                     ("symbol : A", "symbol : Missing"),
                     ("rest : Word A n", "rest : Word A rest"),
                     ("symbol : A", "n : A"),
                     ("symbol : A", "Off : A")):
        edited.write_text(text.replace(old, new))
        assert old in text and "refused" in run(cmd, "--ntt", edited, ok=False)
    print(checked, "finite fibre and repeated-index laws agreed with the independent counts")


def scopes(cmd):
    for query in ("(dia (rule Finish) top)", "(dia:Finish (built:Made built:Zero))",
                  "(dia (typed (Vector Zero)))"):
        ask(cmd, STEPS, query, "(Make Zero)", "established")
    ask(cmd, STEPS, "(dia (typed (Vector (Succ Zero))))", "(Make Zero)", "refuted")
    ask(cmd, STEPS, "(dia (under Go (rule Finish)) top)", "(Close (lam x (Make x)))", "established")
    for term in ("(Close (lam x (Make Zero)))", "(Close (lam x (Made (Succ x))))"):
        assert "refused" in run(cmd, STEPS, "top", term, ok=False)
    cases = (
        ("Read", "(Pick Zero (lam i (Tag i)))", "(Tag Zero)"),
        ("ReadNested", "(PickNested Zero (lam i (lam v v)) (Tag Zero))", "(Tag Zero)"),
        ("RetainBody", "(Retain Zero (lam i (lam v v)))", "(Close Zero (lam v v))"),
    )
    for label, src, dst in cases:
        row = ask(cmd, OPERATIONS, f"(dia (rule {label}) (is {dst}))", src, "established")
        assert '"TaggedValue"' in row["sort"]
    for term in ("(Pick Zero (lam i (Tag Zero)))", "(Retain Zero (lam i (lam v (Tag (Succ i)))))",
                 "(PickNested Zero (lam i (lam v v)) (Tag (Succ Zero)))"):
        assert "refused" in run(cmd, OPERATIONS, "top", term, ok=False)
    ask(cmd, TRAVERSAL, "(dia (rule MapVectorNil) (is (vnil Nat)))",
        "(MapVector Zero Nat Nat (lam i i) (vnil Nat))", "established")
    ask(cmd, TRAVERSAL, "(dia (rule MapVectorCons) top)",
        "(MapVector (Succ Zero) Nat Nat (lam i i) (vcons Zero Nat Zero (vnil Nat)))", "established")
    print("Dependent rule endpoints, nested openings and scoped labels retain their indices")


def judgments(cmd):
    q = "(judges (view Zero ? (Cert Zero (Tag Zero))))"
    good = ask(cmd, JUDGMENTS, q, "(Tag Zero)", "established")
    assert "(derivation " in good["judgment_observations"][0]["report"]
    for bad in ("(Tag (Succ Zero))", "(OtherTag Zero)"):
        ask(cmd, JUDGMENTS, q, bad, "refuted")
        replay(cmd, JUDGMENTS, q, bad, good, accepted=False)
    ask(cmd, JUDGMENTS, "(judges (copied ? (Tag Zero) (Cert Zero (Tag Zero))))", "Zero", "established")
    ask(cmd, JUDGMENTS, "(judges (section ? (lam j (Tag j)) (Tag Zero)))", "Zero", "established")
    q = "(holds:TagValue (lam x (judges:view value:Zero x (value:Cert value:Zero x))))"
    ask(cmd, JUDGMENTS, q, "(Tag Zero)", "established")
    ask(cmd, JUDGMENTS, q, "(Tag (Succ Zero))", "refuted")
    for bad in ("tests/tcalc/judgment_telescopes.module#WrongIndex",
                "tests/tcalc/modules/gslt/refused_inductive_shadowing.module",
                "tests/tcalc/refused_inductive_cross_block_shadow.module",
                "tests/tcalc/modules/gslt/refused_inductives.module"):
        assert "refused" in run(cmd, "--ntt", bad, ok=False)
    print("Dependent judgment outputs and scoped sections preserve their declared dependencies")


def schemes(cmd, folder):
    pair = "(Pair Shade Gate Sun Shut)"
    turned = f"(Turn Shade Gate {pair})"
    image = json.loads(run(cmd, "--ntt", EXCHANGE))
    codes = {s["name"]: s for s in image["sort_codes"]}
    assert codes["Pair"]["code"] != "Pair" and codes["Pair"]["arity"] == 2
    flip = next(r for r in image["rules"] if r["name"] == "Flip")
    assert [(h["path"], h["sort"]) for h in flip["holes"]][1:] == [([2, 2], "$X"), ([2, 3], "$Y")]
    assert next(t for t in image["constructors"] if t["head"] == "Turn")["sort_parameters"] == 2
    ask(cmd, PRODUCTS, "(typed (Pair Shade Gate))", pair, "established")
    ask(cmd, PRODUCTS, "(typed (Pair Gate Shade))", pair, "refuted")
    ask(cmd, PRODUCTS, "(countOf 4 x (Pair Shade Gate) top)", "", "established")
    ask(cmd, PRODUCTS, "(countOf 5 x (Pair Shade Gate) top)", "", "refuted")
    ask(cmd, PRODUCTS, "(countOf 8 x (Pair (Pair Gate Gate) Shade) top)", "", "established")
    ask(cmd, PRODUCTS, "(countOf 9 x (Pair (Pair Gate Gate) Shade) top)", "", "refuted")
    ask(cmd, PRODUCTS, "(exists A Sort (exists v (var A) (equal (var v) (var v))))", "", "established")
    ask(cmd, PRODUCTS, "(exists A Sort (exists v (HashSet (var A)) top))", "", "established")
    ask(cmd, PRODUCTS, "(countOf 4 v (HashSet Gate) top)", "", "established")
    ask(cmd, PRODUCTS, "(countOf 5 v (HashSet Gate) top)", "", "refuted")
    ask(cmd, PRODUCTS, "(inhabited (HashBag Gate) top)", "", "established")
    ask(cmd, PRODUCTS, "(inhabited (Arrow Gate Gate) (body (bound 0)))", "", "established")
    ask(cmd, PRODUCTS, "(forall f (Arrow Gate Gate) (body (bound 0)))", "", "refuted")
    ask(cmd, PRODUCTS, "(countOf 3 f (Arrow Gate Gate) top)", "", "established")
    ask(cmd, PRODUCTS, "(countOf 4 f (Arrow Gate Gate) top)", "", "suspended")
    ask(cmd, PRODUCTS, "(countOf 8 p (Pair (HashSet Gate) Shade) top)", "", "established")
    ask(cmd, PRODUCTS, "(countOf 9 p (Pair (HashSet Gate) Shade) top)", "", "refuted")
    for sort, value in (("(HashSet Gate)", "(set Open Shut)"), ("(Arrow Gate Gate)", "(lam x x)"),
                        ("(Arrow Gate Shade)", "(lam x Sun)"),
                        ("(Arrow (Multi Gate) Gate)", "(@bind 2 (lam x (lam y x)))")):
        ask(cmd, PRODUCTS, f"(typed (Pair {sort} Shade))", f"(Pair {sort} Shade {value} Sun)", "established")
    assert "refused" in run(cmd, PRODUCTS, "top", "(Pair (Arrow Gate Gate) Shade (lam x Sun) Sun)", ok=False)
    ask(cmd, PRODUCTS, "(everyOf Sort top)", "Sun", "suspended")
    ask(cmd, PRODUCTS, "(judges (agrees Shade ? Sun))", "Sun", "established")
    ask(cmd, PRODUCTS, "(judges (agrees Shade ? Sun))", "Moon", "refuted")
    ask(cmd, EXCHANGE, "(dia (rule Flip) (is (Pair Gate Shade Shut Sun)))", turned, "established")
    q = "(dia (rule Admit) (is Open))"
    good = ask(cmd, EXCHANGE, q, "(Both Shade (Pair Shade Shade Sun Sun))", "established")
    unequal = "(Both Shade (Pair Shade Shade Sun Moon))"
    ask(cmd, EXCHANGE, q, unequal, "refuted")
    replay(cmd, EXCHANGE, q, unequal, good, accepted=False)
    ask(cmd, SCOPED, "(dia (rule Pick) (is Red))", "(Any Item (bag (Value Item Red)))", "established")
    ask(cmd, INFERRED, "(judges (least (Succ Zero) ?))", "(First Zero)", "established")
    for bad in ("(Pair Shade Gate Shut Sun)", "(Turn Gate Shade (Pair Shade Gate Sun Shut))",
                "(Pair Shade Sun Sun Sun)", "(Turn Shade (Pair Shade Gate Sun Shut))"):
        assert "refused" in run(cmd, EXCHANGE, "top", bad, ok=False)
    for bad in ("(inhabited Pair top)", "(inhabited (Pair Gate) top)", "(inhabited (Pair Gate Shut) top)",
                "(exists A Shade (exists v (var A) top))"):
        assert "refused" in run(cmd, "--ask", PRODUCTS, bad, ok=False)
    text = FAMILIES.read_text()
    edited = folder / "Edited.module"
    for old, new in (("Pair(A,B);", "Pair(A,A);"), ("Flip[X,Y]", "Flip[X,X]"),
                     ("right:B", "right:Absent"), ("Pair(X,X)", "Pair(X,Gate)"),
                     ("(Turn (Pair x y))", '(Turn "Pair"[X,X](x,y))'),
                     ("agrees(x,y)", "agrees(x,Open)")):
        assert old in text
        edited.write_text(text.replace(old, new))
        assert "refused" in run(cmd, "--ntt", f"{edited}#Exchange", ok=False)
    print("Fresh sort arguments, finite products, guarded firings and inferred indices checked")


def blocks(cmd):
    first = "(Bind (@bind 2 (lam x (lam y (Link x y)))))"
    other = "(Bind (@bind 2 (lam x (lam y (Link y x)))))"
    q = "(built:Bind (@bind 2 (lam p (lam q (built:Link (bound:Key p) (bound:Key q))))))"
    good = ask(cmd, BLOCKS, q, first, "established")
    ask(cmd, BLOCKS, q, other, "refuted")
    replay(cmd, BLOCKS, q, other, good, accepted=False)
    ask(cmd, BLOCKS, "(built:Bind (@bind 0 top:Expr))", first, "refuted")
    ask(cmd, BLOCKS, "(built:Bind (@bind 0 top:Expr))", "(Bind (@bind 0 End))", "established")
    ask(cmd, BLOCKS, "(dia (is End))", "(Bind (@bind 0 End))", "established")
    ask(cmd, BLOCKS, "(atLeast 2 top)", first, "established")
    ask(cmd, BLOCKS, f"(dia (rule Reverse) (is {other}))", first, "established")
    for bad in ("(Bind End)", "(Bind (lam x End))", "(Bind (@bind 2 (lam x End)))",
                "(Bind (@bind 1 (lam x x)))", "(Bind (@bind -1 End))", "(Bind (@bind 99999999 End))",
                "(Pairing (@bind 2 (lam x (lam y (Link x y)))))"):
        assert "refused" in run(cmd, BLOCKS, "top", bad, ok=False)
    for name in ("NestedInstead", "ExtraField", "MixedFields"):
        assert "refused" in run(cmd, "--ntt", f"{MULTI}#{name}", ok=False)
    print("Binder blocks preserve width, swaps and lexical positions under replay")


def declarations(cmd):
    pairs = {
        "short_forms": (("Names", "NamesInFull"), ("Found", "FoundInFull"),
                        ("Handed", "HandedInFull"), ("Signs", "SignsInFull"),
                        ("Several", "EachAlone")),
        "undeclared_names": (("Declared", "Undeclared"), ("IndexedDeclared", "IndexedUndeclared")),
    }
    for module, choices in pairs.items():
        for left, right in choices:
            src = f"tests/tcalc/{module}.module#"
            lhs, rhs = [json.loads(run(cmd, "--ntt", src + name)) for name in (left, right)]
            assert lhs["transform"] == rhs["transform"], (left, right)
    refused = {
        "short_forms": ("MentionedW", "TwoChanges", "ReadLater", "ChangeLost", "NothingHandsOn",
                        "InARewrite", "NoSuchSign", "TwoAlike", "RestBelow"),
        "undeclared_names": ("LateWord", "TwoSorts", "LikeAConstructor", "NoSort", "NoJudgment",
                             "AnotherSort", "TwoParameters", "UsedParameter"),
    }
    for module, names in refused.items():
        for name in names:
            assert "refused" in run(cmd, "--ntt", f"tests/tcalc/{module}.module#{name}", ok=False)
    renamed = "tests/tcalc/judgment_telescopes.module#Relocated"
    ask(cmd, renamed, "(judges (view Origin ? (Cert Origin (Tag Origin))))", "(Tag Origin)", "established")
    ask(cmd, renamed, "(typed (Payload Origin))", "(Tag Origin)", "established")
    assert "refused" in run(cmd, renamed, "(typed (TagValue Origin))", "(Tag Origin)", ok=False)
    print("Inferred scopes and shared parameters agree with fully written declarations")


def functions(cmd, folder):
    source = "tests/tcalc/modules/ordered/FunctionDispatch.module#Earlier"
    q = "(built:Samples (single:Samples (lam x (bound:T x))))"
    ask(cmd, source, q, "(Samples (bag (lam x x)))", "established")
    ask(cmd, source, q, "(Samples (bag (lam x A)))", "refuted")
    assert "refused" in run(cmd, source, "top", "(Samples (bag A))", ok=False)
    path = folder / "Samples.module"
    path.write_text(run(cmd, "--ntt-module", source))
    assert json.loads(run(cmd, "--ntt", path))["theory"] == "Predicates"
    ask(cmd, "tests/tcalc/argument_search.module#Arguments", "(dia (rule ApplyBeta) (is C))",
        "(Apply (lam x x) C)", "established")
    ask(cmd, "tests/tcalc/application_roles.module#Operators", "(dia (rule Substitute) (is (Var A)))",
        "(Send (Lam (lam x (Var x))) A)", "established")
    ask(cmd, "tests/tcalc/modules/names/Functions.module#Declared", "(dia (rule Go) (is (Hold (lam z End))))",
        "(Bind (lam x (Hold (lam y End))))", "established")
    print("Function values retain their arity and scope in applications, substitutions and collections")


def transport(cmd, folder):
    source = f"{FAMILIES}#BoundNames"
    ask(cmd, source, "(dia (is Seed))", "(Unpack A (Pack A Seed))", "established")
    ask(cmd, source, "(typed (Box (Box A)))", "(Any (Box A) (Pack A Seed))", "established")
    ask(cmd, source, "(typed (Box (Box A)))", "(Fixed (Box A) Seed)", "established")
    for bad in ("(Unpack A (Pack (Box A) Seed))", "(Any (Box A) Seed)",
                "(Fixed (Box A) (Pack A Seed))"):
        assert "refused" in run(cmd, source, "top", bad, ok=False)
    ask(cmd, f"{FAMILIES}#IndexAndBinder", "(typed n)", "(S Z)", "established")
    source = f"{FAMILIES}#NewSort"
    for code in ("E", "(Box E)", "(Arrow E E)", "(HashBag E)"):
        ask(cmd, source, f"(dia (is (Pack {code} Seed)))", "Seed", "established", flags=("work=2500",))
    ask(cmd, source, "(atLeast 999 top)", "Seed", "suspended", flags=("work=2500",))
    text = FAMILIES.read_text()
    edited = folder / "Edited.module"
    for old, new in (('y ~> "Pack"[A](y)', "y ~> (Pack y)"),
                     ("x:E |-", "x:Box |-"), ("x : Box(A);", "x : Box;")):
        assert old in text
        edited.write_text(text.replace(old, new))
        assert "refused" in run(cmd, "--ntt", f"{edited}#NewSort", ok=False)
    source = f"{FAMILIES}#ContextSteps"
    ask(cmd, source, "(atLeast 2 top)", "(Pair Start Start)", "established")
    ask(cmd, source, "(dia (under Pair:2 (rule Fire)) top)", "(Pair Start Start)", "established")
    ask(cmd, source, "(dia top)", "(Left Done Start)", "refuted")
    ask(cmd, source, "(dia top)", "(Frame (lam x Start))", "established")
    ask(cmd, "tests/tcalc/short_forms.module#Parts", "(dia (rule Go) (is Zero))",
        "(Image Zero (lam x x))", "established")
    print("Exports preserve names under shadowing, and constructor contexts keep only their selected steps")


def conversions(cmd, folder):
    base = "tests/tcalc/formation_equations.module#Base"
    image = json.loads(run(cmd, "--ntt", base))
    formed = {r["name"]: r for r in image["inferences"] if "formation" in r}
    assert set(formed) == {"SameIndex", "CrossIndex", "Checked", "Cited", "Unlicensed"}
    assert formed["Cited"]["premises"] == 4 and image["coverage"]["equations"] == 0
    assert all(r["formation"] == "Expr" and "declaration" in r for r in formed.values())
    assert '(equation "SameIndex"' not in image["transform"]
    right = "(judges (convertible ? Right Here))"
    good = ask(cmd, base, right, "Left", "established")
    assert '"SameIndex"' in good["judgment_observations"][0]["report"]
    ask(cmd, base, "(holds:Expr (lam x (judges:convertible x value:Right value:Here)))",
        "Left", "established")
    ask(cmd, base, "(is Right)", "Left", "refuted")
    ask(cmd, base, "(judges (convertible ? (Wrap Right) Here))", "(Wrap Left)", "established")
    for at in ("Here", "There"):
        ask(cmd, base, f"(judges (convertible ? Other {at}))", "Left", "refuted")
    reverse = ask(cmd, base, "(judges (convertible ? Left Here))", "Right", "established")
    assert "Advance" in reverse["judgment_observations"][0]["report"]
    cite = "(judges (convertible ? Alias Here))"
    ok = ask(cmd, base, cite, "Left", "established")
    ask(cmd, base, cite, "Right", "refuted")
    edited = folder / "Edited.module"
    src = Path(base.split("#")[0]).read_text()
    edited.write_text(src.replace('permit(i, "End")', 'permit(i, "Start")'))
    ask(cmd, edited, cite, "Left", "refuted")
    replay(cmd, edited, cite, "Left", ok, accepted=False)
    edited.write_text(src.replace('convertible("Right", "Right", "Here")',
                                  'convertible("Right", "Right", "There")'))
    ask(cmd, edited, right, "Left", "refuted")
    replay(cmd, edited, right, "Left", good, accepted=False)
    joined = "tests/tcalc/formation_equations.module#Joined"
    ask(cmd, joined, "(judges (signalEq ? Green Local))", "Red", "established")
    beta = "tests/tcalc/hypothetical_conversion.module#Beta"
    subject = "(App (Lam (lam q q)) Seed)"
    ask(cmd, beta, "(judges (convertible ? Seed Here))", subject, "established")
    ask(cmd, beta, "(is Seed)", subject, "refuted")
    src = "tests/tcalc/indexed_carriers.module#"
    for theory in ("Syntax", "Extended"):
        image = json.loads(run(cmd, "--ntt", src + theory))
        names = [r["name"] for r in image["inferences"]]
        assert [names.count(name) for name in ("Give", "Under", "Grow", "Trim")] == [2, 4, 3, 3]
        assert image["transform"].count('(equation "Trim"') == 1
        for color in ("Red", "Blue", "Green", "Gold"):
            if color == "Gold" and theory != "Extended":
                continue
            want = color == "Red" or (theory == "Extended" and color == "Green")
            ask(cmd, src + theory, f"(judges (conv ? ({color} First First) Here))", "(Blue First)",
                "established" if want else "refuted")
        ask(cmd, src + theory, "(judges (givenItem ?))", "(Blue First)", "established")
        ask(cmd, src + theory, "(judges (givenItem ?))", "(Green First)", "refuted")
    print("Formation checks preserve both endpoints, guards, binder scopes and carrier alternatives")


def vocabulary(cmd, folder):
    for source in (FAMILIES, STEPS, OPERATIONS, JUDGMENTS, TRAVERSAL,
                   PRODUCTS, EXCHANGE, SCOPED, INFERRED, f"{MULTI}#JudgmentFields"):
        image = json.loads(run(cmd, "--ntt", source))
        assert image["indexed_predicates"]["domain"] == "family"
        assert any("telescope" in c for c in image["constructors"])
        path = folder / "Predicates.module"
        path.write_text(run(cmd, "--ntt-module", source))
        assert json.loads(run(cmd, "--ntt", path))["theory"] == "Predicates"
    path.write_text(run(cmd, "--ntt-module", BLOCKS))
    assert json.loads(run(cmd, "--ntt", path))["theory"] == "Predicates"
    term = "(Push Bit Zero On (Empty Bit))"
    q = "(built:Push built:Bit built:Zero (as:Bit built:On) (built:Empty built:Bit))"
    ask(cmd, FAMILIES, q, term, "established")
    ask(cmd, FAMILIES, q.replace("(as:Bit built:On)", "(as:Nat built:Zero)"), term, "refuted")
    assert "refused" in run(cmd, FAMILIES, q, "On", ok=False)
    print("Indexed predicate modules round-trip with the full term sorts in every proof")


def sentences(cmd, folder):
    vocabulary = folder / "Sentences.module"
    word = "(value:Push value:Bit value:Zero (valueAs:Bit value:On) (value:Empty value:Bit))"
    mapped = "(exists:Sort (lam A (exists:AnySubject A (lam x (rel:maps A A (lam y y) x)))))"
    for source, cases in (
        (FAMILIES, [
            ("(countOf:Word 2 value:Bit (value:Succ value:Zero) (lam w (at:Word w top:Word)))", "established"),
            ("(countOf:Word 3 value:Bit (value:Succ value:Zero) (lam w (at:Word w top:Word)))", "refuted"),
            ("(forall:Bit (lam a (exists:Diagonal a a (lam p (equal:Diagonal p (value:Same a))))))", "established"),
            ("(exists:Type (lam A (exists:AnySubject A (lam x (equal:AnySubject x x)))))", "established"),
            (f"(at:Word {word} (typed:Word value:Bit (value:Succ value:Zero)))", "established"),
            (f"(at:Word {word} (typed:Word value:Bit value:Zero))", "refuted"),
            ("(implies:Word value:Bit value:Zero top:Word (typed:Word value:Bit value:Zero))", "established"),
            ("(inhabited:Diagonal value:On value:Off top:Diagonal)", "refuted"),
            ("(forall:Word value:Bit (value:Succ value:Zero) (lam w "
             "(exists:Stamp value:Bit (value:Succ value:Zero) w "
             "(lam s (equal:Stamp s (value:Signed value:Bit (value:Succ value:Zero) w))))))", "established"),
        ]),
        (PRODUCTS, [
            ("(countOf:Pair_ 4 value:Shade value:Gate (lam p (equal:Pair_ p p)))", "established"),
            ("(at:AnySubject (valueAs:Gate value:Open) (typed:AnySubject value:Gate))", "established"),
            ("(countOf:AnySubject 3 (code:Arrow value:Gate value:Gate) (lam f (equal:AnySubject f f)))", "established"),
            ("(countOf:AnySubject 4 (code:Arrow value:Gate value:Gate) (lam f (equal:AnySubject f f)))", "suspended"),
            ("(countOf:AnySubject 4 (code:HashSet value:Gate) (lam s (equal:AnySubject s s)))", "established"),
            ("(countOf:AnySubject 5 (code:HashSet value:Gate) (lam s (equal:AnySubject s s)))", "refuted"),
            ("(forall:Gate (lam g (rel:agrees value:Gate (valueAs:Gate g) (valueAs:Gate g))))", "established"),
            ("(forall:Gate (lam g (at:Gate g (holds:Gate (lam p "
             "(judges:agrees value:Gate (valueAs:Gate g) (valueAs:Gate p)))))))", "established"),
            (mapped, "established"),
        ]),
        (JUDGMENTS, [
            ("(rel:view value:Zero (value:Tag value:Zero) (value:Cert value:Zero (value:Tag value:Zero)))",
             "established"),
            ("(exists:TagValue value:Zero (lam p (rel:view value:Zero p (value:Cert value:Zero p))))", "established"),
            ("(rel:section value:Zero (lam i (value:Tag i)) (value:Tag value:Zero))", "established"),
            ("(rel:section value:Zero (lam i (value:Tag i)) (value:OtherTag value:Zero))", "refuted"),
        ]),
    ):
        vocabulary.write_text(run(cmd, "--ntt-module", source))
        for q, want in cases:
            row = ask(cmd, source, q, "", want)
            assert row["predicate_sort"] == "Sentence"
            assert json.loads(run(cmd, vocabulary, "(typed Sentence)", q))["answer"] == "established"
            if q == mapped:
                plain = "(exists A Sort (exists x (var A) (rel maps (var A) (var A) (lam y y) (var x))))"
                raw = ask(cmd, source, plain, "", want)
                assert row["judgment_observations"] == raw["judgment_observations"]
    for source, q in (
        (FAMILIES, "(inhabited:Word top:Word)"),
        (FAMILIES, "(equal:Word (value:Empty value:Bit) (value:Empty value:Nat))"),
        (FAMILIES, "(exists:Word value:Bit value:Zero (lam p "
                   "(exists:Word value:Bit (value:Succ value:Zero) (lam q (equal:Word p q)))))"),
        (FAMILIES, f"(at:Word {word.replace('valueAs:Bit value:On', 'valueAs:Nat value:Zero')} top:Word)"),
        (PRODUCTS, "(rel:maps value:Gate value:Shade (lam x x) (valueAs:Gate value:Open))"),
        (JUDGMENTS, "(rel:section value:Zero (lam i (value:Tag value:Zero)) (value:Tag value:Zero))"),
        (JUDGMENTS, "(rel:view value:Zero (value:Tag (value:Succ value:Zero)) "
                    "(value:Cert value:Zero (value:Tag value:Zero)))"),
        (JUDGMENTS, "(rel:view value:Zero (value:Tag value:Zero) "
                    "(value:Cert value:Zero (value:OtherTag value:Zero)))"),
    ):
        assert "refused" in run(cmd, "--ask", source, q, ok=False)
    for spelling in ("Arrow", "arrow"):
        term = f"(as ({spelling} Gate Gate) (lam x x))"
        ask(cmd, PRODUCTS, "(typed:AnySubject (code:Arrow value:Gate value:Gate))", term, "established")
        ask(cmd, PRODUCTS, "(typed (arrow Gate Gate))", term, "established")
        ask(cmd, PRODUCTS, "(box bot)", term, "established")
    print("Generated sentences preserve indices, sort arguments, lexical scopes and dependent sections")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("binary", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    cmd = [args.binary.resolve()] + (["--oslf"] if args.host else [])
    with TemporaryDirectory(dir="runtime") as directory:
        fibres(cmd, Path(directory))
        scopes(cmd)
        judgments(cmd)
        schemes(cmd, Path(directory))
        blocks(cmd)
        declarations(cmd)
        functions(cmd, Path(directory))
        transport(cmd, Path(directory))
        conversions(cmd, Path(directory))
        vocabulary(cmd, Path(directory))
        sentences(cmd, Path(directory))


if __name__ == "__main__":
    main()
