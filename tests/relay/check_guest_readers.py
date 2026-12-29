"""Checked source notation, whole-word tokens, lexical resets and receiver ownership."""
from argparse import ArgumentParser
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
WORDS = Path(__file__).with_name("WordRequests.module")
INDEXED = Path(__file__).with_name("IndexedRequests.module")
RULES = ROOT / "tests/langdef/notation/rules.module"


sys.path.insert(0, str(ROOT / "tools"))
from library_spelling import read_forms
from relay_guest_compiler import check_heads


def compiler_heads():
    def equation(path, source):
        [form] = read_forms(source)
        return path, form

    diagonal = equation("a", "(= (f $x $x) x)")
    general = equation("b", "(= (f $y $z) y)")
    check_heads([diagonal, general, equation("b", "(= (f $x $z) z)"),
                 equation("c", '(= (f "$x" "$x") literal)')])
    for collision in (diagonal, equation("b", "(= (f $a $a) other)")):
        try:
            check_heads([diagonal, collision])
        except ValueError:
            continue
        raise AssertionError(collision)


def run(binary, host, work, source, document=None):
    script = work / "driver.metta"
    script.write_text(source)
    argv = [binary, "--lang", host]
    if host == "relay":
        argv.append("--quiet")
        if document:
            argv += ["--relay-text", "source", document]
    else:
        argv += ["--profile", "extended"]
    r = subprocess.run([*argv, script], cwd=ROOT, timeout=120, text=True, capture_output=True)
    if r.returncode or r.stderr:
        raise AssertionError((host, r.returncode, r.stdout[-300:], r.stderr[:200]))
    return r.stdout


def tables(binary, work):
    cases = """!(gslt:token-rule "A" (LCons (lexToken "B" beta) LNil))
!(gslt:token-rule "A" (LCons (lexToken "A" alpha) (LCons (lexToken "B" beta) LNil)))
!(gslt:token-rule "A" (LCons (lexToken "A" alpha) (LCons (lexToken "A" beta) LNil)))
!(gslt:token-rule "A" (LCons (lexToken "A" alpha) (LCons (lexToken "A" alpha) LNil)))
"""
    expected = ["none", "(some alpha)", '(gslt:bad "conflicting token declarations" "A")', "(some alpha)"]
    # Repeated elaboration clauses turn a single input into many
    # identical alternatives before a proof constructor is assembled.
    field = '(scheme:image-code "Type" (tarrow (tbase "A") (tcoll vec (tmulti (tbase "B")))))'
    expected.append('((apply Arrow (LCons (apply "A" LNil) '
                    '(LCons (apply Vec (LCons (apply Multi (LCons (apply "B" LNil) LNil)) LNil)) LNil))))')
    imports = "".join(f'!(import! &self {json.dumps(str(ROOT / "lib" / src))})\n'
                      for src in ("tcalc_gslt_proofs.metta", "gslt/interpretation/checker_signatures.metta",
                                  "gslt/interpretation/articles.metta"))
    request = f'!(article:load article:page {json.dumps(str(WORDS))} "Words" LNil)'
    outputs = []
    for host in ("petta", "he", "relay"):
        if host == "relay":
            probe = cases + f"!(answers:values (reify {field}))\n"
            trace = run(binary, host, work, (ROOT / "lib/relay/gslt_source.metta").read_text() + probe)
            text = run(binary, host, work, """!(import! &self guest)
!(guest:declarations (document:text &source) "Words")""", WORDS)
        else:
            text = run(binary, host, work, imports + cases + f"!(collapse {field})\n" + request)
            trace = "\n".join(text.splitlines()[3:3 + len(expected)])
        wanted = expected if host == "petta" else [f"[{s}]" for s in expected]
        assert trace.splitlines() == wanted, (host, trace[:300])
        tag, = re.finditer(r"\(Declarations 2 0 ", text)
        data, _ = json.JSONDecoder(strict=False).raw_decode(text, tag.end())
        outputs.append(data)
    assert len(set(outputs)) == 1
    assert outputs[0].count("(Token ") == outputs[0].count("(dfa ") == 2
    layouts = []
    for host in ("petta", "he"):
        request = f'!(article:load article:proof-interface {json.dumps(str(INDEXED))} "Mark" LNil)'
        text = run(binary, host, work, imports + request)
        tag, = re.finditer(r"\(Declarations 0 0 ", text)
        data, _ = json.JSONDecoder(strict=False).raw_decode(text, tag.end())
        layouts.append(data)
    assert layouts[0] == layouts[1]
    row = '(congruence "proof:Applied" 0 (Pi "Nat" (i. ("Tag" i))) (body "Nat"))'
    assert row in layouts[0].splitlines(), layouts[0][:500]



def lexical(binary, work):
    source = '''!(import! &self guest)
!(import! &self syntax)
!(bind! &read (guest:book (document:text &source)))
(= (probe $selector)
   (let* (((Book $pick) &read)
          ((Guest $id $v $ask) ($pick $selector))
          ((Guest $id3 $v3 $elsewhere) ($pick (quote (Open "Other"))))
          ((Inferred $id2 $claim $proof) ($ask (quote (Query Infer (copy "ok") 6000))))
          ((ByProof $site $move $args) $proof)
          ($changed (quote (ByProof $site (copy ("proof:Same" "a7")) $args)))
          ($bad (quote (ByProof $site $move ("ok" "bad")))))
     (Reply $claim (== $id $id2)
         (== ($ask (quote (Query (Replay $proof) $claim 6000))) (Checked $id))
         ($ask (quote (Query (Replay $changed) $claim 6000)))
         ($ask (quote (Query (Replay $bad) $claim 6000)))
         ($elsewhere (quote (Query (Replay $proof) $claim 6000)))
         (== ($elsewhere (quote (Query Check (copy "ko" "ko") 6000))) (Checked $id3))
         (map-atom ("a7" "b9" "a" "aa" "a77" "ok" "" "7a") $word
            (car-atom ($ask (quote (Query Check (pass $word) 6000)))))
         (map-atom ("ok" "ko" "ok!" "a7" "") $word
            (car-atom ($ask (quote (Query Infer (copy $word) 6000))))))))
!(probe (quote (Open "Words")))
!(probe (quote (Scoped "Words" ())))
(= (marked $selector)
   (let (Book $pick) &read
     (let (Guest $id $vocab $request) ($pick $selector)
       (map-atom (quote ((Lit "ok") (Lit "ko") ("Lam" (fn x (Seal x))) ("Lam" (fn x (Seal (Lit "ok")))))) $v
         (car-atom ($request (quote (Query Check (pass $v) 6000))))))))
!(marked (quote (Open "Mark")))
!(marked (quote (Scoped "Mark" ())))
!(marked (quote (Scoped "Mark" (("Seal" 0)))))
!(syntax:describe (Vocabulary ()) () (quote ((Token "T" (dfa 0 (0 (97 98 0) (98 99 0)))))))
!(syntax:describe (Vocabulary ()) () (quote ((Token "T" (dfa 0 (0 (99 98 0)))))))
!(syntax:describe (Vocabulary ()) () (quote ((Token "T" (dfa 0 (0 (97 98 1)))))))
!(syntax:describe (Vocabulary ()) () (quote ((Token "T" (dfa 1 (0))))))
!(let (Book $pick) &read ($pick (quote (Compile "Invalid"))))
'''
    *rows, invalid = run(binary, "relay", work, source, WORDS).splitlines()
    result = ('[(Reply (copy "ok" "ok") True True ' + "(Rejected article) " * 3 +
              "True (Checked Checked " + " ".join(["NotDerived"] * 6) +
              ") (Inferred " + " ".join(["NotDerived"] * 4) + "))]")
    assert rows == [result, result.replace("NotDerived", "Rejected"),
                    "[(Checked NotDerived Checked Checked)]",
                    "[(Checked Rejected Checked Checked)]",
                    "[(Checked Rejected Rejected Checked)]", *(["[(Outside declarations)]"] * 4)], rows
    assert invalid.startswith('[(Refused formation "inadmissible token language"') and 'nullable-token' in invalid, invalid


def parser_status(binary, work):
    trace = run(binary, "relay", work, '''!(import! &self reader)
!(reader:single (ParserAcceptedV1 (yes) 0))
!(reader:single (ParserRejectedV1 2 3 wanted))
!(reader:single (ParserIncompleteV1 2 3 work))
!(reader:single (ParserAcceptedV1 (a b) 4))
''')
    assert trace.splitlines() == ["[(Parsed yes)]", "[(Refused parse (ParserRejectedV1 2 3 wanted))]",
                                  "[(Pending parser)]", "[(Refused multiplicity 2)]"], trace


def notation(binary, work):
    # The source contains the same scoped rules written twice. One uses
    # their own notation, the other the explicit names of the operators.
    code = """!(import! &self guest)
!(bind! &book (guest:book (document:text &source)))
!(let* (((Book $ask) &book)
        ((Compiled $n $m $t) ($ask (quote (Compile "Written"))))
        ((Compiled $n2 $m2 $t2) ($ask (quote (Compile "Spelled"))))
        ($input (quote (focus "Expr"
                  (e. ("App" ("Lam" ("Type") (x. ("Lam" ("Type") (y. x)))) ("Type")))
                  (r. (@ (answer (@apply r unit)))))))
        ($query (source:write metta (Source (Record $input))))
        ($trace (transform:outcomes (str:concat $t $query) "outcomes=answer"))
        ($answers (filter-atom $trace $row (== (car-atom $row) outcome))))
   (Checked (== $t $t2) (== $n $n2) (== $m $m2) $answers))
!(let (Book $ask) &book ($ask (quote (Compile "Unfinished"))))
"""
    reply, failure = run(binary, "relay", work, code, RULES).splitlines()
    assert re.fullmatch(r'\[\(Checked True True True \(\(outcome \(answer \("Lam" \("Type"\) \(\w+\. \("Type"\)\)\)\)\)\)\)\]', reply), reply[:300]
    number, row = next((i, line) for i, line in enumerate(RULES.read_text().splitlines(), 1)
                       if "NoBody" in line)
    position = f'(note:line {number}) (note:column {row.index("~>") + 1}) (note:found "~")'
    assert failure.startswith("[(Refused formation ") and position in failure, failure[:450]


def indices(binary, work):
    # The same operation may change its declared result tag. A received
    # proof fixes the exact term, even when another representative can be
    # derived separately through the source equation.
    code = """!(import! &self guest)
!(bind! &read (guest:book (document:text &source)))
!(bind! &s0 (quote ("Vector" ("Nat") ("Zero"))))
!(bind! &s1 (quote ("Vector" ("Nat") ("Succ" ("Zero")))))
!(bind! &s (sorts &s0 &s1))
!(bind! &z (quote ("Nil" ("Nat"))))
!(bind! &o (quote ("Cons" ("Nat") ("Zero") ("Zero") ("Nil" ("Nat")))))
!(bind! &a (quote ("Cons" ("Nat") ("ZeroAlias") ("Zero") ("Nil" ("Nat")))))
!(bind! &b (quote ("Cons" ("Nat") ("Succ" ("Zero")) ("Zero") ("Nil" ("Nat")))))
(= (probe $mode)
   (let* (((Book $pick) &read)
          ((Guest $id $v $ask) ($pick $mode))
          ($found ($ask (Proof Find &s &z ~> &o 10000))))
     (case $found
       (((Proved $key $w)
         (Result (== $id $key)
           (== ($ask (Proof (Replay $w) &s &z ~> &o 10000)) (Checked $id))
           ($ask (Proof (Replay $w) &s &z ~> &a 10000))
           (car-atom ($ask (Proof Find &s &z ~> &a 10000)))
           (car-atom ($ask (Proof Find &s1 &a = &o 10000)))
           ($ask (Proof Find &s &z ~> &b 10000))
           ($ask (Proof Find &s0 &z ~> &o 10000))
           (car-atom ($ask (Proof Find &s &z ~> &o 1)))))
        ($bad $bad)))))
!(probe (quote (Open "Families")))
!(probe (quote (Scoped "Families" ())))
"""
    rows = run(binary, "relay", work, code, ROOT / "tests/tcalc/indexed_formation.module").splitlines()
    result = ('[(Result True True (Rejected witness) Proved Proved '
              '(Rejected (Scope Proof 1 ("Vector" ("Nat") ("Succ" ("Zero"))))) '
              '(Rejected (Scope Proof 1 ("Vector" ("Nat") ("Zero")))) Pending)]')
    assert rows == [result, result], rows


def judgments(binary, work):
    # The Any clause also matches ill-sorted data syntactically. Only
    # formation at the complete, instantiated telescope can exclude it.
    # A legitimate renamed abstraction must still replay, and a valid
    # but different nested proof must fail at this particular goal.
    code = '''!(import! &self guest)
!(bind! &read (guest:book (document:text &source)))
!(bind! &mark (let (Book $ask) &read ($ask (quote (Prepare "Mark")))))
(= (probe $selector)
   (let* (((Prepared $pick) &mark)
          ((Guest $id $v $ask) ($pick $selector))
          ((Inferred $_ $claim $receipt) ($ask (quote (Query Infer (mark Z) 6000))))
          ((Evidence $_1 $_2 $child $_3) ($ask (quote (Query Explain (covered Z (Mk Z)) 6000))))
          ((ByProof $key $data $args) $child)
          ($changed (quote (ByProof $key (covered ("proof:Covered" ("proof:Mark" ("S" ("Z"))))) $args)))
          ($injected (quote (ByProof $key (covered ("proof:Covered" (@apply (x. x) ("proof:Mark" ("Z"))))) $args)))
          ((Inferred $_4 $func $abs) ($ask (quote (Query Infer (tagger Z) 6000))))
          ((Evidence $_5 $_6 $opened $_7) ($ask (quote (Query Explain (applied (fn n (Mk n))) 6000))))
          ((ByProof $owner $body $arguments) $opened)
          ($different (quote (ByProof $owner (applied ("proof:Applied" (x. ("Mk" ("Z"))))) $arguments)))
          ($renamed (quote (ByProof $owner (applied ("proof:Applied" (q. ("Mk" q)))) $arguments))))
     (Probe $claim
       (== ($ask (quote (Query (Replay $receipt) $claim 6000))) (Checked $id))
       (== ($ask (quote (Query (Replay $child) (covered Z (Mk Z)) 6000))) (Checked $id))
       ($ask (quote (Query (Replay $changed) (covered Z (Mk Z)) 6000)))
       ($ask (quote (Query (Replay $injected) (covered Z (Mk Z)) 6000)))
       (== $func (quote (tagger Z (fn n (Mk n)))))
       (== ($ask (quote (Query (Replay $abs) $func 6000))) (Checked $id))
       (== ($ask (quote (Query (Replay $renamed) (applied (fn j (Mk j))) 6000))) (Checked $id))
       ($ask (quote (Query (Replay $different) (applied (fn j (Mk j))) 6000)))
       (map-atom (quote ((tagged Z (Mk Z) "ok") (tagged Z (Mk Z) "ko") (tagged Z (Mk (S Z)) "ok")))
           $word (car-atom ($ask (quote (Query Explain $word 6000)))))
       (map-atom (quote ((any Z (Mk Z)) (any (S Z) (Alt (S Z))) (any Z (Alt (S Z)))
                         (any Z Z) (any (Mk Z) (Mk (Mk Z))) (plain (S Z)) (plain (Mk Z))
                         (applied (fn x (Mk Z))) (applied (fn x (Mk x))) (covered Z (Alt Z))))
          $question (car-atom ($ask (quote (Query Check $question 6000)))))
       (car-atom ($ask (quote (Query Check (any Z (Mk Z)) 1))))
       (car-atom ($ask (quote (Query (Replay $child) (covered Z (Mk Z)) 1))))
       (car-atom ($ask (quote (Query Infer (plain Z (Mk Z)) 6000)))))))
!(probe Open)
!(probe (quote (Scoped ())))
(= (reset $resets)
   (let* (((Prepared $pick) &mark)
          ($selected ($pick (quote (Scoped $resets)))))
     (case $selected
       (((Guest $id $v $ask)
         (let* (($x (quote (Bind (fn n (Mk n)))))
                ($y (quote (Bind (fn m (Alt m))))))
            (Probe
               (car-atom ($ask (quote (Query Check (applied (fn n (Mk n))) 6000))))
               (car-atom ($ask (quote (Query Explain (plain $x) 6000))))
               (car-atom ($ask (quote (Query Check (plain $y) 6000))))
               (car-atom ($ask (quote (Query Infer (tagger Z) 6000))))
               (car-atom ($ask (quote (Proof Find "Nat" $x = $x 6000)))))))
        ($other $other)))))
!(reset (quote (("Bind" 0))))
!(reset (quote (("Mk" 0))))
!(reset (quote (("Bind" 1))))
!(reset (quote (("Mk" 0) ("Mk" 0))))
'''
    reply = run(binary, "relay", work, code, INDEXED).splitlines()
    expected = []
    for bad in ("NotDerived", "Rejected"):
        expected.append(
            "[(Probe (mark Z (Mk Z)) True True (Rejected article) (Rejected article) "
            f"True True True (Rejected article) (Evidence {bad} {bad}) "
            f"(Checked Checked {bad} {bad} {bad} Checked {bad} {bad} Checked NotDerived) "
            "Pending Pending Outside)]")
    expected.extend(["[(Probe Checked Evidence Checked Inferred Proved)]",
                     "[(Probe Rejected Rejected Checked Rejected Rejected)]",
                     "[(Outside resets)]", "[(Outside resets)]"])
    assert reply == expected, reply


def builders(binary, work):
    # The file compiler and the in-memory service select exactly the
    # same executable images. The bundle contains both exact catalog
    # keys and entries resolved using the ordinary .module suffix.
    base = ROOT / "tests/module_values"
    sources = {
        "BindingValues": ['"BindingCopy"', '"BindingWeaken"', '"BindingReference"', '"BindingWeakenRenamed"'],
        "RewriteBundles": ['("Arithmetic" "Naturals")'],
        "ComposedDerived": ['""'],
        "OrderedRealizations": ['("Ordered" "Naturals")'],
    }
    files = {name: base / f"{name}.module" for name in sources}
    files["OrderedRealizations"] = ROOT / "tests/ordered_module/OrderedRealizations.module"
    library = f'(LCons {json.dumps(str(base))} LNil)'
    text = f'!(import! &self {json.dumps(str(ROOT / "lib/tcalc_gslt_transform.metta"))})\n'
    for name, entries in sources.items():
        path = files[name]
        for selector in entries:
            text += f'!(gslt:compile-transform {json.dumps(str(path))} {selector} {library})\n'

    def images(output):
        decoder = json.JSONDecoder(strict=False)
        return [(int(m[1]), int(m[2]), decoder.raw_decode(output, m.end())[0])
                for m in re.finditer(r"\(Compiled (\d+) (\d+) ", output)]

    paired = [images(run(binary, host, work, text)) for host in ("petta", "he")]
    names = ("BindingValues", "RewriteBundles", "DerivedSubstitution.module", "DerivedTuples.module")
    docs = "(" + " ".join(
        f'({json.dumps(name)} {json.dumps((base / name).with_suffix(".module").read_text())})'
        for name in names) + ")"
    probe = '''!(bind! &x (quote ("Lam" (fn i ("Ref" i)))))
!(bind! &copy (quote ("Lam" (fn i ("Pair" ("Ref" i) ("Ref" i))))))
!(bind! &outer (quote ("Lam" (fn i ("Lam" (fn j ("Ref" i)))))))
!(bind! &inner (quote ("Lam" (fn i ("Lam" (fn j ("Ref" j)))))))
!(bind! &zero (quote ("Lam" (fn i ("Zero")))))
(= (probe $name $sort $from $to $wrong)
   (let (Book $ask) &book
     (case ($ask (quote (Open $name)))
       (((Guest $id $v $f)
         (case ($f (quote (Proof Find $sort $from ~> $to 6000)))
            (((Proved $key $p)
              (Result $name (== $id $key)
                 (== ($f (quote (Proof (Replay $p) $sort $from ~> $to 6000))) (Checked $id))
                 (car-atom ($f (quote (Proof (Replay $p) $sort $from ~> $wrong 6000))))
                 (car-atom ($f (quote (Proof Find $sort $from ~> $wrong 6000))))
                 (car-atom ($f (quote (Proof Find $sort $from ~> $to 1))))))
             ($bad $bad))))
        ($bad $bad)))))
'''
    arithmetic = '"Nat" (quote (NatAdd NatZ (NatS NatZ))) (quote (NatS NatZ)) NatZ'
    questions = {
        "BindingValues": '''!(probe "BindingCopy" "Expr" &x &copy &zero)
!(probe "BindingWeaken" "Expr" &x &outer &inner)
!(probe "BindingReference" "Expr" &x &zero &outer)
!(probe "BindingWeakenRenamed" "Expr" (quote ("Abs" (fn x ("Ref" x))))
    (quote ("Abs" (fn x ("Abs" (fn z ("Ref" x)))))) (quote ("Abs" (fn x ("Abs" (fn z ("Ref" z)))))))
''',
        "RewriteBundles": f'!(probe (quote ("Arithmetic" "Naturals")) {arithmetic})\n',
        "ComposedDerived": f'!(probe "" "Expr" &x &outer &inner)\n!(probe "" {arithmetic})\n',
        "OrderedRealizations": '''!(probe (quote ("Ordered" "Naturals")) "Nat"
     (quote (NatAdd NatZ NatZ)) NatZ (quote (NatS (NatS NatZ))))
!(probe (quote ("Ordered" "Naturals")) "Nat"
     (quote (NatAdd NatZ NatZ)) (quote (NatS NatZ)) (quote (NatS (NatS NatZ))))
''',
    }
    relay = []
    for name, entries in sources.items():
        source = "!(import! &self guest)\n"
        document = '(document:text &source)'
        if name in ("ComposedDerived", "OrderedRealizations"):
            source += f'!(bind! &docs (quote {docs}))\n'
            document = f"(Bundle {document} &docs)"
        source += f"!(bind! &book (guest:book {document}))\n"
        source += "".join('!(let (Book $ask) &book ($ask (quote (Compile ' + sel + '))))\n' for sel in entries)
        output = run(binary, "relay", work, source + probe + questions[name], files[name])
        relay.extend(images(output))
        rows = [r for r in output.splitlines() if not r.startswith("[(Compiled ")]
        expected = entries * (2 if name in ("ComposedDerived", "OrderedRealizations") else 1)
        assert rows == [f'[(Result {sel} True True Rejected NotDerived Pending)]' for sel in expected], rows
    assert len(relay) == sum(map(len, sources.values())) and paired[0] == paired[1] == relay


def builder_limits(binary, work):
    # This file really exists relative to the working directory. Its
    # contents are not in the supplied bundle.
    source = r'''!(import! &self guest)
!(guest:compile (document:text &source) "")
!(guest:compile (Bundle (document:text &source) (("RewriteBundles" "bad"))) "")
!(guest:compile (Bundle (document:text &source) (("RewriteBundles" "bad") ("RewriteBundles" "other"))) "")
!(guest:compile "import BindingWeaken from \"tests/module_values/BindingValues.module\" Module NoDisk { Theory Root() { BindingWeaken() } theory Root() }" "")
'''
    base = ROOT / "tests/module_values"
    assert (base / "BindingValues.module").is_file()
    rows = run(binary, "relay", work, source, base / "ComposedDerived.module").splitlines()
    error = '[(Refused formation "an import of a module file that is not available" "{}")]'
    assert rows == [error.format("RewriteBundles"),
                    '[(Refused formation "an imported module has no declaration reading" "RewriteBundles")]',
                    "[(Outside documents)]", error.format("tests/module_values/BindingValues.module")], rows

    # A missing transport cannot authorize extrusion or capture.
    source = '''!(import! &self guest)
!(bind! &read (guest:book (document:text &source)))
!(let (Book $ask) &read ($ask (quote (Compile "BindingEscape"))))
!(let (Book $ask) &read ($ask (quote (Compile "BindingCapture"))))
'''
    rows = run(binary, "relay", work, source, base / "BindingValues.module").splitlines()
    assert rows == ['[(Compile "BindingEscape")]', '[(Compile "BindingCapture")]'], rows

    # Both grammars accept the text. A failure during formation belongs
    # to the selected grammar and cannot trigger reinterpretation.
    source = r'''!(import! &self guest)
!(import! &self reader)
!(import! &self langdef)
!(bind! &s "Module Damaged { Theory Bad() { Empty Exports { E; } Terms { A . E ::= \"a\"; } Rewrites { \"Dead\" . x:E |- \"Missing\"(x) ~> x; } } }")
(= (test $label)
 (let* (($p (langdef:load-baked-parser $label))
        ($out (reader:unique $p &s)) ($_ (langdef:close-parser $p)))
   (car-atom $out)))
!(test "gslt-module-reader")
!(test "module-core-reader")
!(guest:compile &s "Bad")
'''
    rows = run(binary, "relay", work, source).splitlines()
    assert rows == ["[Parsed]", "[Parsed]",
                    '[(Refused formation "the sorts in this rewrite do not fit, or a name in it has none" "Dead")]'], rows
    grammar = (ROOT / "lib/relay_guest_grammar.metta").read_text()
    probe = '!(guest:module-value "book" (ParserIncompleteV1 12 20 "parser work"))'
    assert run(binary, "relay", work, grammar + probe).strip() == "[(Pending parser)]"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    b = parser.parse_args().binary.resolve(strict=True)
    compiler_heads()
    with TemporaryDirectory() as folder:
        work = Path(folder)
        tables(b, work)
        lexical(b, work)
        parser_status(b, work)
        notation(b, work)
        indices(b, work)
        judgments(b, work)
        builders(b, work)
        builder_limits(b, work)
    print("PASS: three-host token and module readers, concrete binders, indexed steps, dependent proofs and closed imports")


if __name__ == "__main__":
    main()
