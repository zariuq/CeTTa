#!/usr/bin/env python3
"""Check public import boundaries and the scoped operations shared by both compilers."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
HE_WRAPPER = Path(__file__).resolve().with_name("he_engine.py")

# Each component uses its own layer and the ones below it. Reading a module
# interleaves scope, presentation and formation, and a question about a family
# can itself be an observation, so those share a layer.
LAYERS = (("syntax",), ("binding", "presentation", "formation"), ("compilation",), ("execution", "petta"),
          ("interpretation",), ("families", "observations"))

# These clients import PeTTa's live-space transaction library (tcalc §9).
TRANSACTIONAL = {"cek", "cek_must", "cek_occurrences", "dispatch", "dispatch_world",
                 "local_words", "logic", "profile", "resolve"}

# HE takes these operands as data, so a call written there stays in the result.
KEPT = {"format-args": (2,),
        **dict.fromkeys(("cons-atom", "union-atom", "intersection-atom", "subtraction-atom", "foldl-atom"), (1, 2)),
        **dict.fromkeys(("car-atom", "cdr-atom", "decons-atom", "size-atom", "index-atom", "map-atom", "filter-atom",
                         "unique-atom", "repr", "get-metatype", "get-type"), (1,))}
EVALUATED = {*KEPT, "if", "case", "let", "let*", "==", "+", "-", "*", "/", "<", ">", "<=", ">=", "and", "or", "not",
             "collapse", "superpose", "is-ground"}

# These results follow from the slot and occurrence rules. No other evaluator
# supplies the expected result, including the second dialect.
PLAIN = '(grule "F" "T" LNil (tbase "T") bare)'
INSTANCE = '(grule (instantiated "F" LNil) "U" LNil (tbase "U") bare)'
DECLARATIONS = f'(gslt:index-terms (LCons {PLAIN} (LCons {INSTANCE} LNil)))'
READ = (
    ('(gslt:sites support LNil LNil (lambda (some "z") '
     '(apply invoke (LCons (fvar "p") (LCons (fvar "z") (LCons (fvar "y") LNil))))))',
     '(LCons (site "p" explicit (LCons 0 (LCons 0 LNil)) LNil) '
     '(LCons (site "y" support (LCons 0 (LCons 2 LNil)) (LCons (some "z") LNil)) LNil))'),
    ('(gslt:spine-occurrences implicit LNil 2 '
     '(subst (apply invoke (LCons (fvar "p") (LCons (fvar "x") LNil))) (fvar "y")))',
     '(LCons (spine "p" implicit (LCons 0 (LCons 0 LNil)) 0) '
     '(LCons (spine "x" implicit (LCons 0 (LCons 1 LNil)) 3) '
     '(LCons (spine "y" implicit (LCons 1 LNil) 2) LNil)))'),
    # A call opens the variables of its fields. Each keeps the binders of its own field.
    ('(place:arguments 0 LNil 0 (LCons (fvar "x") (LCons (lambda (some "a") (fvar "q")) LNil)))',
     '(LCons (place:at "x" LNil answer) '
     '(LCons (place:at "q" (LCons (place:slot (some "a") (place:origin (place:argument 0 1) (LCons 0 LNil) 0)) LNil) '
     'answer) LNil))'),
    ('(gslt:edit-pattern EraseHints 0 (sort-pi "n" T (mlambda "bad" LNil (fvar "x"))))',
     '(gslt:bad "invalid-mlambda-arity" "mlambda arity must be a non-negative integer")'),
    ('(gslt:edit-pattern (InstantiateFormals (LCons "x" LNil) (LCons (bvar 0) LNil)) 0 '
     '(mlambda 2 LNil (coll vec (LCons (fvar "x") LNil) (some "r"))))',
     '(mlambda 2 LNil (coll vec (LCons (bvar 2) LNil) (some "r")))'),
    (f'(gslt:rules-of-label "F" {DECLARATIONS})', f'(LCons {PLAIN} LNil)'),
    (f'(gslt:rules-of-label (instantiated "F" LNil) {DECLARATIONS})', f'(LCons {INSTANCE} LNil)'),
    ('(logic:unify (sort-pi "n" (LVar X 0) (bvar 0)) (sort-pi "k" A (bvar 0)) LNil 2)',
     '(OkS (LCons (Bind X A) LNil) 2)'),
    ('(logic:unify (sort-pi "n" A (LVar X 0)) (sort-pi "k" A (bvar 0)) LNil 2)', 'Fail'),
    ('(logic:unify (LVar X 0) (sort-pi "k" A (bvar 0)) LNil 2)',
     '(OkS (LCons (Bind X (sort-pi "k" A (bvar 0))) LNil) 2)'),
    ('(logic:walk-deep (LCons (Bind 0 (Eigen 1 1)) LNil) (sort-pi "n" A (LVar 0 2)))',
     '(sort-pi "n" A (Eigen 1 1))'),
    ('(logic:check-bind 0 0 (sort-pi "n" A (Eigen 1 1)) LNil 2)', 'Fail'),
    ('(logic:is-ground LNil (sort-pi "n" (LVar 0 0) (bvar 0)))', 'False'),
    ('(logic:open-bvar 0 (bvar 0) (lambda none (bvar 1)))', '(lambda none (bvar 1))'),
    ('(gslt:same-type (tbase (sort-pi "n" A (bvar 0))) (tbase (sort-pi "k" A (bvar 0))))', 'True'),
    ('(gslt:same-type (tbase "Expr") (tbase "Level"))', 'False'),
    ('(gslt:same-type (tbase (apply "F" (LCons (lambda (some "x") (bvar 0)) LNil))) '
     '(tbase (apply "F" (LCons (lambda (some "y") (bvar 0)) LNil))))', 'True'),
    ('(gslt:same-type (tbase (lambda none (bvar 0))) (tbase (lambda none (bvar 1))))', 'False'),
    ('(gslt:parameterized-constructor "C" LNil (LbnfAstListV1 Params () LNil) (tcoll vec (tbase "T")))',
     '(Declared (grule "C" "Vec" LNil (scheme LNil (tcoll vec (tbase "T"))) bare) False)'),
    ('(gslt:edit-pattern (ReadNotation (LCons (definition "Use" (LCons "x" LNil) '
     '(lambda none (fvar "x"))) LNil)) 0 (apply "Use" (LCons (bvar 0) LNil)))', '(lambda none (bvar 1))'),
    ('(gslt:kinded-rests (apply "C" (LCons (coll bag LNil (some "b")) '
     '(LCons (coll vec LNil (some "v")) (LCons (coll bag LNil (some "b")) LNil)))))',
     '(LCons ("v" vec) (LCons ("b" bag) (LCons ("b" bag) LNil)))'),
    ('(gslt:dedup (LCons 1 (LCons 1.0 LNil)))', '(LCons 1 LNil)'),
    ('(gslt:erase (mlambda 2 (LCons "a" (LCons "b" LNil)) (bvar 0)))','(mlambda 2 LNil (bvar 0))'),
    ('(gslt:capture-depth "x" 0 (subst (mlambda 2 LNil (fvar "x")) (fvar "x")))', '(some 3)'),
    ('(gslt:capture-depth "x" 0 (subst (bvar 0) (fvar "x")))', '(some 0)'),
    ('(gslt:lift-pattern 0 -1 (lambda none (bvar 1)))', '(gslt:bad "shift-underflow" 1)'),
    ('(gslt:lift-pattern 0 -1 (sort-pi "n" (bvar 2) (bvar 1)))', '(gslt:bad "shift-underflow" 1)'),
    ('(gslt:lift-pattern 0 -1 (sort-pi "n" (bvar 2) (bvar 2)))', '(sort-pi "n" (bvar 1) (bvar 1))'),
    ('(gslt:lift-type 0 -1 (tpi "n" (tbase "T") (tbase (apply "F" (LCons (bvar 1) LNil)))))',
     '(gslt:bad "shift-underflow" 1)'),
    ('(gslt:lift-pattern 0 1 (sort-pi "n" (bvar 0) (apply "F" (LCons (bvar 0) (LCons (bvar 1) LNil)))))',
     '(sort-pi "n" (bvar 1) (apply "F" (LCons (bvar 0) (LCons (bvar 2) LNil))))'),
    ('(gslt:str-map-get (gslt:str-map-build (LCons ("a" 1) (LCons ((instantiated "F" LNil) 2) '
     '(LCons ("a" 3) LNil)))) "a")', '(LCons 1 (LCons 3 LNil))'),
)
FORMATION = (
    ('(gslt:close-abstraction-sort (single (some "i")) 1 (tbase "T") (tbase (apply "F" (LCons (bvar 0) LNil))))',
     '(tpi "i" (tbase "T") (tbase (apply "F" (LCons (bvar 0) LNil))))'),
    ('(gslt:close-abstraction-sort (single none) 1 (tbase "T") (tbase (apply "F" (LCons (bvar 1) LNil))))',
     '(tarrow (tbase "T") (tbase (apply "F" (LCons (bvar 0) LNil))))'),
    ('(gslt:close-abstraction-sort multi 2 (tbase "T") '
     '(tpi "n" (tbase "T") (tbase (apply "F" (LCons (bvar 3) LNil)))))',
     '(tarrow (tmulti (tbase "T")) (tpi "n" (tbase "T") (tbase (apply "F" (LCons (bvar 1) LNil)))))'),
)
# Read the entire source independently in each dialect. The binders
# exchange positions on the right, and the same k occurs in the premise.
EXCHANGE = """(step one)
(native-binder lam)
(transform "Exchange" (take (focus "Proc" (scope. ("Start" (@apply $k scope) ("Nu" (x. ("Nu" (y. (@apply $p scope y x))))))) $resume)) (make (* (@ (lookup-row (row "Allowed" (sorts "Proc") (scope. (tuple (@apply $k scope)))) (@apply $resume (scope. ("Result" ("Nu" (y. ("Nu" (x. (@apply $p scope y x)))))))))))))
(transform "reading.supply" (take (lookup-row (row $j $s $p) $k)) (read (row $j $s $p)) (make (* $k)))
"""
# The same module as numbered steps of a proof.
EXCHANGE_PROOF = """(step one)
(native-binder lam)
(result-sort "Start" "Proc")
(congruence "Start" 0 "Proc")
(congruence "Start" 1 "Proc")
(result-sort "Key" "Proc")
(result-sort "Result" "Proc")
(congruence "Result" 0 "Proc")
(result-sort "Nu" "Proc")
(congruence "Nu" 0 (Arrow "Name" "Proc") (body "Name"))
(result-sort "Out" "Proc")
(congruence "Out" 0 "Name")
(congruence "Out" 1 "Name")
(rewrite "Exchange" (at "Proc" ("Start" $k ("Nu" (x. ("Nu" (y. (@apply $p y x)))))) ~> ("Result" ("Nu" (y. ("Nu" (x. (@apply $p y x)))))) (when (relation "Allowed" (sorts "Proc") $k))))
(object-signature)
"""
COMPILATION = (
    # Refusals have a preorder. A field in a tuple may itself be the
    # operator =, even though its suffix would be an ill-formed call.
    ('(gslt:bad-in (prove S A = B))', 'none'),
    ('(gslt:bad-in (LCons (prove S A = (gslt:bad first X)) '
     '(LCons (gslt:bad second Y) LNil)))', '(some (gslt:bad first X))'),
    ('(gslt:bad-in (gslt:bad outer (gslt:bad inner X)))',
     '(some (gslt:bad outer (gslt:bad inner X)))'),
    ('(gslt:bad-in (LCons () (LCons (lambda (some "z") (bvar 0)) LNil)))', 'none'),
    ('(gslt:bad-in ((gslt:bad head X) (gslt:bad field Y)))', '(some (gslt:bad head X))'),
    ('(gslt:bad-in (gslt:bad (gslt:bad nested X)))', '(some (gslt:bad nested X))'),
    ('(gslt:logical-library (LCons "/" LNil))', '(".")'),
    (f'(gslt:inference-pattern {DECLARATIONS} LNil (fvar "F"))', '(apply "F" LNil)'),
    (f'(gslt:inference-pattern {DECLARATIONS} (LCons ("F" (tbase "T")) LNil) (fvar "F"))',
     '(fvar "F")'),
    (f'(gslt:inference-pattern {DECLARATIONS} LNil (fvar "unknown"))', '(fvar "unknown")'),
    (f'(gslt:inference-pattern {DECLARATIONS} LNil (fvar (instantiated "F" LNil)))',
     '(apply (instantiated "F" LNil) LNil)'),
    # A non-nullary overload can come first. Preserve the binder and
    # resolve only the free occurrence in its body.
    ('(gslt:inference-pattern (gslt:index-terms (LCons '
     '(grule "F" "T" (LCons (psimple "x" (tbase "T")) LNil) none bare) '
     f'(LCons {PLAIN} LNil))) LNil (lambda (some "z") (apply "Pair" '
     '(LCons (bvar 0) (LCons (fvar "F") LNil)))))',
     '(lambda (some "z") (apply "Pair" (LCons (bvar 0) (LCons (apply "F" LNil) LNil))))'),
    ('(let (Compiled 2 0 $program) (gslt:compile-transform '
     '"tests/tcalc/modules/gslt/GuardedPermutingRule.module" "" LNil) '
     f'(== $program {json.dumps(EXCHANGE)}))', 'True'),
    ('(let (Compiled 1 0 $program) (gslt:compile-inferences '
     '"tests/tcalc/modules/gslt/GuardedPermutingRule.module" "" LNil) '
     f'(== $program {json.dumps(EXCHANGE_PROOF)}))', 'True'),
)
FRAME = (
    ('(gslt:context-port (LCons (ContextPort (repr "Box") 0 (some (tbase "T"))) LNil) "Box" 0)', 'False'),
    ('(gslt:context-body (LCons (ContextPort (repr "Box") 0 (some (tbase "T"))) LNil) "Box" 0)', 'True'),
    ('(gslt:context-body (LCons (ContextPort (repr "Box") 0 (some (tbase "T"))) LNil) "Box" 1)', 'False'),
)
# An ordinary user function evaluates its arguments. In HE, cons-atom,
# repr and a formatting tuple can otherwise preserve unevaluated calls.
TRANSPORT = (
    # A proof port and a child position have different meanings. Check
    # every answer so a second dispatch cannot hide behind the first.
    ('(collapse (gslt:walk-port (MapPorts gslt:reading-argument) (judgment 1)))',
     '((Pair (judgment 1) (MapPorts gslt:reading-argument)))'),
    ('(collapse (gslt:walk-port (LinkPorts (LCons (judgment 4) LNil) LNil LNil 1 LNil) (judgment 1)))',
     '((Pair (judgment 1) (LinkPorts (LCons (judgment 4) LNil) LNil LNil 2 (LCons (judgment 4) LNil))))'),
    ('(collapse (gslt:visit-index none 3))', '(2)'),
    ('(collapse (tcalc:rule-classes "(step one)"))', '((RuleClasses ()))'),
    ('(gslt:closed-data ((a) (b) ()))', 'True'),
    ('(gslt:closed-data ((a) ($x (b))))', 'False'),
    ('(gslt:tagged tuple (LCons (a 1) (LCons (a 1) LNil)))', '(tuple (a 1) (a 1))'),
    ('(gslt:tagged arguments (LCons function (LCons (s 0) LNil)))', '(arguments function (s 0))'),
    ('(gslt:binder-form ("Seed"))', 'none'),
    ('(gslt:alpha-canon LNil (x. (y. ("Pair" x y))))', '(lam (lam ("Pair" ^1 ^0)))'),
    ('(gslt:alpha-canon LNil (x. (x. ("Pair" x x))))', '(lam (lam ("Pair" ^0 ^0)))'),
    # A bound variable may have the name of an operation.
    ('(gslt:alpha-eq (first. ("S" first max)) (x. ("S" x max)))', 'True'),
    ('(gslt:alpha-eq (first. ("S" first)) (first. ("S" "first")))', 'False'),
    ('(gslt:alpha-canon LNil (not. ("S" not)))', '(lam ("S" ^0))'),
    ('(gslt:apply-binders (max. ("S" max)) (LCons ("A") LNil))', '(some ("S" ("A")))'),
    ('(gslt:stage-sort (gslt:interp-empty) (sorts "Nat" ("Ticket" ("Zero"))))',
     '(sorts "Nat" ("Ticket" ("Zero")))'),
)
IMAGES = (
    ('(gslt:rule-parents 5 (parents 1 4 1))', '(parents 6 9 6)'),
    ('(gslt:discharge-use (LCons x (LCons y LNil)) LNil '
     '(each-at bag (hypothesis 2) (hypothesis 1)))', '(each-proof y x)'),
    ('(gslt:rigid-arguments 3)', '(^2 ^1 ^0)'),
    # A rewrite is asked for in its direction, an equation in both.
    ('(== (classes:write-row "R" 2 drewrite (Operands "Term" ("P") ("Q") (LCons (requires ("Mark")) LNil))) ' +
     json.dumps('(transform "2.R" (take (drewrite "Term" ("P") ("Q") (requires ("Mark")))) (make))\n') + ')', 'True'),
    ('(== (classes:write-row "R" 2 dequation (Operands "Term" ("P") ("Q") LNil)) ' +
     json.dumps('(transform "2.R" (take (dequation "Term" ("P") ("Q"))) (make))\n'
                '(transform "3.R" (take (dequation "Term" ("Q") ("P"))) (make))\n') + ')', 'True'),
)
FAMILY = (
    ('(case (gslt:with-relation-providers "(step one)\\n" '
     '(LCons (relation-step "mark" (sorts "Nat" ("Ticket" ("Zero"))) '
     '(from "Nat" 0) (to ("Ticket" ("Zero")) 1)) LNil)) (((Ok $body) True) ($_ False)))', 'True'),
    ('(ind:chosen (diagram (stages root) (arrows) (cone root (routes (word)))) (legs (via)) root)',
     '(Ok LNil)'),
    ('(ind:chosen (diagram (stages root) (arrows) (cone root (routes (word)))) (legs (via)) absent)',
     '(TransportPending representative absent)'),
    ('(gslt:stage-profile 150000 presentation)', '"budget=150000,internal=presentation"'),
    # The fields after the sort of an equation start with its sign or a term.
    ('(fam:sample (prove "Term" ("A") = ("B")) 0)', '(prove "Term" ("A") = ("B"))'),
    ('(classes:applications (prove "Term" ("A") = ("B")) "budget=100")',
     '(Ok (prove "Term" ("A") = ("B")))'),
    ('(gslt:formal-use "x" (prove "Term" ("A") = ((Free "Term") "x")))', 'True'),
    ('(gslt:formal-use "x" (prove "Term" ("A") = ("x")))', 'False'),
    # A refusal under a binder comes back to the caller.
    ('(gslt:one-step-image (x. (y. (unreadable))))', '(TransportPending proper-step-image (unreadable))'),
    ('(let (Ok (fixed (diagram $stages $edges $cone)) '
     '(together (between (at $a "Term" $start) (at $b "Term" $end)) (judgment-at (at $c $claim)))) '
     '(gslt:read-family "examples/TwoVisits.module" "Visits" "after") '
     '(check (== $a $b) (== $b $c) '
     '(== $start ("Under" (x. ("Under" (y. ("Pair" ("Request" x y) ("Request" x y))))))) '
     '(== $claim (finish ("Request" ("Seed") ("Seed")) ("Done" ("Seed") ("Seed"))))))',
     '(check True True True True)'),
    ('(case (gslt:check-transform-cone (diagram (stages $x) (arrows) '
     '(cone $x (routes (word)))) LNil 1500) '
     '(((gslt:invalid "expected a ground diagram" $d) True) ($_ False)))', 'True'),
)

DEMAND = (
    # Beta has one coverage obligation. Building its check must keep each
    # generated transform inert even when the host can execute that head.
    ('(let (gslt:language $lang) (gslt:read-module-in by-kind '
     '"tests/tcalc/modules/control/CallByValue.module" "" LNil) '
     '(case (gslt:run-checks LNil $lang) '
     '(((Checks LNil (LCons (vpeak "Beta" "" "Term" $point) LNil) LNil LNil) True) ($_ False))))',
     'True'),
    ('(gslt:var-depths 0 (lambda none (subst (fvar "a") '
     '(coll vec (LCons (fvar "b") LNil) (some "c")))))',
     '(LCons ("a" 1) (LCons ("b" 2) (LCons ("c" 2) LNil)))'),
    ('(gslt:apply-labels (apply "f" (LCons (apply "g" LNil) (LCons (apply "f" LNil) LNil))) LNil)',
     '(LCons "g" (LCons "f" LNil))'),
    ('(gslt:size-of (subst (mlambda 2 LNil (apply "f" (LCons (fvar "x") LNil))) (bvar 0)))', '4'),
)
DIRECT = (
    ('(gslt:type-atom (tpi "x" (tbase "T") (tcoll vec (tbase (apply "F" (LCons (bvar 0) LNil))))))',
     '(Pi "T" (x. (Vec ("F" x))))'),
)
BINDING = (
    ('(ast:shift 0 -1 (lambda (some "a") (bvar 1)))','(AST:Fault "shift-underflow" 1)'),
    ('(ast:shift 0 -1 (lambda (some "a") (bvar 2)))','(lambda (some "a") (bvar 1))'),
    ('(ast:shift 0 -1 (lambda (some "a") (bvar 0)))','(lambda (some "a") (bvar 0))'),
    ('(ast:shift 0 -1 (mlambda 2 LNil (bvar 2)))','(AST:Fault "shift-underflow" 2)'),
    ('(ast:shift 0 -1 (subst (bvar 1) (fvar "x")))','(AST:Fault "shift-underflow" 1)'),
    ('(ast:dedup-fast (LCons 1 (LCons 1.0 LNil)))','(LCons 1 LNil)'),
)


def slot_cases():
    """Each hole has a known depth. Compute the expected slot arithmetically."""
    contexts = (
        ('(lambda none {})', 1),
        ('(mlambda 2 LNil {})', 2),
        ('(subst {} (fvar "v"))', 1),
        ('(subst (fvar "body") {})', 0),
        ('(coll vec (LCons {} LNil) (some "tail"))', 0),
        ('(lambda none (mlambda 2 LNil (subst {} (fvar "v"))))', 4),
        ('(sort-pi "n" {} (bvar 0))', 0),
        ('(sort-pi "n" T (sort-arrow T {}))', 1),
    )
    for context, depth in contexts:
        # Keep one more slot fixed outside the displayed binders.
        cut = depth + 1
        for index in range(cut - 1, cut + 3):
            term = context.format(f"(bvar {index})")
            captured = cut <= index < cut + 2
            result = context.format(f"(bvar {index if index < cut else index - 2})")
            for operation, fault in (("gslt:lift-pattern", "gslt:bad"), ("ast:shift", "AST:Fault")):
                if operation == "ast:shift" and context.startswith("(sort-pi"):
                    continue  # These sorts are an extension of the compiler.
                expected = f'({fault} "shift-underflow" {index})' if captured else result
                yield f"({operation} 1 -2 {term})", expected
        # The free variable of a replacement remains free after opening.
        term = context.format(f"(bvar {depth})")
        result = context.format(f'(apply "F" (LCons (bvar {depth}) LNil))')
        value = '(apply "F" (LCons (bvar 0) LNil))'
        yield f"(logic:open-bvar 0 {value} {term})", result
        if not context.startswith("(sort-pi"):
            yield f"(ast:open 0 {value} {term})", result


def check(binary, lang, flags, module, tests, *, also=()):
    imports = [f'!(import! &self {name})' for name in (module, *also)]
    code = [*imports, *('!' + call for call, _ in tests)]
    # The HE wrapper accepts PeTTa spelling and normalizes HE's answers.
    # An explicit --lang he bypasses that conversion and its call log.
    wrapped = binary == HE_WRAPPER
    command = [binary] if wrapped else [binary, "--lang", lang]
    output = subprocess.run([*command, *flags, "-e", "\n".join(code)], cwd=ROOT,
                            check=True, capture_output=True, text=True)
    expected = [v for _, v in tests]
    if lang == "he" and not wrapped:
        expected = ["[()]"] * len(imports) + ["[" + v + "]" for v in expected]
    else:
        expected = ["true"] * len(imports) + [v.replace('False', 'false').replace('True', 'true') for v in expected]
    rows = output.stdout.splitlines()
    if len(rows) != len(code):
        raise AssertionError((imports, lang, flags, f"{len(rows)} answers to {len(code)} questions", output.stdout, output.stderr))
    for call, got, wanted in zip(code, rows, expected, strict=True):
        if got != wanted:
            raise AssertionError((imports, lang, flags, call, got, wanted))


# Rules that share a name across imports, plain and read with notation.
PROGRAMS = (("rule_origins.module", "()"), ("rule_origins.module", '((definition "First" ("x" "y") "x"))'))


def check_programs(binary):
    """Both dialects write the same program for a module."""
    fixtures = ROOT / "tests/tcalc"
    for module, notation in PROGRAMS:
        with tempfile.TemporaryDirectory() as folder:
            written = []
            for lang in ("he", "petta"):
                program = Path(folder) / lang
                source = json.dumps(str(fixtures / module))
                code = f'''!(import! &self "lib/tcalc_gslt_transform.metta")
!(case (gslt:compile-transform-using-notation {source} "" LNil {notation})
   (((Compiled $rules $frames $text) (fs:write {json.dumps(str(program))} $text)) ($refused $refused)))'''
                direct = program.with_suffix(".direct")
                if notation == "()":
                    code += f'''
!(let* (((gslt:language $lang) (gslt:read-module-in by-sort {source} "" LNil))
        ((Compiled $_rules $_frames $text) (gslt:transform-language $lang)))
   (fs:write {json.dumps(str(direct))} $text))'''
                subprocess.run([binary, "--lang", lang, "-e", code],
                               cwd=ROOT, check=True, capture_output=True)
                written.append(program.read_text(encoding="utf-8") if program.exists() else None)
                if notation == "()" and direct.read_text(encoding="utf-8") != written[-1]:
                    raise AssertionError((module, lang, "the language and module compile differently"))
        if not written[1] or written[0] != written[1]:
            raise AssertionError((module, notation, "the dialects write different programs"))
        print(module, notation, "compiles to the same program in both dialects", flush=True)


def expressions(text):
    """Read the top-level expressions of a source file as nested lists."""
    stack = [[]]
    for token in re.findall(r';[^\n]*|"(?:[^"\\]|\\.)*"|[()]|[^\s();"]+', text):
        if token == "(":
            stack.append([])
        elif token == ")":
            closed = stack.pop()
            stack[-1].append(closed)
        elif not token.startswith(";"):
            stack[-1].append(token)
    return stack[0]


def heads(term):
    """Every head symbol in a term."""
    if isinstance(term, list) and term:
        if isinstance(term[0], str):
            yield term[0]
        for field in term:
            yield from heads(field)


def patterns(term):
    """The parts of a case, let or let* that take data apart."""
    match term:
        case ["case", _, [*branches]] | ["let*", [*branches], _]:
            return [branch[0] for branch in branches if isinstance(branch, list) and branch]
        case ["let", pattern, _, _]:
            return [pattern]
    return []


def variables(term):
    """Every named variable in a term."""
    if isinstance(term, str):
        return {term} if term.startswith("$") and term != "$_" else set()
    return set().union(*map(variables, term))


def left_bound(term):
    """The names that a value leaves bound once it is computed.

    An equation has one set of variables, so what a branch or a let inside the
    value binds keeps its value afterwards. A branch that answers its own
    variable leaves it equal to the answer, so testing it again is harmless.
    What the body of a fold or a map binds stays inside.
    """
    match term:
        case ["quote" | "collapse" | "map-atom" | "filter-atom" | "foldl-atom", *_]:
            return set()
        case ["case", value, [*branches]]:
            names = left_bound(value)
            for branch in branches:
                if isinstance(branch, list) and len(branch) == 2 and branch[0] != branch[1]:
                    names |= variables(branch[0]) | left_bound(branch[1])
            return names
        case ["let", pattern, value, body]:
            return variables(pattern) | left_bound(value) | left_bound(body)
        case ["let*", [*steps], body]:
            return left_bound(body).union(*(variables(step[0]) | left_bound(step[1])
                                            for step in steps if isinstance(step, list) and len(step) == 2))
        case [*fields]:
            return set().union(*map(left_bound, fields))
    return set()


def closed_branches(term, bound):
    """The case branches made of one variable that already has a value.

    Such a branch compares instead of catching every other answer, so an
    unexpected answer is lost.
    """
    match term:
        case ["case", value, [*branches]]:
            yield from closed_branches(value, bound)
            bound = bound | left_bound(value)
            for branch in branches:
                if isinstance(branch, list) and len(branch) == 2:
                    if isinstance(branch[0], str) and branch[0] in bound:
                        yield branch[0]
                    yield from closed_branches(branch[1], bound | variables(branch[0]))
        case ["let", pattern, value, body]:
            yield from closed_branches(value, bound)
            yield from closed_branches(body, bound | variables(pattern) | left_bound(value))
        case ["let*", [*steps], body]:
            for step in steps:
                if isinstance(step, list) and len(step) == 2:
                    yield from closed_branches(step[1], bound)
                    bound = bound | variables(step[0]) | left_bound(step[1])
            yield from closed_branches(body, bound)
        case [*fields]:
            for field in fields:
                yield from closed_branches(field, bound)


def check_operations(files):
    """Require a definition for every operation, no higher than its use.

    MeTTa leaves an undefined operation in place as data, so its caller
    silently loses the answer. A head that some pattern takes apart is data.
    HE does the same to a call in an operand that it keeps as data, and its
    case sees the quote that PeTTa drops.
    """
    # The documented answer for a family whose alternatives remain open.
    defined, data, used, kept, closed = {}, {"gslt:pending"}, {}, [], []
    sources = {path: expressions(path.read_text(encoding="utf-8")) for path in files}
    operands = dict(KEPT)
    for forms in sources.values():
        for form in forms:
            match form:
                case [":", name, ["->", *fields, _]]:
                    operands[name] = [i for i, field in enumerate(fields, 1) if field in ("Atom", "Expression")]

    def visit(term, path):
        if isinstance(term, list) and term:
            for pattern in patterns(term):
                data.update(heads(pattern))
            if term[0] == "gslt:catalog" and path == ROOT / "lib/gslt/presentation/reader.metta":
                # The native module reader consumes this data constructor.
                # Its four fields are the view, root, files and library.
                if len(term) != 5:
                    raise AssertionError(("malformed module catalog", term))
            elif isinstance(term[0], str):
                used.setdefault(term[0], set()).add(path)
                kept.extend((path.name, term[0], name) for i in operands.get(term[0], ())
                            for name in heads(term[i] if i < len(term) else None))
            # Each alternative of a written tuple is evaluated, a call in its place is not.
            if term[0] == "superpose" and isinstance(term[1], list) and term[1] and isinstance(term[1][0], str):
                kept.append((path.name, "superpose", term[1][0]))
            if term[0] == "case" and list(heads(term[1]))[:1] == ["quote"]:
                kept.append((path.name, "case", "quote"))
            for field in term:
                visit(field, path)

    for path, forms in sources.items():
        for form in forms:
            match form:
                case ["=", [head, *fields], body]:
                    while isinstance(head, list):
                        head = head[0]
                    defined.setdefault(head, set()).add(path)
                    data.update(h for field in fields for h in heads(field))
                    visit(body, path)
                    closed.extend((path.name, head, name) for name in closed_branches(body, variables(fields)))
    # The native reader takes these forms apart.
    data.update(re.findall(r'form\(\w+,\s*"([^"]+)"', (ROOT / "native/gslt/cetta_parser.c").read_text(encoding="utf-8")))
    # The native runner and the other libraries own the remaining namespaces.
    owned = {name.split(":")[0] for name in defined if ":" in name} - {"tcalc"}
    lost = {name: sorted(p.name for p in paths) for name, paths in used.items()
            if ":" in name and name.split(":")[0] in owned and name not in defined.keys() | data}
    if lost:
        raise AssertionError(("undefined compiler operations", lost))

    # A name with a namespace that nothing here defines or takes apart is a call of another library.
    held = sorted({row for row in kept if row[2] in defined.keys() | EVALUATED or row[1] == "case"
                   or ":" in row[2] and row[2] not in defined.keys() | data})
    if held:
        raise AssertionError(("HE keeps these calls as data", held))
    if closed:
        raise AssertionError(("a branch for every other answer uses a bound variable", closed))

    layer = {component: i for i, group in enumerate(LAYERS) for component in group}
    def height(path):
        # What a dialect says of itself lies below all of them.
        return 0 if path.stem == "gslt_dialect" else layer.get(path.parent.name, len(LAYERS))
    crossing = sorted((name, path.name, min(defined[name], key=height).name)
                      for name in used.keys() & defined.keys() for path in used[name]
                      if min(map(height, defined[name])) > height(path))
    if crossing:
        raise AssertionError(("operations defined above their use", crossing))


def check_dependencies(entries):
    """Catch missing compiler heads that would silently remain unevaluated.

    Several modules can extend one head. Check presence here and the
    dispatch of individual patterns with the executable cases.
    """
    # A program that imports an entry uses the compiler and is no part of it.
    # Neither is a text that a language's definition runs with in Relay: the
    # names of its judgments come from the definition.
    used = {f"(import! &self (library {entry.stem}))" for entry in entries}
    bodies = {path for path in (ROOT / "lib/gslt").rglob("*.metta") if not path.stem.endswith("_in_relay")
              and not any(line in path.read_text(encoding="utf-8") for line in used)}
    check_operations(sorted(bodies.union(entries)))
    files = bodies.union(entries)
    imports, defines, calls = {}, {}, {}
    for path in files:
        text = path.read_text(encoding="utf-8")
        paths = re.findall(r'^!\(import! &self "([^"]+)"', text, re.M)
        libraries = re.findall(r'^!\(import! &self \(library (\w+)\)\)', text, re.M)
        imports[path] = {*((path.parent / x).resolve() for x in paths), *(ROOT / "lib" / (x + ".metta") for x in libraries)} & files
        code = re.sub(r'(?m);.*$|"(?:[^"\\]|\\.)*"', '', text)
        defines[path] = set(re.findall(r"^\(=\s+\(([^\s()]+)", code, re.M))
        calls[path] = set(re.findall(r"\(([^\s()]+)", code))
    owned = set.union(*defines.values())
    reached = set()
    for entry in entries:
        closure, pending = set(), [entry]
        while pending:
            path = pending.pop()
            if path not in closure:
                closure.add(path)
                pending.extend(imports[path])
        reached.update(closure)
        needed = owned.intersection(set.union(*(calls[p] for p in closure)))
        missing = needed.difference(*(defines[p] for p in closure))
        if missing:
            raise AssertionError((entry.name, "missing definitions", sorted(missing)))
    if bodies - reached:
        raise AssertionError(("unreachable compiler files", sorted(bodies - reached)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path, nargs="?")
    requested = parser.parse_args().cetta.resolve(strict=True)
    # Live transaction imports and the independent PeTTa comparison
    # always belong to PeTTa, even in a run driven by the HE wrapper.
    native = Path(os.environ["CETTA_ENGINE"]).resolve(strict=True) if requested == HE_WRAPPER else requested
    modules = sorted((ROOT / "lib").glob("tcalc_gslt*.metta"))
    check_dependencies(modules + [ROOT / "lib" / name for name in ("gslt_dialect.metta", "gslt_petta.metta", "gslt_programs.metta")])
    for name in ("tcalc_gslt", "tcalc_gslt_read", "tcalc_gslt_transform", "tcalc_gslt_family"):
        if ROOT / "lib" / (name + ".metta") not in modules:
            raise FileNotFoundError(name)
    for lang in ("he", "petta"):
        binary = requested if lang == "he" else native
        for flags in ([], ["--profile","extended"]):
            check(binary, lang, flags, "(library lib_ast)", BINDING)
            # Duplicate registrations turn one answer into two in HE.
            demand, family = '"lib/tcalc_gslt.metta"', '"lib/tcalc_gslt_family.metta"'
            for first, second in ((demand, family), (family, demand)):
                check(binary, lang, flags, first, TRANSPORT, also=(second,))
            selected = [p for p in modules if lang == "petta" or
                        p.stem.removeprefix("tcalc_gslt_") not in TRANSACTIONAL]
            for path in selected:
                tests = ()
                if path.stem in ("tcalc_gslt_read", "tcalc_gslt", "tcalc_gslt_transform", "tcalc_gslt_family"):
                    tests = READ
                if path.stem == "tcalc_gslt":
                    tests += DEMAND
                if path.stem == "tcalc_gslt_read":
                    tests += tuple(slot_cases())
                if path.stem in ("tcalc_gslt_formation", "tcalc_gslt_transform"):
                    tests += FORMATION
                if path.stem in ("tcalc_gslt_transform", "tcalc_gslt_family"):
                    tests += DIRECT
                if path.stem == "tcalc_gslt_transform":
                    tests += COMPILATION
                if path.stem == "tcalc_gslt_theory_maps":
                    tests += FRAME + IMAGES
                if path.stem == "tcalc_gslt_transport":
                    tests += TRANSPORT
                if path.stem == "tcalc_gslt_family":
                    tests += FAMILY
                check(binary, lang, flags, f'"lib/{path.name}"', tests)
            print(lang, flags, len(selected), "imports and scoped compiler operations passed", flush=True)
    check_programs(native)


if __name__ == "__main__":
    main()
