#!/usr/bin/env python3
"""Compare .dk sources read by the CeTTa GSLT and issued in a live session with stock Dedukti.

Stock Dedukti means its commit b828866 (11 November 2026) or a later one. Release 2.7 cannot read `require`, and it
computes wrongly if a variable of a rule stands twice below a binder."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
BASE = "A : Type. a : A. private secret : A. def captured : A -> A. [] captured _ --> ?_1.\n"
CASES = {
    "Identity": ("require Base. thm id (x : Base.A) : Base.A := x. #ASSERT id Base.a : Base.A.", "accept"),
    "CapturedImport": ("require Base. #ASSERT Base.captured Base.a == Base.a.", "accept"),
    "Dependent": ("A : Type. P : A -> Type. thm pick (x : A) (y : P x) : P x := y. "
                  "#ASSERT pick : x : A -> P x -> P x.", "accept"),
    "Shadow": ("A : Type. B : Type. thm last (x : A) (x : B) : B := x.", "accept"),
    "WrongShadow": ("A : Type. B : Type. thm last (x : A) (x : B) : A := x.", "invalid"),
    "Implicit": ("A : Type. thm id : A -> A := x => x. def copy := id. #ASSERT copy == id.", "accept"),
    "Comment": ("A (; (; nested ;) ignored : Type. ;) : Type. {|x(;y|} : A. #ASSERT {|x(;y|} : A.", "accept"),
    "OpenComment": ("A : Type. (; (; closed only once ;)", "parse"),
    "MissingImport": ("require Missing. A : Type.", "invalid"),
    "PrivateImport": ("require Base. #ASSERT Base.secret : Base.A.", "invalid"),
    "RuleGroup": ("A : Type. a : A. b : A. def f : A -> A. "
                  "[] f a --> a [] f b --> a. #ASSERT f b == a.", "accept"),
    "RuleOrder": ("A : Type. a : A. B : A -> Type. pair : y : A -> B y -> A. "
                  "def choose : y : A -> B y -> A. [v : B u,u : A] choose u v --> pair u v. "
                  "b : B a. #ASSERT choose a b == pair a b.", "accept"),
    "WrongRule": ("A : Type. a : A. B : Type. b : B. def f : A -> A. [x] f x --> b.", "invalid"),
    "BadAssertion": ("A : Type. a : A. b : A. #ASSERT a == b.", "invalid"),
    "BadNegativeEquality": ("A : Type. a : A. #ASSERTNOT missing == a.", "invalid"),
    "FalseCheck": ("A : Type. B : Type. a : A. #CHECK a : B. #ASSERT a : A.", "accept"),
    "NamedConstraint": ("A : Type. P : A -> Type. a : A. p : P a. def keep : x : A -> P x -> P x. "
                        "[x] keep x p --> p. #ASSERT keep a p == p.", "accept"),
    "JokerConstraint": ("A : Type. P : A -> Type. a : A. p : P a. def keep : x : A -> P x -> P x. "
                        "[] keep _ p --> p. #ASSERT keep a p == p.", "accept"),
    "JokerReference": ("A : Type. a : A. def f : A -> A. [] f _ --> ?_1. #ASSERT f a == a.", "accept"),
    "TwoJokers": ("A : Type. a : A. b : A. def pick : A -> A -> A. [] pick _ _ --> ?_2. "
                  "#ASSERT pick a b == b. #ASSERTNOT pick a b == a.", "accept"),
    "LexicalUnderNegation": ("A : Type. #ASSERTNOT é.x : A.", "parse"),
    "BetaPattern": ("A : Type. def f : A -> A. [x] f ((z => z) x) --> x.", "invalid"),
    "Malformed": ("def no : := Type.", "parse"),
    # What a rewrite rule may state: its head, and what its patterns determine.
    "ConstructorHead": ("A : Type. a : A. s : A -> A. [x] s x --> a.", "invalid"),
    "LooseVariable": ("A : Type. def f : A -> A. [x, y] f x --> y.", "invalid"),
    "WrongAnnotation": ("A : Type. B : Type. def f : A -> A. [x : B] f x --> x.", "invalid"),
    "RepeatedVariable": ("A : Type. a : A. b : A. def id : A -> A := x : A => x. def f : A -> A -> A. "
                         "[x] f x x --> x. #ASSERT f (id a) a == a. #ASSERTNOT f a b == a.", "accept"),
    "ConstructorFamily": ("A : Type. a : A. F : A -> Type. Q : A -> Type. p : F a. q : Q a. "
                          "def via : x : A -> F x -> Q x. [x] via x p --> q. #ASSERT via a p == q.", "accept"),
    "InjectiveFamily": ("A : Type. a : A. injective F : A -> Type. Q : A -> Type. p : F a. q : Q a. "
                        "def via : x : A -> F x -> Q x. [x] via x p --> q. #ASSERT via a p == q.", "accept"),
    "DefinableFamily": ("A : Type. a : A. def F : A -> Type. Q : A -> Type. p : F a. q : Q a. "
                        "def via : x : A -> F x -> Q x. [x] via x p --> q.", "invalid"),
    # A pattern that no typed term matches still says nothing about the type of the right side.
    "ImpossiblePattern": ("Nat : Type. Z : Nat. S : Nat -> Nat. Vec : Nat -> Type. v : Vec Z. A : Type. B : Type. "
                          "b : B. def f : Nat -> Vec (S Z) -> A. [n] f n v --> b.", "invalid"),
    "CyclicPattern": ("Nat : Type. S : Nat -> Nat. Eq : Nat -> Nat -> Type. r : n : Nat -> Eq n (S n). A : Type. "
                      "B : Type. b : B. def f : n : Nat -> Eq n n -> A. [n] f n (r n) --> b.", "invalid"),
    # Declarations.
    "SortAsValue": ("def k := Type.", "invalid"),
    "LargeProduct": ("id : (A : Type -> A -> A).", "invalid"),
    "OpaqueTheorem": ("A : Type. a : A. thm t : A := a. #ASSERT t == a.", "invalid"),
    "DeclaredTwice": ("A : Type. A : Type.", "invalid"),
    "UnnamedParameter": ("A : Type. f (_ : A) : Type.", "accept"),
    "InjectiveValue": ("A : Type. B : Type. injective F : A -> Type := x : A => B.", "parse"),
    "TwoKeywords": ("A : Type. a : A. def thm c : A := a.", "parse"),
    # Conversion. Both sides of an equation need a type, and the same one.
    "Powers": ("T : Type. def N : Type := (T -> T) -> T -> T. def two : N := f : (T -> T) => x : T => f (f x). "
               "def times : N -> N -> N := m : N => n : N => f : (T -> T) => x : T => m (n f) x. "
               "def four : N := times two two. def eight : N := times two four. "
               "#ASSERT times four eight == times two (times two (times two (times two two))). "
               "#ASSERTNOT times four eight == times eight eight.", "accept"),
    "SameDomain": ("A : Type. def B : Type := A. #ASSERT (x : A => x) == (x : B => x).", "accept"),
    "OtherDomain": ("A : Type. B : Type. #ASSERT (x : A => x) == (x : B => x).", "invalid"),
    "OtherDomainDenied": ("A : Type. B : Type. #ASSERTNOT (x : A => x) == (x : B => x).", "accept"),
    "UntypedFunction": ("A : Type. #ASSERT (x => x) == (y => y).", "invalid"),
    "UnknownInCheck": ("A : Type. a : A. #CHECK missing == a.", "invalid"),
    # Names. A late #NAME changes nothing.
    "BrokenName": ("{|bad\nname|} : Type.", "parse"),
    "QuotedName": ("foo : Type. x : {|foo|}.", "invalid"),
    "LateName": ("A : Type. #NAME Other. a : LateName.A. #ASSERT a : A.", "accept"),
}
# The calculus of constructions, where a product over all types is a type.
CONSTRUCTIONS = {
    "LargeProduct": (CASES["LargeProduct"][0], "accept"),
    "Polymorphic": ("def id : (A : Type -> A -> A) := A : Type => x : A => x. B : Type. b : B. "
                    "#ASSERT id B b == b.", "accept"),
    "WrongPolymorphic": ("def id : (A : Type -> A -> A) := A : Type => x : A => A.", "invalid"),
}


def run(args, cwd, env=None, ok=True):
    proc = subprocess.run(args, cwd=cwd, env=env, text=True, errors="replace", capture_output=True, timeout=600)
    if ok and proc.returncode:
        raise AssertionError(f"{args[0]} exited {proc.returncode}: {proc.stderr[-1800:]}")
    return proc


def tests(tmp, stock, profile, cases):
    """Write the documents, ask official Dedukti for its verdicts, and give CeTTa its settings."""
    flags = {"lf": [], "cc": ["--coc"]}[profile]
    (tmp / "Base.dk").write_text(BASE, encoding="utf-8")
    run([stock, "check", *flags, "-e", "Base.dk"], tmp)
    for name, (source, expectation) in cases.items():
        path = tmp / f"{name}.dk"
        path.write_text(source + "\n", encoding="utf-8")
        proc = run([stock, "check", *flags, path.name], tmp, ok=False)
        if (proc.returncode == 0) != (expectation == "accept"):
            raise AssertionError(f"stock {name}: {proc.stdout[-400:]} {proc.stderr[-1500:]}")
    manifest = tmp / "manifest.json"
    manifest.write_text(json.dumps({"version": 1, "profile": profile, "imports": [
        {"path": "Base.dk", "sha256": hashlib.sha256((tmp / "Base.dk").read_bytes()).hexdigest()}
    ]}), encoding="utf-8")
    env = dict(os.environ, TCALC_GUEST_TRANSPORT="native", TCALC_DK_PROFILE=profile,
               TCALC_DK_MANIFEST=str(manifest), TCALC_DK_MANIFEST_SHA256=hashlib.sha256(manifest.read_bytes()).hexdigest())
    return env


PRELUDE = '''!(import! &self (library dk_source))
(= (verdict $x) (case $x (
  ((dk:module $s $p) accept) ((dk:checked $p) accept)
  ((dk:stopped $i (tcalc:invalid $why)) invalid)
  ((dk:stopped $i (tcalc:incomplete $why)) incomplete)
  ((dk:parse-failed $why) parse) ($other (unexpected $other)))))
(= (across $parser $path)
   (case (dk:load-file $parser $path)
     (((dk:module $s $checked)
       (let* (($fn (tcalc:node $s CONST ("id")))
              ($arg (tcalc:node $s GCONST ("Base" "a")))
              ($A (tcalc:node $s GCONST ("Base" "A")))
              ($ctx (tcalc:node $s EMPTY ()))
              ($dag (tcalc:view $s dag)) ($flat (tcalc:view $s flat)) ($frame (tcalc:view $s frames))
              ($f (tcalc:infer $dag INFER ($ctx $fn))) ($a (tcalc:infer $dag INFER ($ctx $arg)))
              ($set0 (tcalc:reg-set $flat 0 $f)) ($set1 (tcalc:reg-set $flat 1 $a))
              ($ap (tcalc:reg-infer $flat 2 APPLY (0 1)))
              ($begin (tcalc:begin $frame APPLY)) ($cite0 (tcalc:cite $frame $f))
              ($cite1 (tcalc:cite $frame $a)) ($ret (tcalc:return $frame)))
         (shared (tcalc:same (tcalc:inspect $s TYPEOF ($checked)) $A)
                 (tcalc:same (tcalc:inspect $s TERM ($ret)) (tcalc:inspect $s TERM ($ap)))
                 (tcalc:same (tcalc:inspect $s TYPEOF ($ret)) $A)
                 (case (tcalc:inspect $s PARENTS ($ret))
                   ((($l $r) (and (tcalc:same $f $l) (tcalc:same $a $r))))))))
      ($other (unexpected $other)))))
(= (effects $p)
  (let* (($s (dk:tcalc))
         ($prefix (dk:read-text $s $p "A : Type. a : A. def f : A -> A. def g : A -> A."))
         ($before (tcalc:inspect $s REVISION ()))
         ($bad (dk:read-text $s $p "[x] f x --> x [x] g x --> Type."))
         ($ambiguous (dk:read-text $s $p "[?_1] f _ --> ?_1."))
         ($after (tcalc:inspect $s REVISION ()))
         ($absent (dk:read-text $s $p "#ASSERTNOT f a == a."))
         ($valid (dk:read-text $s $p "[x] f x --> x."))
         ($limited (tcalc:declare $s BUDGET (1)))
         ($stop (dk:read-text $s $p "#ASSERTNOT f (f a) == a."))
         ($reset (tcalc:declare $s BUDGET (0)))
         ($retry (dk:read-text $s $p "#ASSERT f (f a) == a.")))
    (state (verdict $prefix) (verdict $bad) (verdict $ambiguous) (== $before $after)
           (verdict $absent) (verdict $valid) (verdict $stop) (verdict $retry))))
(= (universes)
  (let* (($s (dk:tcalc)) ($ctx (tcalc:node $s EMPTY ()))
         ($type (tcalc:node $s TYPE ())) ($kind (tcalc:node $s KIND ()))
         ($typed (tcalc:infer $s INFER ($ctx $type))))
    (typed (tcalc:same (tcalc:inspect $s TYPEOF ($typed)) $kind) (tcalc:infer $s INFER ($ctx $kind)))))
'''


def ask(cetta, tmp, env, dialect, cases, *others):
    """The answers of one program that reads every document, then puts the other questions."""
    questions = [f"(verdict (dk:load-file $p {json.dumps(str(tmp / (name + '.dk')))}))" for name in cases]
    source = PRELUDE + ("!(let* (($p (dk:source-parser)) ($answers (observations " + " ".join([*questions, *others]) +
                        ")) ($_ (langdef:close-parser $p))) $answers)\n")
    if dialect == "relay":
        # The program supplies only the named documents. No filesystem
        # import is made available to the guest or the learner.
        supplied = "".join(
            f"(= (dk:load-file $parser {json.dumps(str(tmp / (name + '.dk')))}) "
            f"(dk:load-text $parser {json.dumps(name)} {json.dumps(text + chr(10), ensure_ascii=False)}))\n"
            for name, (text, _) in cases.items())
        # Relay exposes the published guest wire labels.
        source = source.replace("tcalc:invalid", "tcalc:refused")
        source = source.replace("!(import! &self (library dk_source))",
                                "!(import-as! &self dk_source dk)\n!(import! &self langdef)\n"
                                "!(import! &self tcalc)\n!(import! &self tcalc (dk:tcalc))\n" + supplied)
    program = tmp / f"{dialect}.metta"
    program.write_text(source, encoding="utf-8")
    proc = run([cetta, "--quiet", "--lang", dialect, program], ROOT, env)
    return proc.stdout.strip().splitlines()[-1].strip("[]").replace("True", "true").replace("False", "false"), proc.stderr


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", type=Path, default=ROOT / "cetta")
    parser.add_argument("--stock-dk", default="dk")
    parser.add_argument("--language", action="append", choices=["he", "petta", "prime", "relay"])
    parser.add_argument("--upstream-examples", type=Path, help="stock Dedukti examples directory")
    args = parser.parse_args()
    cases = dict(CASES)
    if args.upstream_examples:
        for name in ("plus", "append", "church"):
            source = (args.upstream_examples / (name + ".dk")).read_text(encoding="utf-8")
            if name == "append":
                source += ("\nc : A.\n#ASSERT append Z nil Z nil == nil.\n"
                           "#ASSERT append (S Z) (cons Z c nil) Z nil == cons Z c nil.\n")
            cases[name] = (source, "accept")
    controls = ["(shared true true true true)", "(state accept invalid incomplete true accept accept incomplete accept)",
                '(typed true (tcalc:invalid "INFER"))']
    for profile, chosen in ("lf", cases), ("cc", CONSTRUCTIONS):
        with tempfile.TemporaryDirectory(prefix="cetta-dk-source-") as directory:
            tmp = Path(directory)
            env = tests(tmp, args.stock_dk, profile, chosen)
            others = [f"(across $p {json.dumps(str(tmp / 'Identity.dk'))})", "(effects $p)", "(universes)"]
            expected = [verdict for _, verdict in chosen.values()] + (controls if profile == "lf" else [])
            for dialect in args.language or ["he", "petta", "prime"]:
                answer, errors = ask(args.cetta.resolve(), tmp, env, dialect, chosen, *(others if profile == "lf" else []))
                wire = "(observations " + " ".join(expected) + ")"
                if dialect == "relay":
                    wire = wire.replace("tcalc:invalid", "tcalc:refused")
                if answer != wire:
                    raise AssertionError(f"{profile} {dialect}: {answer}\n{errors[-800:]}")
                print(f"{profile} {dialect}: {len(chosen)} source verdicts agree with stock" +
                      (", view reuse, rollback, budget and sort controls passed" if profile == "lf" else ""))


if __name__ == "__main__":
    main()
