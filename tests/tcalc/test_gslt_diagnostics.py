#!/usr/bin/env python3
"""Exercise GSLT diagnostics, symbolic requests and complete file output on both hosts."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from transform_program import ROOT, trees


SOURCE = '''
Module Views {
  Theory Wrapped() {
    Terms {
      _ . C ::= "(" C1 ")" ;
      _ . C1 ::= C2 ;
      A . C2 ::= "a" ;
      Wrap . C ::= "[" C1 "]" ;
    }
    Rewrites { Peel: (Wrap (A)) ~> (A); }
  }
  Theory Bad() { Terms { _ . C ::= D ; B . D ::= "b" ; } }
  Theory Nullary() { Terms { _ . C ::= "c" ; } }
  Theory Binary() { Terms { _ . C ::= C1 C1 ; X . C1 ::= "x"; } }
  Theory Quoted() { Terms { "_" . C ::= "c" ; B . C ::= "b" ; }
                    Rewrites { "Named" . |- "_" ~> "B"; } }
  Theory Operations() {
    Terms {
      A . C ::= "a"; B . C ::= "b"; Start . C ::= "start";
      Pair . C ::= "(" C "," C ")";
    }
    Rewrites { Build: (Start) ~> (Pair (A) (B)); }
  }
  Theory Swapped() {
    Operations()
    Replacements { [1,0] Pair . C => Opp . C ::= "(" C ";" C ")"; }
  }
  Theory Repeated() {
    Operations()
    Replacements { [1,1] Pair . C => Opp . C ::= "(" C ";" C ")"; }
  }
  Theory OutOfRange() {
    Operations()
    Replacements { [1,2] Pair . C => Opp . C ::= "(" C ";" C ")"; }
  }
  Theory WrongSort() {
    Operations()
    Replacements { [0,1] Pair . D => Opp . C ::= "(" C ";" C ")"; }
  }
  Theory Keywords() {
    Terms {
      soft . C ::= "s"; interpolation . C ::= "i"; ends . C ::= "x";
      before . C ::= "b"; indent . C ::= "a"; bracket . C ::= "z"; continue . C ::= "y";
      priorities "soft" > "before";
    }
  }
  Theory Lexical() {
    Terms {
      token Start 's' ;
      interpolation Start Middle End "{" "}" ":" ;
      interpolation "raw" "rR" ;
      layout indent Line Indent Dedent ;
      layout bracket "(" ")" ;
      layout continue "-" ;
      soft "match" ends ":" ;
      soft "type" before Ident ;
      soft "case" ;
      Text . C ::= Start Middle End Line Indent Dedent ;
    }
  }
  Theory WrongDirective() { Terms { typo "match" ends ":" ; } }
  Theory Walk() {
    Types { T; }
    Terms { A . |- "a" : T; B . |- "b" : T; }
    Judgments { path(T) ~>* (T); }
    Rewrites { AB . |- "A" ~> "B"; }
  }
  Theory PolyWalk() {
    Types { T; }
    Terms { A . |- "a" : T; }
    Judgments { reaches[S](S) ~>* (S); }
  }
  Theory BadPath() { Types { T; } Judgments { path(T) ~>* (Missing); } }
  Theory BadPolyPath() { Types { T; } Judgments { path[S](S) ~>* (Missing); } }
  Theory Wallet() {
    Types { T; U; Coins; }
    Terms {
      A . T ::= "a"; B . T ::= "b";
      K . U ::= "k";
      None . Coins ::= "none"; Coin . Coins ::= "coin" Coins;
    }
    Rewrites { Go : (A) ~> (B); }
  }
  Theory StepUnder() {
    Wallet() Judgments { next(T) ~> (T); }
    Layer Paid . Account ::= "<" T "," R:Coins ">" { Go: (Coin R) ~> R; }
  }
  Theory PathUnder() {
    Wallet() Judgments { path(T) ~>* (T); }
    Layer Paid . Account ::= "<" T "," R:Coins ">" { Go: (Coin R) ~> R; }
  }
  Theory PolyUnder() {
    Wallet() Judgments { path[S](S) ~>* (S); }
    Layer Paid . Account ::= "<" T "," R:Coins ">" { Go: (Coin R) ~> R; }
  }
  Theory Unrelated() {
    Wallet() Judgments { other(U) ~>* (U); }
    Layer Paid . Account ::= "<" T "," R:Coins ">" { Go: (Coin R) ~> R; }
  }
  theory Wrapped()
}
'''


def invoke(binary, *flags, status=0, source=None):
    p = subprocess.run([binary, *flags], text=True, capture_output=True, timeout=100, cwd=ROOT, input=source)
    if p.returncode != status or p.stderr:
        raise AssertionError((p.returncode, p.stdout[-300:], p.stderr[-300:]))
    return p.stdout


def execute(binary, program, question, expected):
    out = invoke(binary, "--lang", "tcalc", "--profile", "budget=10000", "/dev/stdin",
                 source=program.read_text() + "\n" + question + "\n")
    header, answer, verdict = out.splitlines()
    assert header.startswith("(interpretation ") and answer == f"(outcome (answer {expected}))", out
    assert "(finished true) (cycle false)" in verdict


def check_host(binary, work, language, module):
    forms = ['!(import! &self "lib/tcalc_gslt_computed.metta")',
             '!(import! &self "lib/tcalc_modules.metta")']
    target = work / "untouched.tcalc"
    target.write_text("unchanged")
    path = json.dumps(str(module))
    destination = json.dumps(str(target))
    cases = ["Wrapped", "Quoted", "Swapped", "Bad", "Nullary", "Binary", "Repeated", "OutOfRange",
             "WrongSort", "Keywords", "Lexical", "WrongDirective", "Walk", "PolyWalk", "BadPath", "BadPolyPath",
             "StepUnder", "PathUnder", "PolyUnder", "Unrelated"]
    forms += ['''(= (probe $path $name $out)
      (case (gslt:compile-transform $path $name LNil)
        (((Compiled $rules $frames $text)
          (let () (fs:write $out $text) (ok $name $rules $frames)))
         ($other $other))))''']
    for name in cases:
        out = json.dumps(str(work / (name + ".tcalc")))
        forms.append(f'!(println! (probe {path} "{name}" {out}))')
    unsupported = "tests/tcalc/modules/refused_unbound.module"
    call = f'(tcalc:module-write "{unsupported}" "Calc" {destination})'
    data = work / "data.module"
    data.write_text('(module:document (ClientData "value"))')
    portable = json.dumps(str(data))
    held = [call, f'(tcalc:module-text "{unsupported}" "Calc")',
            f'(gslt:compile-transform {portable} "" LNil)',
            f'(gslt:compile-transform-in {portable} "" LNil () ())',
            f'(gslt:read-module {portable})',
            f'(gslt:compile-transform-using-notation {portable} "X" LNil ())',
            f'(gslt:compile-transform-observing {portable} "X" LNil ())',
            f'(gslt:compile-computing {portable} "X" LNil "First")']
    malformed = work / "bad.module"
    malformed.write_text("(module:document (bad) (second))")
    forms += [f"!(println! {expr})" for expr in held]
    forms += [f'!(println! (tcalc:module-write {path} "Unknown" {destination}))',
              f'!(println! (gslt:compile-transform {json.dumps(str(malformed))} "" LNil))']
    output = invoke(binary, "--lang", language, "--profile", "extended", "--no-results",
                    "-e", "\n".join(forms)).splitlines()
    assert len(output) == len(cases) + len(held) + 2, output
    assert output[len(cases):-2] == held, output[len(cases):-2]
    assert output[-2] == '(gslt:invalid "an unknown theory" "Unknown")', output[-2]
    assert output[-1].startswith("(gslt:invalid ") and "malformed-portable-module" in output[-1]
    assert target.read_text() == "unchanged"
    problems = {
        "Bad": "a grammar coercion must preserve its category",
        "Nullary": "a grammar coercion needs exactly one category argument",
        "Binary": "a grammar coercion needs exactly one category argument",
        "Repeated": "a replacement needs a permutation of all source positions",
        "OutOfRange": "a replacement needs a permutation of all source positions",
        "WrongSort": "a replacement names the wrong source sort",
        "WrongDirective": "unknown lexical directive",
        "BadPath": "a judgment uses an undeclared sort",
        "BadPolyPath": "unknown sort in a scheme",
        "StepUnder": "a judgment below a layer asks for steps",
        "PathUnder": "a judgment below a layer asks for steps",
        "PolyUnder": "a judgment below a layer asks for steps",
    }
    for name, line in zip(cases, output):
        path = work / (name + ".tcalc")
        if name in problems:
            [response] = trees(line)
            assert response[:2] == ["gslt:invalid", json.dumps(problems[name])], (name, line)
            assert len(response) == 3 and response[2] and not path.exists(), (name, line)
        elif name in ("Walk", "PolyWalk", "Unrelated"):
            [report] = trees(line)
            assert report[:2] == ["ok", json.dumps(name)] and int(report[2]) > 0, line
            assert '"walk"' in path.read_text() or "(walk " in path.read_text()
        else:
            assert line == f'(ok "{name}" {int(name not in ("Keywords", "Lexical"))} 0)', (name, line)
            assert path.is_file()
    for name, original, expected in [("Wrapped", '("Wrap" ("A"))', '("A")'),
                                     ("Quoted", '("_")', '("B")'),
                                     ("Swapped", '("Start")', '("Opp" ("B") ("A"))')]:
        question = f'(focus "C" (e. {original}) (r. (@ (answer (@apply r unit)))))'
        execute(binary, work / (name + ".tcalc"), question, expected)
    execute(binary, work / "Unrelated.tcalc",
            '(focus "Account" (e. ("Paid" ("A") ("Coin" ("None")))) (r. (@ (answer (@apply r unit)))))',
            '("Paid" ("B") ("None"))')
    print(language, "checked projected fields, substitutions, diagnostics, path observations and open requests")


def check_tool(binary, work):
    def tool(file, theory, *strategy, status=0):
        dest = work / (theory + ".tcalc")
        dest.write_text("unchanged")
        result = invoke(binary, "--lang", "petta", "--profile", "extended", "--no-results",
                        "tools/compile_module.metta", dest, file, theory, *strategy, status=status)
        if status:
            assert dest.read_text() == "unchanged"
        else:
            assert not result and "(transform " in dest.read_text()
        return result

    base = "tests/tcalc/"
    tool(base + "modules/gslt/FullLambda.module", "FullLambda")
    assert '(transform "AppRight"' in (work / "FullLambda.tcalc").read_text()
    tool(base + "numbers_on_a_page.module", "Kernel", "ByInferences")
    failed = tool(base + "computed_premises.module", "Kernel", "NoSuch", status=1)
    assert failed.strip() == '(gslt:invalid "no such strategy for questions" ("Kernel" "NoSuch"))'
    print("checked frame emission, computed program and malformed strategy")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    args.work.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=args.work.resolve()) as folder:
        root = Path(folder)
        module = root / "Views.module"
        module.write_text(SOURCE)
        for dialect in ("petta", "he"):
            dest = root / dialect
            dest.mkdir()
            check_host(binary, dest, dialect, module)
        check_tool(binary, root)
