#!/usr/bin/env python3
"""Exercise inferred operation ranks and their boundaries on both module conventions."""
import argparse
import json
from pathlib import Path
import tempfile

from guest_transform import NO_RUN, run, verify
from test_gslt_diagnostics import invoke
from transform_program import trees

# One-step claims read from the authored source. Host relations are not
# needed for these steps and no host answers are supplied.
STEPS = {
    "Ast": ("STMTS-NIL", '("FStmts" ("LNil"))', '("LNil")'),
    "Core": ("PAT-ERROR-NONE", '("CPatError" ("c:no-error"))', '("LNil")'),
    "Scope": ("APPEND-NIL", '("SAppend" ("LNil") ("LNil"))', '("LNil")'),
    "Machine": ("HOST-RETURN", '("MAbrupt" ("c:return" ("LNil")) ("k:host") ("k:host"))',
                '("m:val" ("LNil"))'),
    "Lower": ("SEQ-NIL", '("LSeq" ("LNil") ("LNil") ("LNil") ("LNil"))',
              '("low:out" ("LNil") ("LNil"))'),
}
TABLES = {
    "collections/Ingress": ("CollectionConsumer", "Append", "Consumer", "WireAppend Destination Collection"),
    "collections/KeyEncoding": ("CollectionOperation", "Factorize", "Operation", "WireFactorize Keys"),
    "postings/Descriptors": ("PostingsProjection", "BlockLayout", "Projection",
                             "WireBlockLayout AtomHead AtomWidth KeysField GroupField PositionField PrefixKeys ForbiddenHeads"),
    "tensor/Descriptors": ("TensorDType", "i64", "ScalarLayout", "Code1 Bytes8 Signed Precision64"),
}


def exercise(binary, file, question, target, label):
    program = file.read_text()
    assert all(t[0] in {"transform", "step", "native-binder"} for t in trees(program))
    for value, expected in [(target, True), ('("NoSuchResult")', False)]:
        text = program + f'\n(transform "observe" (take (test {value})) (make (answer yes)))\n'
        result = run(binary, text, question, 50000, first=True, record=expected, limit=30)
        if expected:
            assert result.answer == "yes" and result.used[label], (label, result)
            assert not verify(binary, text, question, result, 50000)
        else:
            assert result.fault == NO_RUN, (label, result)
    print(label, "checked with a changed-result control")


def boundaries(binary, work):
    fixture = work / "rank.module"
    fixture.write_text('''
Module Rank {
  Theory Open() {
    Types { T; }
    Rewrites {
      "One". x:T |- "Op"(x) ~> x;
      "Two". x:T, y:T |- "Op"(x,y) ~> y;
    }
  }
  Theory Closed() {
    Types { T; }
    Terms { A . |- "a" : T; }
    Rewrites { "Mistyped". |- "Typo"() ~> "A"(); }
  }
  Theory Foreign() {
    Types { T; U; }
    Rewrites { "Mismatch". x:T |- "Op"(x) ~> x; }
  }
  Theory WrongField() {
    Types { Descriptor; }
    Terms { Field . |- "field" : Descriptor; }
    Equations { (Project (Field)) == (Result (Missing)); }
  }
  Theory WrongRank() {
    Types { Descriptor; }
    Terms { Field . |- "field" : Descriptor; }
    Equations { (Project (Field)) == (Field (Field)); }
  }
}
''')
    for dialect in ("he", "petta"):
        output = work / f"{dialect}.tcalc"
        script = ['''!(import! &self "lib/tcalc_gslt_transform.metta")
!(import! &self fs)''']
        for selector in ("Open", "Closed", "Foreign", "WrongField", "WrongRank"):
            script.append(f'''!(println!
  (case (gslt:compile-transform {json.dumps(str(fixture))} "{selector}" LNil)
    (((Compiled $rules $frames $text)
      (let () (fs:write {json.dumps(str(output))} $text) (ok "{selector}" $rules $frames)))
     ($other $other))))''')
        lines = invoke(binary, "--lang", dialect, "--profile", "extended", "--no-results",
                       "-e", "\n".join(script)).splitlines()
        assert len(lines) == 5 and lines[0].startswith('(ok "Open" '), lines
        assert all(line.startswith("(gslt:invalid ") for line in lines[1:]), lines
        for label, args, expected in [("One", '("A")', '("A")'), ("Two", '("A") ("B")', '("B")')]:
            goal = f'(focus "T" (e. ("Op" {args})) (r. (@ (test (@apply r unit)))))'
            exercise(binary, output, goal, expected, label)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--only", choices=(*STEPS, *TABLES))
    args = parser.parse_args()
    args.work.mkdir(exist_ok=True, parents=True)
    binary = args.binary.resolve(strict=True)
    with tempfile.TemporaryDirectory(dir=args.work.resolve()) as folder:
        root = Path(folder)
        boundaries(binary, root)
        for key in [args.only] if args.only else [*TABLES, *STEPS]:
            if key in STEPS:
                page = "python/" + key
                label, initial, target = STEPS[key]
                goal = f'(focus "T" (e. {initial}) (r. (@ (test (@apply r unit)))))'
            else:
                page = key
                head, field, body, args_ = TABLES[key]
                label = "reading.equality.forward.0.Descriptors:equation:0"
                goal = f'(exchange (e. "Descriptor") (e. ("{head}" ("{field}"))) (r. (@ (test (@apply r unit)))))'
                fields = " ".join(f'("{name}")' for name in args_.split())
                target = f'("{body}" {fields})'
            image = root / (page.replace("/", "-") + ".tcalc")
            out = invoke(binary, "--lang", "petta", "--profile", "extended", "--no-results",
                         "tools/compile_module.metta", image, "langdef/" + page + ".module", "")
            assert not out and image.is_file(), (key, out)
            exercise(binary, image, goal, target, label)


if __name__ == "__main__":
    main()
