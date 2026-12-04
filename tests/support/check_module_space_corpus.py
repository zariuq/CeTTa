#!/usr/bin/env python3
"""Read each historical module, populate a space, and compare the exact root."""
import argparse
import json
import subprocess
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("corpus", type=Path)
    parser.add_argument("--parser-artifact", type=Path)
    args = parser.parse_args()
    files = sorted(args.corpus.glob("*.module"))
    required = {"ArithmeticOperations", "ArrowCats", "List", "RenameRewrite", "Rholang", "UnivAlg"}
    missing = required - {path.stem for path in files}
    if missing:
        parser.error("missing reference modules: " + ", ".join(sorted(missing)))
    reader = ("(langdef:load-parser-artifact " + json.dumps(str(args.parser_artifact.resolve())) + ")"
              if args.parser_artifact else '(langdef:load-baked-parser "module-historical-reader")')
    passed = 0
    for path in files:
        program = f'''!(import! &self lib_module)
!(let* (($r {reader})
        ($m (module:read-file $r {json.dumps(path.stem)} {json.dumps(str(path.resolve()))}))
        ($_ (langdef:close-parser $r)))
   (case $m (((ModuleValueV1 $origin $name $imports $theories $entries $others $sites)
      (let* (($s (new-space)) ($added (module:populate $s $m)) ($root (module:from-space $s $name)))
        (if (== $root $m)
            (if (== (parse (repr $root)) $root) RoundTripExact WireMismatch)
            RoundTripMismatch)))
      ($other ReaderDidNotProduceModule))))'''
        run = subprocess.run([args.binary.resolve(), "--lang", "he", "--profile", "extended", "-e", program],
                             capture_output=True, text=True, timeout=180)
        lines = run.stdout.strip().splitlines()
        ok = run.returncode == 0 and lines[-1:] == ["[RoundTripExact]"]
        print("PASS" if ok else "FAIL", path.name, lines[-1][:160] if lines else run.stderr[:160], flush=True)
        passed += ok
    print(f"{passed}/{len(files)} exact module round trips")
    for different, split in ((False, False), (False, True), (True, False), (True, True)):
        terminal = "b" if different else "a"
        boundary = "} Terms {" if split else ""
        source = f'Module Example {{ Theory T() {{ Empty Terms {{ Cons . S ::= "a"; {boundary} Cons . S ::= "{terminal}"; }} }} }}'
        program = f'''!(import! &self lib_module)
!(let* (($r {reader}) ($m (module:read-text $r "Example" {json.dumps(source)}))
        ($_ (langdef:close-parser $r)) ($s (new-space)) ($_ (module:populate $s $m))
        ($root (module:from-space $s Example))
        ($p (module:assemble $root "T" LNil LNil OriginViewV1 "scope"))
        ($result (module:declarations $p)))
    (if (== $root $m)
        (case $result (((ModuleRefusedV1 module-declaration-conflict $site $why) Conflict)
                      ((LCons $only LNil) OneMeaning)
                      ($other NotASingleDeclaration)))
        LostSource))
'''
        run = subprocess.run([args.binary.resolve(), "--lang", "he", "--profile", "extended", "-e", program],
                             capture_output=True, text=True, timeout=180)
        expected = "[Conflict]" if different else "[OneMeaning]"
        if run.returncode or run.stdout.strip().splitlines()[-1:] != [expected]:
            raise AssertionError(("production labels", expected, run.stdout[-200:]))
    print("PASS exact origins, one meaning for repeated constructors, and conflicts within/across blocks")
    raise SystemExit(passed != len(files))


if __name__ == "__main__":
    main()
