"""A chain of parallel proofs before a rejected term, then an admissible route."""
import argparse
import json
import subprocess
from pathlib import Path
from statistics import median

from normalize import measure


def language(n, separate):
    words = ["Paper", *(f"Q{i}" for i in range(n + 1)), *(f"P{i}" for i in range(n + 2))]
    terms = "\n".join(f'  {s} . |- "{s}" : T;' for s in words)
    rules = [f'  L{i}{side} . |- "Q{i}" ~> "Q{i+1}";' for i in range(n) for side in "ab"]
    rules += ['  First . |- "Q0" ~> "P0";',
              f'  Leak . |- "Q{n}" ~> "Abs"(^x."Seal"(x));',
              '  Erase . |- "Abs"(^x."Seal"(x)) ~> "Paper";']
    rules += [f'  Safe{i} . |- "P{i}" ~> "P{i+1}";' for i in range(n + 1)]
    rules.append(f'  Last . |- "P{n+1}" ~> "Paper";')
    if separate:
        terms += '\n  Pair . a:T, b:T |- "pair" a b : T;'
        rules = ['  First . |- "Q0" ~> "P0";', '  Next . |- "P0" ~> "P1";',
                 '  Last . |- "P1" ~> "Paper";']
        for i in range(n):
            t = f'"Abs"(^x."Seal"("Pair"("Q{i}",x)))'
            rules.extend((f'  Leak{i} . |- "Q0" ~> {t};', f'  End{i} . |- {t} ~> "Paper";'))
    return """Module Branches { Theory Core() {
 Types { T; }
 Terms {
   Abs . ^x.p:[T -> T] |- "abs" p : T;
   Seal . p:T |- "seal" p : T;
""" + terms + "\n }\n Rewrites {\n" + "\n".join(rules) + "\n }\n} }"


def workload(n, mode, code, separate):
    # Same closed program, services, endpoints and independent conclusion replay.
    # An existential observer may stop at the first admitted route. A listing
    # retains every derivation, even ones sharing all their intermediate terms.
    common = f"""!(import! &self guest)
!(import! &self theory)
!(bind! &text {json.dumps(language(n, separate))})
!(bind! &svc (guest:scoped &text "Core" (quote (("Seal" 0)))))
(= (ask $q) (let (Guest $id $v $f) &svc ($f $q)))
(= (read $w) (ask (quote (Proof (Replay $w) "T" Q0 ~>* Paper 60000))))
"""
    if mode == "learn":
        query = """!(let* (((Search (Proved $id $w) (Avoided $why) $work)
                  (ask (quote (Proof Explore "T" Q0 ~>* Paper 60000)))))
   (Found (== $why (quote ((Scope Path DEPTH "T")))) (== (read $w) (Checked $id))))"""
        if separate:
            query = query.replace('((Scope Path DEPTH "T"))', '(' + ' '.join(['(Scope Path 1 "T")'] * n) + ')')
        else:
            query = query.replace("DEPTH", str(n + 1))
    else:
        query = """!(let* (($code IMAGE)
        ($rows (theory:run-command $code (quote (derivations "T" ("Q0") ~>* ("Paper"))) 60000))
        ($candidates (filter-atom $rows $r (== (car-atom $r) reached)))
        ($result (foldl-atom $candidates None $prior (reached (prove $s $x $rel $y $w))
           (if (== $prior None)
             (case (read $w)
               (((Checked $id) (Found $w $id))
                ((Rejected (Scope Path $i $sort)) None)
                ($other $other)))
             $prior)))
        ((Found $proof $key) $result))
   (Found (== COUNT (size-atom $candidates)) (== (read $proof) (Checked $key))))"""
        query = query.replace("COUNT", str((n if separate else 2 ** n) + 1)).replace("IMAGE", json.dumps(code))
    return common + query, "[()]\n" * 4 + "[(Found True True)]\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--depths", nargs="+", type=int, default=[0, 3, 5])
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--separate", action="store_true", help="n distinct blocked states, no path sharing")
    args = parser.parse_args()
    if args.runs < 1 or min(args.depths) < 0:
        parser.error("use positive runs and nonnegative depths")
    binary = args.binary.resolve(strict=True)
    print("depth candidates mode instructions:u peak_KiB")
    for n in args.depths:
        # Supply the enumeration client its raw image at no compile cost.
        # Both measured processes still load one receiver from source.
        compile_guest = f"""!(import! &self guest)
!(let (Compiled $rules $n $text) (guest:compile {json.dumps(language(n, args.separate))} "Core") $text)"""
        p = subprocess.run([binary, "--quiet", "--lang", "relay", "-e", compile_guest],
                           text=True, capture_output=True, timeout=60, check=True)
        code, = json.loads(p.stdout, strict=False)
        for mode in ("list", "learn"):
            src, expected = workload(n, mode, code, args.separate)
            rows = [measure(binary, src, expected) for _ in range(args.runs)]
            print(n, (n if args.separate else 2 ** n) + 1, mode, *map(median, zip(*rows)), flush=True)


if __name__ == "__main__":
    main()
