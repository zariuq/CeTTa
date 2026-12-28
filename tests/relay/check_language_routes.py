"""Cross-language replay, including every ordering of three scoped rules."""
import argparse
from itertools import permutations
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples/relay/observations/language_routes.metta"
RELAY = ROOT / "langdef/definitions/Relay.module"


def exact(binary, args, expected):
    proc = subprocess.run([binary, "--quiet", "--lang", "relay", *args], cwd=ROOT,
                          text=True, capture_output=True, timeout=180)
    rows = proc.stdout.splitlines()
    if proc.returncode or proc.stderr or rows != [f"[{s}]" for s in expected]:
        raise AssertionError((proc.returncode, proc.stderr[:350], expected, proc.stdout[:1300]))


def ordinary(binary):
    exact(binary, ["--relay-text", "source", RELAY, EXAMPLE], [
        '(Route shared "Ordinary" Common "ArgumentFirst" ((Missing EvaluateCall)))',
        "(Arrived (Both (Answer (Pair zero zero) Start) (Answer (Pair (succ zero) (succ zero)) Start)) "
        "True True True True)",
        "(Arrived (Answer zero Start) True True True True)",
        '(Stayed (Answer zero Start) True (Rejected (MissingRule "ArgumentFirst" EvaluateCall)))',
        "(Controls (Rejected article) (Pending budget) (Outside entry))",
    ])


BASE = """Module Routes {
  Theory Vocabulary() {
    Types { Val; Plan; }
    Terms {
      Zero . |- "zero" : Val;
      Done . a:Val |- "done" a : Plan;
      Let . a:Val, ^x.k:[Val -> Plan] |- "let" a k : Plan;
    }
    Judgments { val(Val); valid(Plan); }
  }
"""
RULES = (
    'ValZero . |- val("Zero");',
    'ValidDone . a:Val | val(a) |- valid("Done"(a));',
    'ValidLet . a:Val, k:Val -> Plan | val(a), fresh x:Val in {with val(x) in {valid(?k[x])}} '
    '|- valid("Let"(a,^x.?k[x]));',
)


def theory(name, rules):
    return f"Theory {name}() {{ Vocabulary() Inferences {{ {' '.join(rules)} }} }}\n"


def book(entries):
    text = BASE + theory("Here", RULES) + entries + "}"
    return f"""!(import! &self guest)
!(bind! &book (guest:book {json.dumps(text)}))
(= (road $from $links)
   (let (Book $pick) &book ($pick (quote (Route delivery $from $links)))))
"""


TRIP = """
(= (trip $links $end)
   (case (road "Here" $links)
     (((RouteReady $label $from $id $steps $send)
       (let* (($q (quote (Query Infer (valid (Let Zero (fn x (Done x)))) 60000)))
              ((Inferred $src $goal $old) ($send (quote (At $from $q))))
              ($plain ($send (quote (At $end (Query (Replay $old) $goal 60000)))))
              ($report ($send (quote (Carry $goal $old 60000)))))
         (case $report
           (((Delivered $key $result $new)
             (let* (($ok ($send (quote (At $end (Query (Replay $new) $goal 60000)))))
                    ($rows (cdr-atom $new))
                    ($ordinals (map-atom $rows $r
                      (if (== (car-atom $r) inference) (index-atom $r 2) assumption))))
               (Via (size-atom $steps) (== $id $src) (== $goal $result) (== $ok (Checked $key))
                    (car-atom $plain) $ordinals)))
            ($failure $failure)))))
      ($bad $bad))))
"""


def permutations_and_composition(binary):
    # Reordering changes rule numbers. Rename the schema variables too.
    # An assumption under a fresh binder is never a rule reference.
    entries, probes, answers = [], [], []
    for i, order in enumerate(permutations(range(3))):
        rules = [RULES[j].replace("a:Val", "u:Val").replace("(a)", "(u)").replace("(a,", "(u,")
                 for j in order]
        entries.append(theory(f"To{i}", rules))
        probes.append(f'!(trip ((Isomorphism "To{i}")) "To{i}")')
        a, b, c = (order.index(k) for k in range(3))
        status = "Checked" if i == 0 else "Rejected"
        answers.append(f"(Via 1 True True True {status} ({a} assumption {b} {c}))")
    probes.append('!(trip ((Isomorphism "To5") (Isomorphism "To2") (Isomorphism "Here")) "Here")')
    answers.append("(Via 3 True True True Checked (0 assumption 1 2))")
    exact(binary, ["-e", book("".join(entries)) + TRIP + "\n".join(probes)], answers)


def changes(binary):
    # Change just which name is assumed, with all judgment ports intact.
    altered = RULES[2].replace("with val(x)", "with val(a)")
    extended = ('Other . |- valid("Done"("Zero"));',) + RULES
    separate = theory("Apart", [r.replace("Val", "Else", 1) for r in RULES])
    different = 'Theory Wider() { Vocabulary() Terms { One . |- "one" : Val; } }'
    source = book(theory("OtherBinding", (*RULES[:2], altered)) +
                  theory("More", extended) + separate + different)
    exact(binary, ["-e", source + TRIP + """
!(trip ((Inclusion "More")) "More")
!(trip ((Common "OtherBinding")) "OtherBinding")
!(road "Here" ((Inclusion "OtherBinding")))
!(road "Here" ((Isomorphism "More")))
!(road "More" ((Inclusion "Here")))
!(road "Here" ((Inclusion "More") (Isomorphism "OtherBinding")))
!(road "Here" ((Common "Apart")))
!(road "Here" ((Common "Wider")))
!(road "Here" ((Whatever "More")))
!(road "Here" ())
!(road "Here" (Unqualified))
!(let (RouteReady $name $start $id $steps $send) (road "Here" ((Common "OtherBinding")))
    (let* (((Inferred $a $q $p) ($send (At "Here" (Query Infer (valid (Done Zero)) 60000))))
           ($r ($send (quote (Carry $q $p 60000)))))
      (Test (car-atom $r) ($send (quote (Carry $q $p 1)))
            ($send (quote (Carry $q $w 60000)))
            ($send (quote (Carry $q (derivation) 60000))))))
"""], [
        "(Via 1 True True True Rejected (1 assumption 2 3))",
        '(Rejected (MissingRule "OtherBinding" ValidLet))',
        "(Rejected uncovered)", "(Rejected extra-rules)", "(Rejected uncovered)", "(Rejected uncovered)",
        "(Rejected disjoint)", "(Rejected signature)",
        "(Outside route-kind)", "(Outside route)", "(Outside route-leg)",
        '(Test Delivered (Pending (Scope valid 0 "Plan" search)) (Outside open) (Outside article))',
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve(strict=True)
    permutations_and_composition(binary)
    changes(binary)
    ordinary(binary)
    print("PASS: language routes, 6 permutations, 3-leg replay, scoped premises and ordinary clients")


if __name__ == "__main__":
    main()
