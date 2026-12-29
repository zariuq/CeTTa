#!/usr/bin/env python3
"""Check supplied indexed judgments as roots, premises and scoped citations."""

import argparse
import json
from pathlib import Path
import subprocess

from direct_observations import one
from guest_transform import render
from judgment_probes import checked, derivation, invalid, same
from transform_program import ROOT


SOURCE = '''Module SuppliedTickets {
  Theory Open() {
    Inductives {
      Nat parameters () indices () : Type {
        Zero () : Nat;
        Succ (n : Nat) : Nat;
      }
      Ticket parameters () indices (n : Nat) : Type {
        Green (n : Nat) : Ticket n;
        Red (n : Nat) : Ticket n;
      }
    }
    Judgments {
      mark[n : Nat] -> [t : Ticket n];
      has(Nat); issued(Nat); linked(Nat, Nat); lifted(Nat);
    }
    Inferences {
      Pull[n : Nat, t : Ticket n] | mark(n, t) |- has(n);
      Link . u:Nat, n:Nat | issued(u), has(n) |- linked(u,n);
      Lift . n:Nat | fresh u:Nat in {with issued(u) in {linked(u,n)}} |- lifted(n);
    }
  }
  theory Open()
}
'''

PROBES = '''
(= (probe:table $index $n $t)
   (relation-table "mark" (sorts "Nat" ("Ticket" $index)) (tuple $n $t)))
(= (probe:read (StageActions $_text $lang $page $rows) $claim $proof)
   (Read $claim (stage:form-claim $lang $page $claim "budget=40000")
     (stage:verify $lang $page $rows $claim $proof "budget=40000" check-proof)))
(= (probe:check $name $table $n $t $nested)
   (case (gslt:compile-probe-stage (stage (probe:source) "Open" (relations $table)) LNil)
     (((Ok (StageProgram $stage $presentation $actions))
       (let* (($root ("proof:provided:mark.0" $n $t))
              ($parent ("proof:Pull" $root))
              ($scope ("proof:Lift" (u. (h. ("proof:Link" h $parent)))))
              ($result (probe:read $actions (mark $n $t) $root)))
         (if $nested
             (Cases $name $result (probe:read $actions (has $n) $parent)
                                  (probe:read $actions (lifted $n) $scope))
             (Cases $name $result))))
      ($bad (Cases $name $bad)))))
(= (probe:discover $table $claim)
   (case (gslt:compile-probe-stage (stage (probe:source) "Open" (relations $table)) LNil)
     (((Ok $image) (gslt:derive-at $image $claim () "budget=40000"))
      ($bad $bad))))
'''
ZERO = '("Zero")'
NEXT = f'("Succ" {ZERO})'
GOOD = f'("Green" {ZERO})'
LATER = f'("Green" {NEXT})'
UNKNOWN = f'("Missing" {ZERO})'
RED = f'("Red" {ZERO})'
ORIGINAL = f'(probe:table {ZERO} {ZERO} {GOOD})'
# A forged child can sit under a perfectly well-formed conclusion.
# Check those conclusions separately from every submitted derivation.
CASES = [
    ("legal", ORIGINAL, ZERO, GOOD, True, True, True),
    ("later", f'(probe:table {NEXT} {NEXT} {LATER})', NEXT, LATER, True, True, True),
    ("other-ticket", ORIGINAL, ZERO, RED, False, True, False),
    ("other-index", ORIGINAL, NEXT, LATER, False, True, False),
    ("wrong-header", f'(probe:table {NEXT} {ZERO} {GOOD})', ZERO, GOOD, False, True, False),
    ("wrong-claim", ORIGINAL, ZERO, LATER, False, False, False),
    ("bad-index", f'(probe:table {ZERO} {ZERO} {LATER})', ZERO, LATER, True, False, False),
    ("bad-operation", f'(probe:table {ZERO} {ZERO} {UNKNOWN})', ZERO, UNKNOWN, True, False, False),
]


def inspect(binary, work, host):
    source = work / "SuppliedTickets.module"
    source.write_text(SOURCE)
    body = [f'!(import! &self {json.dumps(str(ROOT / "lib/tcalc_gslt_every_proof.metta"))})',
            f'(= (probe:source) {json.dumps(str(source))})', PROBES]
    for key, table, x, y, nested, _, _ in CASES:
        body.append(f'!(println! (probe:check "{key}" {table} {x} {y} {nested}))')
    body += [
        f'!(println! (probe:check "width" (relation-table "mark" (sorts "Nat" ("Ticket" {ZERO})) '
        f'(tuple {ZERO})) {ZERO} {GOOD} False))',
        f'!(println! (probe:discover {ORIGINAL} (mark {ZERO} {GOOD})))',
        f'!(println! (probe:discover {ORIGINAL} (lifted {ZERO})))',
    ]
    script = work / f"providers-{host}.metta"
    script.write_text("\n".join(body) + "\n")
    output = subprocess.run([binary, "--lang", host, "--profile", "extended", "--no-results", script],
                            text=True, capture_output=True, timeout=600, cwd=ROOT)
    script.with_suffix(".out").write_text(output.stdout)
    assert not output.returncode and not output.stderr, (host, output.returncode, output.stderr[-400:])
    reports = list(map(one, output.stdout.splitlines()))
    *examples, width, discovered, scoped = reports
    for example, (name, _, x, y, nested, formed, valid) in zip(examples, CASES, strict=True):
        kind, key, *results = example
        assert kind == "Cases" and key == json.dumps(name) and len(results) == (3 if nested else 1), example
        goals = [f"(mark {x} {y})", f"(has {x})", f"(lifted {x})"]
        for i, (tag, claim, status, verdict) in enumerate(results):
            assert tag == "Read" and claim == one(goals[i]), example
            if i or formed:
                assert status[:3] == ["Found", "formed", "none"], example
            else:
                assert status[0] == "Exhausted", example
            if valid:
                checked(render(verdict), claim[0])
                assert verdict[1][1] == ["arguments", *claim[1:]], example
            else:
                invalid(render(verdict))
                assert verdict[1:] == ['"the derivation does not establish this judgment"', claim], example
    assert width[:2] == ["Cases", '"width"'] and len(width) == 3, width
    invalid(render(width[2]))
    assert width[2][1:] == ['"a relation row has the wrong width"', one(f"(tuple {ZERO})")]
    assert discovered[0] == scoped[0] == "Ok", reports[-2:]
    child = one(f'("proof:provided:mark.0" {ZERO} {GOOD})')
    same(derivation(discovered[1])[1], child)
    same(derivation(scoped[1])[1], one(f'("proof:Lift" (u. (h. ("proof:Link" h ("proof:Pull" {render(child)})))))'))
    print(f"{host} checked direct and hidden ticket arguments, scoped openings and a malformed row.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    args.work.mkdir(exist_ok=True, parents=True)
    for host in ("petta", "he"):
        inspect(args.binary.resolve(strict=True), args.work.resolve(), host)


if __name__ == "__main__":
    main()
