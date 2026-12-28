"""An argument can supply a domain without ceasing to be an obligation."""
import argparse
from pathlib import Path

from check_principles import exact
from transport_support import ROOT


def controls(binary):
    exact(binary, ROOT / "examples/relay/applied_spines.metta",
          "(Residual domain-required (type:infer (App (Lam (Lam (Pair (idx 1) (idx 0)))) zero)))",
          "(Result (Has (App (Lam (Pair zero (idx 0))) (succ zero)) (Sigma Nat Nat)) (Replayed True))",
          "(Result (Has (Pair zero (succ zero)) (Sigma Nat Nat)) (Replayed True))",
          "(Result (Has (Lam (idx 0)) (Pi Nat Nat)) (Replayed True))",
          "(Result (Has (App (Lam (Refl zero)) (succ zero)) (Id Nat zero zero)) (Replayed True))",
          "(Typed (Pi (Sort 0) (Pi (idx 0) (Id (idx 1) (idx 0) (idx 0)))))",
          "(Rejected not-function (type:infer (App (App (Lam (Lam (Refl (idx 1)))) zero) (App zero zero))))",
          "(Result (Anchored (App (Lam (idx 0)) (Lam (idx 0))) "
          "(Has (App (Ann (Pi (Pi Nat Nat) (Pi Nat Nat)) (Lam (idx 0))) "
          "(Ann (Pi Nat Nat) (Lam (idx 0)))) (Pi Nat Nat))) (Replayed True))")
    program = (ROOT / "examples/relay/applied_spines.metta").read_text().split("; There is no", 1)[0]
    exact(binary, program + """
!(bind! &new (module:install (Source (Record (: extra (Definition Nat zero))))))
!(let* (($p (interface:prefix &m &one 800000))
        ((Prefix $key $q (Has $next $T) $article) $p)
        ((Prefix $k $qb $target $second) (interface:prefix &m &both 800000))
        ($changed (quote (Prefix $key $q $target $article)))
        ($swapped (quote (Prefix $key $q (Has $next $T) $second))))
  (Controls (interface:replay-prefix &m &both $p 800000)
            (interface:replay-prefix &m &one $changed 800000)
            (interface:replay-prefix &m &one $swapped 800000)
            (interface:replay-prefix &new &one $p 800000)
            (interface:prefix &m &one 0)
            (interface:replay-prefix &m &one $p 0)
            (interface:prefix &m (quote (Call (fn x x) not-list ())) 8000)
            (interface:prefix &m (quote (Call (fn x x) () ($v))) 8000)
            (car-atom (interface:prefix &m (quote (Call (fn x Bool zero) (zero) ())) 800000))))
!(inspect-call (quote (Call (fn x (fn y (Pair x y))) () (zero (succ zero)))))
!(inspect-call (quote (Call (fn x (App (fn y (fn z (Pair y z))) x)) (zero) ((succ zero)))))
!(inspect-call (quote (Call (fn x (App (fn y (fn z (Pair y z))) x)) (zero (succ zero)) ())))
""", "(Controls (Rejected source) (Rejected article) (Rejected article) ChangedSignature "
          "(Pending budget) (Pending budget) (Outside arguments) (Outside open) SourceRefused)",
          "(Result (Has (App (App (Lam (Lam (Pair (idx 1) (idx 0)))) zero) (succ zero)) "
          "(Sigma Nat Nat)) (Replayed True))",
          "(Result (Has (App (App (Lam (Lam (Pair (idx 1) (idx 0)))) zero) (succ zero)) "
          "(Sigma Nat Nat)) (Replayed True))", "(Pending selection)")
    exact(binary, program + """
!(bind! &twice (quote (Call (fn f (Pi g (Pi x Nat Nat) (Pi y Nat Nat))
      (fn h (Pi z Nat Nat) (App f h))) ((fn g g) (fn a a)) ())))
!(let* (($p (interface:prefix &m &twice 800000))
        ((Prefix $id $call (Anchored $raw (Has $safe $T)) $proof) $p)
        ($other (quote (fn a Nat a)))
        ($false (quote (Prefix $id $call (Anchored $raw (Has $other $T)) $proof)))
        ($changed (quote (Prefix $id $call (Anchored $other (Has $safe $T)) $proof))))
  (Receives (type:equal $T $safe $other)
     (interface:replay-prefix &m $call $false 800000)
     (interface:replay-prefix &m $call $changed 800000)
     (interface:replay-prefix &m $call (quote (Prefix $id $call (Has $raw $T) $proof)) 800000)))
""", "(Receives (Equal (Pi Nat Nat)) (Rejected readback) (Rejected article) (Rejected readback))")
    header = (ROOT / "examples/relay/level_readings.metta").read_text().split("; --- SUMMARY ---", 1)[0]
    exact(binary, header + """
!(let* (($t &T0) ($v &bare) ($a &ann0-bare))
  (Observe (theory:check ExplicitPaths (quote (checks $v $t)) 900000)
           (theory:check ExplicitPaths (quote (has $a $t)) 900000)
           (theory:check ExplicitPaths (quote (checks (Pair zero (fn y y)) (Sigma i Nat (Pi k Nat Nat)))) 900000)
           (theory:check ExplicitPaths (quote (checks (Refl (fn y y)) (Id (Pi k Nat Nat) (fn y y) (fn y y)))) 900000)))
!(theory:check ExplicitPaths (quote (openAt Here (fn x x) Nat (fn v v))) 100000)
!(theory:check ExplicitPaths (quote (checks (fn x x) (Pi n Nat Nat))) 100000)
!(theory:check ExplicitPaths (quote (checks (fn x x) Bool)) 100000)
!(theory:check ExplicitPaths (quote (has (fn x x) (Pi n Nat Nat))) 100000)
""", "(Observe (Checked ExplicitPaths) (Checked ExplicitPaths) (Checked ExplicitPaths) (Checked ExplicitPaths))",
          "(Checked ExplicitPaths)", "(Checked ExplicitPaths)", "(NotDerived ExplicitPaths)",
          "(NotDerived ExplicitPaths)")

def chains(binary):
    # Every second argument is supplied outside a local call; all
    # ambient arguments still have to reach the intended binder.
    program = ["!(import! &self theory)"]
    wanted = []
    for n in (1, 2, 4, 5, 9):
        for written in (0, 1, 2):
            for result in sorted({0, n // 2, n - 1}):
                head = f"(Refl a{result})"
                for i in reversed(range(n)):
                    domain = " Nat" if (i + written) % 3 == 0 else ""
                    if i % 2:
                        head = f"(App (fn local{i} {head}) True)"
                    head = f"(fn a{i}{domain} {head})"
                call = head
                for i in range(n):
                    value = "(succ " * i + "zero" + ")" * i
                    call = f"(App {call} {value})"
                    if i == result:
                        answer = value
                expected = f"(Id Nat {answer} {answer})"
                program.append(f"!(type:infer {call})")
                wanted.append(f"(Typed {expected})")
                if n <= 5 and written == 1:
                    program.append(f"!(theory:check ExplicitPaths (quote (has {call} {expected})) 1000000)")
                    wanted.append("(Checked ExplicitPaths)")
    exact(binary, "\n".join(program), *wanted)
    return len(wanted)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve(strict=True)
    controls(binary)
    count = chains(binary)
    print(f"PASS: {count} mixed application observations, exact cuts, scope, bare fields and replay controls")


if __name__ == "__main__":
    main()
