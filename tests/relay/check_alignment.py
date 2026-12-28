"""Preserve an indexed listener, its binder and its proof across vocabularies."""
import argparse
import json
from pathlib import Path

from check_principles import exact
from transport_support import ROOT, check, run, measure_cmd


PROGRAM = ROOT / "examples/relay/two_vocabularies.metta"
BASE, _ = PROGRAM.read_text().split("!(let* (((Aligned", 1)


def controls(binary):
    exact(binary, PROGRAM,
          "(Read True True (Visit (Page () waiting) 1 (Page (3) complete)) "
          "(Visit (Page () waiting) 1 (Page (4) complete)) (OldProof SourceRefused))",
          "(Receipt True True True)", "(Different declarations)")
    exact(binary, BASE + """
!(interface:align &src &dst 1 (quote (Across Dialog Plan ((doneD askP) (listenD sendP)))))
!(interface:align &src &dst 1 (quote (Across Dialog Plan ((doneD sendP) (doneD askP)))))
!(interface:align &src &dst 1 (quote (Across Dialog Plan ((doneD sendP)))))
!(interface:align &src &dst 1 (quote (Across Dialog Plan ((doneD sendP) extra))))
!(interface:align &src &dst 1 (quote (Across Nat Plan ((zero sendP) (succ askP)))))
!(interface:align &src &dst 1 (quote (Across Dialog Plan ())))
!(interface:align &src &dst 1 (quote (Across Dialog Plan ((doneD sendP) (listenD sendP)))))
""", "(Different declarations)", "(SourceRefused (Outside repeated))",
          "(SourceRefused (Outside coverage))", "(Outside pairs)",
          "(SourceRefused (Outside builtin))", "(SourceRefused (Outside coverage))",
          "(TargetRefused (Outside repeated))")
    exact(binary, BASE + """
!(let* (((Aligned $src $dst $map $read $back) &bridge)
        ($q &question)
        ($p (interface:translate-one &src $q 3000000))
        ((Translation $id $order $s $t $proof) $p)
        ($bad (quote (Translation other $order $s $t $proof)))
        ($tamper (quote (Translation $id $order $s $t (Focused (bad)))))
        ($today &client)
        ($open (quote (Has (doneD zero $x) (Dialog zero)))))
  (Checks (App $read (quote (Carry $q $bad 3000000)))
          (App $read (quote (Carry $today $p 3000000)))
          (App $read (quote (Carry $q $tamper 3000000)))
          (App $read (quote (Carry $q $p 0)))
          (App $read $open)
          (car-atom (App $read (quote (Has (doneD zero zero) (Dialog (succ zero))))))))
""", "(Checks (OriginRefused ChangedSignature) (OriginRefused (Rejected source)) "
          "(OriginRefused (Outside article)) (OriginRefused (Pending budget)) "
          "(Outside open) SourceRefused)")
    exact(binary, "!(import! &self interface)\n" + """
!(bind! &flags (module:install (quote (Source
   (Record (: Flag (Inductive 0 (Sort 0) (Constructors (left Flag) (right Flag)))))))))
!(let* (((Aligned $a $b $m $p $u)
           (interface:align &flags &flags 0 (quote (Across Flag Flag ((left left) (right right))))))
        ((Aligned $c $d $n $q $v)
           (interface:align &flags &flags 0 (quote (Across Flag Flag ((left right) (right left))))))
        ($t (quote (Has left Flag)))
        ((Instance $key $s) (App $p $t))
        ((Instance $other $r) (App $q $t)))
    (Maps (== $a $c) (== $b $d) (== $m $n) $s $r (== (App $v $r) (App $p $t))))
""", "(Maps True True False (Has left Flag) (Has right Flag) True)")


def visits(binary):
    source = BASE + """
!(let* (((Aligned $src $dst $map $read $back) &bridge)
        ((Instance $key $moved) (App $read &client))
        ((Instance $other $later) (App $read &next)))
   (map-atom (range-atom 0 8) $n ((visit $moved $n) (visit $later $n))))
"""
    def page(i):
        return f"(Visit (Page () waiting) 1 (Page ({i}) complete))"
    exact(binary, source, "(" + " ".join(f"({page(i+1)} {page(i+2)})" for i in range(8)) + ")")


GENERAL = """
(= (reading)
  (let (Principle $F $layout (Has $op $type)) (principle:ordered &dst Plan 1 (quote (sendP askP)))
    (interface:model &src &dst Dialog 1
     (quote ((Dialog (fn d (Plan d)))
             (doneD (fn i (fn x (sendP i x))))
             (listenD (fn k (fn h (askP k h))))
             ((Eliminate Dialog (doneD listenD)) $op))))))

(= (concrete (Has $body $T) $input)
   (quote (Has (App (App (Ann $T $body) $input) (fn r Nat (doneD r (succ r)))) Nat)))

(= (observe $read $n $client)
   (let* (($input (nat:term $n))
          ($q (concrete $client $input))
          ((Instance $id (Has $u $U)) (App $read $q))
          ((Answers ((Normal Nat $answer))) (module:query &dst (quote (type:normal (Ann $U $u))))))
     (nat:read $answer)))

(= (many $read $n)
   (map-atom (range-atom 0 $n) $i ((observe $read $i &client) (observe $read $i &next))))
"""


def compare(binary, count, timing):
    # Both routes include admission and both clients. Compare actual numeric
    # results rather than the terms: one uses applications, one direct names.
    base = BASE.replace("!(bind! &bridge (interface:align &src &dst 1 &dictionary))",
                        "!(import! &self principle)") + GENERAL
    check("&bridge" not in base, "measured setup must not acquire the other reader")
    want = "(" + " ".join(f"({i+1} {i+2})" for i in range(count)) + ")"
    for mode, bind in (
            ("model", "(Model $a $b $p $read) (reading)"),
            ("align", "(Aligned $a $b $map $read $inv) (interface:align &src &dst 1 &dictionary)")):
        source = base + f"!(let {bind} (many $read {count}))"
        exact(binary, source, want)
        if timing:
            program = base + f"""!(let {bind}
    (let (Instance $id $out) (App $read (concrete &client zero))
       (source:write metta (Source (Record $out)))))"""
            row, = run(binary, program)
            image, = json.loads(row)
            ins, rss, seconds = measure_cmd(
                [str(binary), "--quiet", "--lang", "relay", "-e", source], 3, [f"[{want}]"])
            print(f"{2 * count} {mode}: {len(image.encode())} bytes at zero, "
                  f"{ins} instructions, {rss} KiB, {seconds:.3f}s")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    options = parser.parse_args()
    target = options.binary.resolve(strict=True)
    controls(target)
    visits(target)
    for count in ((1, 4, 12) if options.bench else (4,)):
        compare(target, count, options.bench)
    print("PASS: bidirectional family alignment, article replay, 16 resumptions, model and refusal controls")
