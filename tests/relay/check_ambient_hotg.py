"""Independently pinned HOTG qualification inputs for the Relay notebook."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
FILES = {
    "preamble": ("ramsey36/preamble.mgs",
                 "98d002808566ccd4ddfa22883e7a963b58fa0fb39d693a94b20bef2c196d6bc9"),
    "graphs": ("set_carveouts/hotg_graph_decorations.mg",
               "11bce74570cff61e51c53befcd4b25cc23c6b925844b7d96e418f035a83ccbab"),
    "tower": ("theory/foundations/megalodon_hotg_tower_inside_sets.mg",
              "b63670b83e2bb5c7fe92039826954986d95d1b55003c56587ba901794bf9f07a"),
}


def summary(n):
    return (f"(summary (theorems {n}) (checked {n}) (verified {n}) (admitted 0) (aby 0) "
            "(dependent 0) (unfinished 0) (out-of-budget 0) (document-axioms 0) "
            "(aby-steps-tried 0) (aby-steps-proved 0))")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--megalodon", type=Path, required=True)
    args = parser.parse_args()
    cmd = [args.binary.resolve(), "--quiet", "--lang", "relay"]
    for key, (name, digest) in FILES.items():
        path = (args.megalodon / name).resolve(strict=True)
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"{name}: different foundation input")
        cmd.extend(["--relay-input", key, path])
    source = (ROOT / "examples/relay/ambient_notebook.metta").read_text()
    source += """
!(let (Megalodon.theory $t $a) (mg:new-theory egal) (hotg:power $t))
!(let ($tag $t $authority verified $summary $entries)
      (mg:check-document (&preamble) &tower ((theory egal) forbid-holes))
    (Controls (== (hotg:id $t "UnivOf_In") (hotg:id $t "law_universe_in"))
      (hotg:law $t "not-in-theory") (hotg:law $t "UnivOf")
      (mg:is-theorem (mg:try-check $t (mg:empty-context)
         (hotg:power-proof (hotg:id $t "UnivOf") (hotg:id $t "UnivOf_In")
             (hotg:id $t "UnivOf_In") (hotg:id $t "ZF_Power_closed"))))))
!(let ($tag $t $authority verified $summary $entries)
      (mg:check-document (&preamble) &graphs ((theory egal) forbid-holes))
    (Checks (hotg:decoration $t (Picture 0 ((1))))
      (hotg:transfer $t (hotg:decoration $t (Picture 1 (() (0)))))
      (not (== (mg:proposition (hotg:decoration $t (Picture 0 ((0)))))
               (mg:proposition (hotg:decoration $t (Picture 0 (()))))))))
!(let* ((($tag $t $authority verified $summary $entries)
             (mg:check-document (&preamble) &tower ((theory egal) forbid-holes)))
        ($mixed (quote (proves
 (Generalize (fn x (Assume (In x (UnivOf x)) (fn h (Generalize (fn y (Assume (In y x) (fn k h))))))))
 (All (fn x (Implies (In x (UnivOf x)) (All (fn y (Implies (In y x) (In x (UnivOf x)))))))))))
        ((Related $article $out) (egal:prove $t $mixed 5000)))
   (Local
      (hotg:transfer $t $out)
      (== (egal:cite $t UniverseIn "UnivOf_In" 1000)
          (egal:cite $t UniverseIn "law_universe_in" 1000))
      (egal:cite $t UniverseIn "UnivOf_TransSet" 1000)
      (egal:cite $t UniverseIn "UnivOf" 1000)
      (egal:cite $t UniverseIn "missing" 1000)
      (egal:replay $t (hotg:power-claim) $article 5000)
      (egal:prove $t (quote (proves
 (Generalize (fn x (Assume (In x (UnivOf x)) (fn h (Generalize (fn y (Assume (In y x) (fn k k))))))))
 (All (fn x (Implies (In x (UnivOf x)) (All (fn y (Implies (In y x) (In x (UnivOf x)))))))))) 5000)))
!(let (Megalodon.theory $t $a) (mg:new-theory egal)
    (Missing (egal:prove $t (hotg:power-claim) 5000) (egal:prove $t (set:no-self-members) 5000)))
"""
    got = subprocess.run(cmd + ["-e", source], cwd=ROOT, check=True, text=True,
                         capture_output=True, timeout=60).stdout.splitlines()
    want = ["[True]", "[True]", "[(Outside foundation cyclic)]", "[True]",
            f"[(Graphs {summary(119)} (Transfer True True 23) (Transfer True True 14))]",
            f"[(Tower {summary(104)} True (Transfer True True 3) (Transfer True True 27))]",
            "[(Crossing (Checked Foundation) (Transfer True True 1) (Checked HOTG) True "
            "(Transfer True True 3) (Uses (UniverseIn UniverseClosed ClosedPower) "
            "(Checked Dependent)) (Checked Aczel) (Rejected article))]",
            '[(Unresolved laws ((Unresolved missing "UnivOf") (Unresolved missing "UnivOf_ZF_closed") '
            '(Unresolved missing "UnivOf_In") (Unresolved missing "ZF_Power_closed")))]',
            '[(Controls True (Unresolved missing "not-in-theory") (Unresolved not-proposition "UnivOf") False)]',
            '[(Checks (Invalid picture) (Transfer True True 23) True)]',
            '[(Local (Transfer True True 0) True (Unresolved law UniverseIn "UnivOf_TransSet") '
            '(Unresolved law UniverseIn "UnivOf") (Unresolved law UniverseIn "missing") '
            '(Rejected article) (NotDerived HOTG))]',
            '[(Missing (Unresolved definition "ZF_closed") (Unresolved law SetInduction "In_ind"))]']
    if got != want:
        raise AssertionError((got, want))
    print("PASS: 223 HOTG theorems under Egal, graph instances, GSLT proof translation, "
          "mixed contexts, aliases and controls")


if __name__ == "__main__":
    main()
