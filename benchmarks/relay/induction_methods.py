"""One checked inline fold used on several different arguments.

The one-off includes constructing the module and selecting a translation.
Each policy also checks the article before using it. In the manual policy
the caller explicitly hoists the replay and the module reviewer. Do not
attribute the cost of replay per invocation to a caller already doing this.
"""
import argparse
from pathlib import Path
from statistics import median

from normalize import measure

ROOT = Path(__file__).resolve().parents[2]


def setup():
    source = (ROOT / "examples/relay/induction_principles.metta").read_text()
    family = source[source.index("(: Trail"):source.index("!(bind! &m ")]
    request = source[source.index("!(bind! &request "):source.index("!(let* (($path")]
    return family + """
!(import-as! &self mathematics math)
!(import! &self interface)
!(bind! &m (math:freeze))
""" + request + """
!(bind! &packet (interface:translate-one &m &request 5000000))
(= (read-value (Judged $key $goal $normal)) $normal)
"""


MODES = {
    "per-use": """!(map-atom &args $x
      (let (Ready $run) (interface:runner &m &request &packet 5000000)
        (read-value (App $run (cons-atom $x ())))))""",
    "manual": """!(let* (((Translation $key $slots $src (Has $f $T) $article)
          (interface:replay &m &request &packet 5000000))
          ($review (math:reviewer &m)))
        (map-atom &args $x
          (read-value (App $review (quote (type:normal (App (Ann $T $f) $x)))))))""",
    "prepared": """!(let (Ready $run) (interface:runner &m &request &packet 5000000)
        (map-atom &args $x (read-value (App $run (cons-atom $x ())))))""",
}


def numeral(n):
    return "(succ " * n + "zero" + ")" * n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    if args.repeat < 1:
        parser.error("--repeat must be positive")
    binary = args.binary.resolve(strict=True)
    print("applications policy instructions peak_KiB")
    for n in (1, 4, 12):
        inputs = " ".join(numeral(i) for i in range(n))
        expected = " ".join(f"(Normal Nat {numeral(i + 1)})" for i in range(n))
        prefix = setup() + f"!(bind! &args (quote ({inputs})))\n"
        rows = {key: [] for key in MODES}
        order = list(MODES)
        for rep in range(args.repeat):
            for key in order:
                rows[key].append(measure(binary, prefix + MODES[key], "[()]\n" * 6 + f"[({expected})]\n"))
            order = order[1:] + order[:1]
        for key, values in rows.items():
            print(n, key, *(median(col) for col in zip(*values)), flush=True)


if __name__ == "__main__":
    main()
