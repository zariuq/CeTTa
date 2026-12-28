"""Ordered reads agree on a bag. The two dialects remove different occurrences."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def bag(name):
    return [f"!(bind! &{name} (new-space))",
            *(f"!(add-atom &{name} (color {color}))" for color in ("red", "blue", "red"))]


def main(binary):
    program = [
        *bag("colors"),
        "!(observed (collapse (match &colors (color $x) $x)))",
        "!(observed (collapse (transform &colors (read (color $x)) $x)))",
        "!(remove-atom &colors (color red))",
        "!(observed (collapse (match &colors (color $x) $x)))",
        *bag("more"),
        "!(remove-atom &more (color $x))",
        "!(observed (collapse (match &more (color $x) $x)))",
    ]
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "colors.metta"
        source.write_text("\n".join(program) + "\n")
        for dialect in ("he", "petta"):
            for carrier in ("host", "terms"):
                result = subprocess.run(
                    [binary, "--lang", dialect, "--profile", "extended", str(source)],
                    env=dict(os.environ, CETTA_TRANSFORM_TCALC_CARRIER=carrier),
                    capture_output=True, text=True, check=True)
                observed = re.findall(r"^\[?\(observed \(([^()]*)\)\)\]?$", result.stdout, re.M)
                before = "red blue red"
                after = ["blue red", "blue red red"] if dialect == "he" else ["blue", ""]
                # Removal constrains membership and multiplicity. A storage
                # strategy can move the last occurrence into the vacated slot.
                if (observed[:2] != [before, before] or
                        [" ".join(sorted(row.split())) for row in observed[2:]] != after):
                    raise AssertionError((dialect, carrier, result.stdout, result.stderr))
    print("PASS: ordered color reads, exact and open removal in HE and PeTTa")


if __name__ == "__main__":
    main(sys.argv[1])
