"""Check ordered reads, variant counts, refused firings and the stores they leave."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check_transform_write_faults import parse

ROOT = Path(__file__).resolve().parents[2]
MODES = (
    ("he-strict", "he", ("--lang", "he"), True),
    ("he-extended", "he", ("--lang", "he", "--profile", "extended"), False),
    ("petta-default", "petta", ("--lang", "petta"), True),
    ("petta-extended", "petta", ("--lang", "petta", "--profile", "extended"), False),
)
CARRIERS = tuple((carrier, mode) for carrier in ("host", "terms")
                 for mode in ("fast", "checked"))
OCCURRENCE_CASES = (
    (
        "overclaim",
        "over",
        ("(p 1)", "(p $x)"),
        "(transform &over (, (take (p 1)) (read (p 1)) (take (p 2))) phantom)",
        [],
        [["p", "1"], ["p", "$var"]],
    ),
    (
        "competing-read-let",
        "with_let",
        ("(p $x)", "(p a)"),
        "(transform &with_let (, (take (p $u)) (read (p b)) (let $k 1)) (took $u))",
        [["took", "a"]],
        [["p", "$var"]],
    ),
    (
        "competing-read-once",
        "with_once",
        ("(p $x)", "(p a)"),
        "(transform &with_once (once (, (take (p $u)) (read (p b)))) (took $u))",
        [["took", "a"]],
        [["p", "$var"]],
    ),
    (
        "absent-unfulfillable",
        "impossible",
        ("(p $x)", "(p a)", "(p d)"),
        "(transform &impossible (, (absent (nope)) (take (p $u)) (take (p b)) (take (p c))) impossible)",
        [],
        [["p", "$var"], ["p", "a"], ["p", "d"]],
    ),
    (
        "enough-concrete-copies",
        "enough",
        ("(p 1)", "(p 1)", "(p $x)"),
        "(transform &enough (, (take (p 1)) (read (p 1)) (take (p 2))) ok)",
        ["ok"],
        [["p", "1"]],
    ),
    (
        "enough-open-copies",
        "enough_open",
        ("(p 1)", "(p $x)", "(p $x)"),
        "(transform &enough_open (, (take (p 1)) (read (p 1)) (take (p 2))) ok)",
        ["ok"],
        [["p", "$var"]],
    ),
)


def bag(name):
    return [f"!(bind! &{name} (new-space))",
            *(f"!(add-atom &{name} (color {color}))" for color in ("red", "blue", "red"))]


def build_program(import_transform):
    lines = []
    if import_transform:
        lines.append("!(import! &self (library lib_transform))")
    lines.extend([
        *bag("colors"),
        "!(observed (collapse (match &colors (color $x) $x)))",
        "!(observed (collapse (transform &colors (read (color $x)) $x)))",
        "!(remove-atom &colors (color red))",
        "!(observed (collapse (match &colors (color $x) $x)))",
        *bag("more"),
        "!(remove-atom &more (color $x))",
        "!(observed (collapse (match &more (color $x) $x)))",
    ])
    for name, space, atoms, query, _, _ in OCCURRENCE_CASES:
        lines.append(f"!(bind! &{space} (new-space))")
        lines.extend(f"!(add-atom &{space} {atom})" for atom in atoms)
        lines.append(f"!(ans {name} (collapse {query}))")
        lines.append(f"!(store {name} (collapse (get-atoms &{space})))")
    return "\n".join(lines) + "\n"


def normalize_atom(term):
    """Normalize variable names and epochs structurally within a single atom."""
    seen = {}

    def walk(node):
        if isinstance(node, list):
            return [walk(child) for child in node]
        if node.startswith("$") and len(node) > 1:
            idx = seen.setdefault(node, len(seen))
            return "$var" if idx == 0 else f"$var{idx}"
        return node

    return walk(term)


def parse_tagged(stdout):
    answers, stores = {}, {}
    for raw in stdout.splitlines():
        line = raw.strip()
        if line.startswith("[") and line.endswith("]"):
            line = line[1:-1].strip()
        if not (line.startswith("(ans ") or line.startswith("(store ")):
            continue
        expr, = parse(line)
        if not (isinstance(expr, list) and len(expr) == 3 and isinstance(expr[1], str)):
            raise ValueError(f"malformed tagged line: {raw!r}")
        tag, name, payload = expr
        target = answers if tag == "ans" else stores
        if name in target:
            raise ValueError(f"duplicate {tag} for {name}: {raw!r}")
        target[name] = payload
    wanted = {case[0] for case in OCCURRENCE_CASES}
    if set(answers) != wanted or set(stores) != wanted:
        raise ValueError(f"tags {sorted(answers)} and {sorted(stores)}, wanted {sorted(wanted)}")
    return answers, stores


def check_cell(mode_name, dialect, carrier, result):
    failures = []
    if result.returncode != 0:
        failures.append(f"{mode_name}/{carrier}: exit {result.returncode}")
    if ("SpaceTakeFailed" in result.stdout or "SpaceTakeFailed" in result.stderr or
            "(Error " in result.stdout or "(Error " in result.stderr):
        failures.append(f"{mode_name}/{carrier}: unexpected error output")

    observed = re.findall(r"^\[?\(observed \(([^()]*)\)\)\]?$", result.stdout, re.M)
    before = "red blue red"
    after = ["blue red", "blue red red"] if dialect == "he" else ["blue", ""]
    # Removal constrains membership and multiplicity. A storage
    # strategy can move the last occurrence into the vacated slot.
    if (len(observed) != 4 or observed[:2] != [before, before] or
            [" ".join(sorted(row.split())) for row in observed[2:]] != after):
        failures.append(f"{mode_name}/{carrier}/color-bag: observed={observed!r}")

    try:
        answers, stores = parse_tagged(result.stdout)
    except ValueError as exc:
        failures.append(f"{mode_name}/{carrier}/parse: {exc}")
        return failures

    for name, _, _, _, expected_ans, expected_store in OCCURRENCE_CASES:
        actual_ans = answers[name]
        if actual_ans != expected_ans:
            failures.append(
                f"{mode_name}/{carrier}/{name}/answers: "
                f"expected {expected_ans!r}, got {actual_ans!r}")
        actual_store = stores[name]
        normalized_store = (
            [normalize_atom(atom) for atom in actual_store]
            if isinstance(actual_store, list) else actual_store
        )
        if normalized_store != expected_store:
            failures.append(
                f"{mode_name}/{carrier}/{name}/store: "
                f"expected {expected_store!r}, got {normalized_store!r} "
                f"(raw {actual_store!r})")
    return failures


def main(binary):
    binary_path = os.path.abspath(binary)
    failures = []
    with tempfile.TemporaryDirectory() as work:
        sources = {
            False: Path(work) / "extended.metta",
            True: Path(work) / "imported.metta",
        }
        for import_transform, path in sources.items():
            path.write_text(build_program(import_transform), encoding="utf-8")
        library = os.path.relpath(ROOT / "tests/reference/lib_transform_he.metta", work)
        reference = Path(work) / "authored.metta"
        reference.write_text(build_program(True).replace("(library lib_transform)", library))
        for mode, dialect, flags, imported in MODES:
            cases = (*CARRIERS, ("authored", None)) if dialect == "he" else CARRIERS
            for route, check in cases:
                env = os.environ.copy()
                if check:
                    carrier = f"{route}/{check}"
                    source = sources[imported]
                    env.update(CETTA_TRANSFORM_NATIVE="1", CETTA_TRANSFORM_TCALC_CARRIER=route,
                               CETTA_CHECK=f"transform.tcalc={check}")
                else:
                    carrier = route
                    source = reference
                    env.pop("CETTA_TRANSFORM_TCALC_CARRIER", None)
                    env.update(CETTA_TRANSFORM_NATIVE="0", CETTA_TRANSFORM_TRACE="1")
                result = subprocess.run([binary_path, *flags, str(source)], cwd=ROOT, env=env,
                                        capture_output=True, text=True, timeout=120)
                wrong = check_cell(mode, dialect, carrier, result)
                if carrier == "authored" and "[transform]" in result.stderr:
                    wrong.append(f"{mode}: reference invoked the native carrier")
                if wrong:
                    failures.append((mode, carrier, wrong, result.stdout, result.stderr))
    if failures:
        lines = []
        for mode_name, carrier, cell_failures, stdout, stderr in failures:
            lines.extend(cell_failures)
            if stderr.strip():
                lines.append(f"  stderr ({mode_name}/{carrier}): {stderr.strip()}")
            lines.append(f"  stdout ({mode_name}/{carrier}): {stdout.strip()}")
        raise AssertionError("\n".join(lines))
    print("PASS: ordered color reads, exact/open removal, and transform occurrence claims across HE and PeTTa")


if __name__ == "__main__":
    main(sys.argv[1])
