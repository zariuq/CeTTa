#!/usr/bin/env python3
"""Reject the word ``surface`` in authored names and descriptions.

The word is banned outright: every prior use was a stand-in for a more
precise noun.  The public builtin set is named ``builtin``; the two text
notations are ``rho``/``mrho`` syntax; and cost-rho's purse coordinate is
its ``location`` (Meredith: a purse is *located at* a rho name; the word
``surface`` appears in his cost papers only in the attack-surface idiom,
never as the purse coordinate).  If a genuinely spatial or geometric
surface ever enters this tree, add a narrow exemption below with the
mathematical justification. Pinned upstream filenames are evidence identities,
not authored vocabulary: their exact serialized fields are retained below.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
# Every authored top-level entry.  tests/support/check_precise_vocabulary_v1.py
# fails on a tracked top-level entry that is neither here nor in NOT_SCANNED.
SCAN_ROOTS = (
    ROOT / "Makefile",
    ROOT / "README.md",
    ROOT / "SHOWCASE.md",
    ROOT / "MORK_TUTORIAL.md",
    ROOT / ".gitattributes",
    ROOT / ".gitignore",
    ROOT / "LIST_BENCHMARK_SOURCES.md",
    ROOT / "MANIFEST.in",
    ROOT / "pyproject.toml",
    ROOT / "setup.py",
    ROOT / ".github",
    ROOT / "benchmarks",
    ROOT / "bin",
    ROOT / "deploy",
    ROOT / "docs",
    ROOT / "examples",
    ROOT / "experiments",
    ROOT / "he_typing_findings",
    ROOT / "include",
    ROOT / "langdef",
    ROOT / "lib",
    ROOT / "make",
    ROOT / "mk",
    ROOT / "native",
    ROOT / "python",
    ROOT / "rust",
    ROOT / "scripts",
    ROOT / "showcase",
    ROOT / "specs",
    ROOT / "src",
    ROOT / "tests",
    ROOT / "tools",
    ROOT / "verification",
)

# Top-level entries not authored here, which are not read.
NOT_SCANNED = {
    "LICENSE": "licence text",
    "LICENSES": "licence texts",
    "VERSION": "the version number",
    "_archive": "frozen earlier work",
    "cesta": "Cesta's sources; their words are Cesta's",
    "vendor": "pinned copies of other projects' sources",
    "ext": "upstream libraries",
    "parity_logs": "recorded program output",
    "reorg_path_mapping.tsv": "a record of earlier paths",
    "repos": "what git-import! clones, and its test library",
    "vendor": "upstream libraries",
}

# No current exemptions.  A future exemption must name a genuinely
# spatial/geometric surface and cite its mathematical meaning.
DOMAIN_SURFACE_PATHS: set[Path] = set()

# repos/ is where git-import! clones what a program imports (./repos under
# the working directory): upstream text, not authored here.
SKIP_DIRS = {".git", "__pycache__", "repos", "runtime", "target"}
SKIP_SUFFIXES = {
    ".a",
    ".d",
    ".gcda",
    ".gcno",
    ".o",
    ".pdf",
    ".pyc",
    ".so",
}
WORD = re.compile(r"surface", re.IGNORECASE)

# Preserve the real upstream identifier in the observation ledger's source
# field and in the corpus manifest's entry for that example. This does not
# exempt either file, other JSON fields, nearby prose, or a different
# upstream spelling.
PINNED_REFERENCE_FIELDS = {
    Path("tests/petta/corrected_stable_observations.json"): re.compile(
        r'\s*"source":\s*"examples/import_error_surface\.metta",?\s*'),
    Path("tests/petta/corpus/manifest.json"): re.compile(
        r'\s*\{"name":\s*"import_error_surface\.metta",\s*"mode":\s*"[a-z-]+",'
        r'\s*"timeout":\s*[0-9]+\},?\s*'),
}


def pinned_reference_field(relative: Path, line: str) -> bool:
    rule = PINNED_REFERENCE_FIELDS.get(relative)
    return rule is not None and rule.fullmatch(line) is not None


def files_under(path: Path):
    if path.is_file():
        yield path
        return
    if not path.exists():
        return
    for candidate in path.rglob("*"):
        if not candidate.is_file():
            continue
        rel = candidate.relative_to(ROOT)
        if any(part in SKIP_DIRS for part in rel.parts):
            continue
        if candidate.suffix in SKIP_SUFFIXES:
            continue
        yield candidate


def main() -> int:
    this_file = Path(__file__).resolve()
    hits: list[str] = []
    for scan_root in SCAN_ROOTS:
        for path in files_under(scan_root):
            if path.resolve() == this_file:
                continue
            rel = path.relative_to(ROOT)
            if WORD.search(path.name) and rel not in DOMAIN_SURFACE_PATHS:
                hits.append(f"{rel}: banned filename")
            if rel in DOMAIN_SURFACE_PATHS:
                continue
            try:
                source = path.read_text(encoding="utf-8", errors="ignore")
            except OSError as exc:
                hits.append(f"{rel}: read failed: {exc}")
                continue
            for line_number, line in enumerate(source.splitlines(), start=1):
                if WORD.search(line) and not pinned_reference_field(rel, line):
                    hits.append(f"{rel}:{line_number}:{line}")

    if hits:
        print(
            "Banned syntax/interface metaphor found; use the concrete noun:",
            file=sys.stderr,
        )
        for hit in hits:
            print(hit, file=sys.stderr)
        return 1

    print("PASS: no use of 'surface' as a syntax/interface metaphor")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
