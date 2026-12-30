"""Shared input equations and expected values from arithmetic, patterns and binding.

Each runner compares its own results with these examples. No runner obtains
its expected values from the answers or the evaluator of the other.
"""
from pathlib import Path

from ordinary_checks import nat_sexp


def equations(name: str) -> str:
    return Path(__file__).with_name("ordinary").joinpath(f"{name}.metta").read_text()


expected_cases = {
    "mul-0-3": nat_sexp(0 * 3),
    "mul-2-3": nat_sexp(2 * 3),
    "mul-3-2": nat_sexp(3 * 2),
    "add3-1-2-1": nat_sexp(1 + 2 + 1),
    "tri-2-1-2": nat_sexp(2 + 1 + 2),
    "tri-invoke": nat_sexp(1 + 2 + 1),
    "mutual-eo": ("Pair", False, True),
    "mutual-eo-rev": ("Pair", False, True),
    "mutual-m3": ("Pair", True, False),
    "mutual-mix": nat_sexp(4 + 1),
}

expected_mc_cases = {
    "twice-0": nat_sexp(0),
    "twice-2": nat_sexp(4),
    "addr-0-0": nat_sexp(0),
    "addr-2-0": nat_sexp(2),
    "addr-0-2": nat_sexp(2),
    "addr-2-3": nat_sexp(5),
    "mul-0-3": nat_sexp(0),
    "mul-2-3": nat_sexp(6),
    "mul-3-2": nat_sexp(6),
    "alt3-0": nat_sexp(1),
    "alt3-1": nat_sexp(2),
    "alt3-2": nat_sexp(1),
    "alt3-3": nat_sexp(2),
    "mut-eo": ("Pair", False, True),
    "mut-eo-rev": ("Pair", False, True),
    "mut-mix": nat_sexp(5),
    "nc-caller": nat_sexp(1),
}

expected_gp = {
    "bnot-t": False,
    "bnot-f": True,
    "band-tf": False,
    "band-ft": False,
    "fst-ok": "zero",
    "swap-ok": ("Pair", False, nat_sexp(1)),
    "even2-3": False,
    "even2-4": True,
    "nested-t": nat_sexp(1),
    "nested-f": ("Pair", True, "zero"),
    "deep-ok": ("Pair", "zero", ("Pair", True, nat_sexp(1))),
    "combine-tz": "zero",
    "combine-ts": nat_sexp(1),
    "combine-fp": ("Pair", True, "zero"),
    "route-0": "zero",
    "route-1": "zero",
    "route-2": True,
    "route-3": True,
    "ping-2": True,
    "ping-3": False,
    "sh-pair": ("Pair", nat_sexp(1), "zero"),
    "nc-pat": nat_sexp(1),
    "invoke-pat": ("Pair", True, "zero"),
}

expected_ov_ms = {
    "ov-both": [("Pair", "zero", "zero"), ("Pair", nat_sexp(1), True)],
    "ov-left": [("Pair", "zero", nat_sexp(1))],
    "ov-right": [("Pair", nat_sexp(1), False)],
    "ov2-zero": ["zero", nat_sexp(1)],
    "ov2-true": [("succ", True)],
    "fv-zero": ["zero", nat_sexp(1)],
    "dup-t": ["zero", "zero"],
    "split-2": ["zero", nat_sexp(1), nat_sexp(1), nat_sexp(2)],
    "amb-ov-0": ["zero", nat_sexp(1), nat_sexp(2)],
    "f-empty-hit": [],
    "emp-ov-0": [nat_sexp(1)],
}

case_values = {
    "case-bool-t": "zero",
    "case-pair-swap": ("Pair", True, "zero"),
    "case-nested-hit": "zero",
    "case-partial-fall": False,
    "case-nested-case": nat_sexp(1),
    "case-let-outer": ("Pair", "zero", nat_sexp(2)),
    "case-fn-shadow": "zero",
}
