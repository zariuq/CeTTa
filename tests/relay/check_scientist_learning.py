#!/usr/bin/env python3
"""Independent oracle, mutation, and negative-control suite for
examples/relay/observations/scientist_learning.metta.

Independently verifies:
  1. Multi-ticket executable world models, calibration, canonical experiment
     synthesis, linear instrument consumption, and duplicate-occurrence
     sensitivity (science).
  2. Exact WM-PLN evidence counts <-> calibrated STV bijection, duplicate
     derivation multiplicity vs minimal support vs joint-world mass (evidence),
     and exhaustive disjoint-support revision across live cuts vs naive
     overlap-ignoring hplus (revision).
  3. Exact rational RREF affine-recurrence discovery, strict train/held-out
     separation (strict AST whitelist + held-out perturbation invariance across
     integer and rational regimes), native vs general exact execution, portable
     image round-trips, and rival-world falsification (learn + skill).
  4. Live withdrawal flipping the winning conclusion and re-selecting the
     learned model, non-monotonic second withdrawal, four-surface syntax
     round-tripping, randomized differential sweeps (including uncalibrated
     negatives), and total boundary controls.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "benchmarks/relay"))
from transfer import verify_transfer_example

EXAMPLE = ROOT / "examples/relay/observations/scientist_learning.metta"

EXPECTED_TAGS = [
    "Step1A", "Step1B", "Step1C", "Step1D", "Step1E", "Step1F", "Step1G", "Step1H", "Step1I",
    "Step2A", "Step2B", "Step2C",
    "Step3A", "Step3B", "Step3C",
    "Step4A", "Step4B", "Step4C", "Step4D", "Step4E",
    "Step5A", "Step5B", "Step5C", "Step5D",
]


class VerificationError(RuntimeError):
    """Raised when an independent oracle or control check fails."""


class CounterContext:
    def __init__(self) -> None:
        self.passed = 0

    def check(self, cond: bool, msg: str) -> None:
        if not cond:
            raise VerificationError(msg)
        self.passed += 1

    def equal(self, got, expected, label: str) -> None:
        if got != expected:
            raise VerificationError(f"{label}: expected {expected!r}, got {got!r}")
        self.passed += 1


# ---------------------------------------------------------------------------
# Independent S-expression parser and canonical shortlex formatter
# ---------------------------------------------------------------------------

TOKEN_RE = re.compile(r"\s*(;[^\n]*|\"(?:\\.|[^\"\\])*\"|[()]|[^\s()\";]+)")


def parse_sexps(text: str) -> list:
    tokens: list[str] = []
    pos = 0
    n = len(text)
    while pos < n:
        while pos < n and text[pos].isspace():
            pos += 1
        if pos >= n:
            break
        m = TOKEN_RE.match(text, pos)
        if not m:
            raise VerificationError(f"Unexpected token near {text[pos:pos + 40]!r}")
        pos = m.end()
        tok = m.group(1)
        if tok.startswith(";"):
            continue
        tokens.append(tok)

    idx = 0

    def read_one():
        nonlocal idx
        if idx >= len(tokens):
            raise VerificationError("Unexpected EOF while parsing S-expression")
        tok = tokens[idx]
        idx += 1
        if tok == "(":
            items = []
            while True:
                if idx >= len(tokens):
                    raise VerificationError("Unclosed '(' in S-expression")
                if tokens[idx] == ")":
                    idx += 1
                    return tuple(items)
                items.append(read_one())
        if tok == ")":
            raise VerificationError("Unexpected ')' in S-expression")
        return tok

    out = []
    while idx < len(tokens):
        out.append(read_one())
    return out


def parse_result_line(line: str) -> list:
    stripped = line.strip()
    if not (stripped.startswith("[") and stripped.endswith("]")):
        raise VerificationError(f"Expected bracketed Relay answer line, got: {line!r}")
    inner = stripped[1:-1].strip()
    if not inner:
        return []
    return parse_sexps(inner)


def parse_tags(lines: list[str], *, expected_tags: list[str] | None = None) -> dict[str, tuple]:
    out: dict[str, tuple] = {}
    for line in lines:
        parsed = parse_result_line(line)
        if len(parsed) != 1:
            raise VerificationError(f"Expected single answer on tagged line, got {len(parsed)}: {line!r}")
        item = parsed[0]
        if not (isinstance(item, tuple) and len(item) >= 2 and isinstance(item[0], str)):
            raise VerificationError(f"Expected tagged step tuple, got: {item!r}")
        tag = item[0]
        if tag in out:
            raise VerificationError(f"Duplicate step tag {tag!r}")
        out[tag] = item[1:]
    if expected_tags is not None and list(out.keys()) != expected_tags:
        raise VerificationError(
            f"Tag sequence mismatch: expected {expected_tags!r}, got {list(out.keys())!r}"
        )
    return out


def shortlex_key(sym: str) -> tuple[int, str]:
    return (len(sym), sym)


def check_revision_equal(got, expected, label: str, ctx: CounterContext) -> None:
    """Compare revision outcomes semantically: exact topic, exact rational weight,
    exact canonical names/basis/STV on each Estimate, and exact bag equality
    across tied Alternatives without coupling to internal expression sort order."""
    ctx.check(isinstance(got, tuple) and isinstance(expected, tuple), f"{label}: tuple expected")
    ctx.equal(got[0], expected[0], f"{label} tag")
    if expected[0] == "NoEvidence":
        ctx.equal(got, expected, label)
        return
    ctx.equal(got[1], expected[1], f"{label} topic")
    ctx.equal(got[2], expected[2], f"{label} weight")
    ctx.equal(len(got[3]), len(expected[3]), f"{label} tie count")
    ctx.equal(Counter(got[3]), Counter(expected[3]), f"{label} estimate bag")


def check_selection_equal(got, expected, label: str, ctx: CounterContext) -> None:
    ctx.check(isinstance(got, tuple) and isinstance(expected, tuple), f"{label}: tuple expected")
    ctx.equal(got[0], expected[0], f"{label} tag")
    if expected[0] == "Ambiguous" and len(expected) == 4 and expected[1] == "Tie":
        ctx.equal(got[1], expected[1], f"{label} kind")
        ctx.equal(got[2], expected[2], f"{label} weight")
        ctx.equal(Counter(got[3]), Counter(expected[3]), f"{label} tie bag")
        return
    ctx.equal(got, expected, label)


def fmt_fraction(q: Fraction) -> str:
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def parse_fraction(tok: str) -> Fraction:
    return Fraction(tok)


def fmt_sexp(node) -> str:
    if isinstance(node, tuple):
        return "(" + " ".join(fmt_sexp(x) for x in node) + ")"
    if isinstance(node, Fraction):
        return fmt_fraction(node)
    return str(node)


# ---------------------------------------------------------------------------
# Subprocess runner
# ---------------------------------------------------------------------------

def run_relay_file(
    binary: Path,
    source_path: Path,
    *,
    cwd: Path,
    syntax: str | None = None,
    timeout: int = 60,
) -> list[str]:
    cmd = [str(binary), "--quiet", "--lang", "relay"]
    if syntax is not None:
        cmd.extend(["--syntax", syntax])
    cmd.append(str(source_path))
    proc = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True, timeout=timeout)
    if proc.returncode != 0 or proc.stderr:
        raise VerificationError(
            f"Relay execution failed ({source_path.name}, rc={proc.returncode}): "
            f"stderr={proc.stderr[:400]!r} stdout={proc.stdout[-400:]!r}"
        )
    return proc.stdout.splitlines()


def run_relay_code(
    binary: Path,
    code: str,
    *,
    cwd: Path,
    timeout: int = 60,
) -> list[str]:
    with tempfile.TemporaryDirectory() as work:
        src = Path(work) / "prog.metta"
        src.write_text(code, encoding="utf-8")
        return run_relay_file(binary, src, cwd=cwd, timeout=timeout)


def print_relay_syntax(binary: Path, source_path: Path, syntax: str, *, cwd: Path) -> str:
    cmd = [str(binary), "--lang", "relay", "--print-syntax", syntax, str(source_path)]
    proc = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True, timeout=60)
    if proc.returncode != 0 or proc.stderr:
        raise VerificationError(
            f"--print-syntax {syntax} failed (rc={proc.returncode}): {proc.stderr[:400]!r}"
        )
    return proc.stdout


# ---------------------------------------------------------------------------
# Independent Science Oracle (multi-ticket worlds, synthesis, linear trial)
# ---------------------------------------------------------------------------

def extract_edges(forms: list) -> dict[tuple[str, str, str], list[tuple[str, str]]]:
    edges: dict[tuple[str, str, str], list[tuple[str, str]]] = {}
    for form in forms:
        if isinstance(form, tuple) and len(form) == 6 and form[0] == "Edge":
            _, model, state, action, obs, nxt = form
            edges.setdefault((model, state, action), []).append((obs, nxt))
    return edges


def extract_nullary_def(forms: list, fn_name: str):
    for form in forms:
        if (isinstance(form, tuple) and len(form) == 3 and form[0] == "="
                and form[1] == (fn_name,)):
            return form[2]
    raise VerificationError(f"Nullary definition {fn_name!r} not found in source")


def oracle_calibrated(
    edges: dict[tuple[str, str, str], list[tuple[str, str]]],
    width: int,
    model: str,
    state: str,
    word: tuple[str, ...],
) -> bool:
    if width <= 0:
        return False
    if not word:
        return True
    rows = edges.get((model, state, word[0]), [])
    if len(rows) != width:
        return False
    return all(oracle_calibrated(edges, width, model, nxt, word[1:]) for _, nxt in rows)


def oracle_predictions(
    edges: dict[tuple[str, str, str], list[tuple[str, str]]],
    model: str,
    word: tuple[str, ...],
) -> tuple[tuple[str, ...], ...]:
    paths: list[tuple[str, tuple[str, ...]]] = [("start", ())]
    for act in word:
        nxt_paths: list[tuple[str, tuple[str, ...]]] = []
        for st, obs_acc in paths:
            for obs, dst in edges.get((model, st, act), []):
                nxt_paths.append((dst, obs_acc + (obs,)))
        paths = nxt_paths
    outs = [obs_acc for _, obs_acc in paths]
    outs.sort(key=lambda seq: tuple(shortlex_key(x) for x in seq))
    return tuple(outs)


def oracle_explain(
    edges: dict[tuple[str, str, str], list[tuple[str, str]]],
    width: int,
    m1: str,
    m2: str,
    word: tuple[str, ...],
):
    if not (oracle_calibrated(edges, width, m1, "start", word)
            and oracle_calibrated(edges, width, m2, "start", word)):
        return ("Unknown", word)
    left = oracle_predictions(edges, m1, word)
    right = oracle_predictions(edges, m2, word)
    if left == right:
        return ("Same", word, left)
    return ("Separates", word, left, right)


def oracle_synthesize(
    edges: dict[tuple[str, str, str], list[tuple[str, str]]],
    width: int,
    m1: str,
    m2: str,
    alphabet: tuple[str, ...],
    limit: int,
):
    for depth in range(1, limit + 1):
        hits = []
        for word in product(alphabet, repeat=depth):
            res = oracle_explain(edges, width, m1, m2, word)
            if res[0] == "Separates":
                hits.append(word)
        if hits:
            hits.sort(key=lambda w: tuple(shortlex_key(x) for x in w))
            return ("Experiment", hits[0])
    return ("Unknown", str(limit))


def oracle_revise(
    edges: dict[tuple[str, str, str], list[tuple[str, str]]],
    width: int,
    m1: str,
    m2: str,
    word: tuple[str, ...],
    obs: tuple[str, ...],
):
    if not (oracle_calibrated(edges, width, m1, "start", word)
            and oracle_calibrated(edges, width, m2, "start", word)):
        return ("Unknown", word)
    left = Counter(oracle_predictions(edges, m1, word))[obs]
    right = Counter(oracle_predictions(edges, m2, word))[obs]
    if left + right == 0:
        return ("Anomaly", obs)
    return ("Posterior", m1, str(left), str(left + right))


# ---------------------------------------------------------------------------
# Independent WM-PLN Evidence & Exhaustive Disjoint-Support Revision Oracle
# ---------------------------------------------------------------------------

def oracle_evidence_to_stv(pos: int, total: int, scale: Fraction) -> tuple[Fraction, Fraction]:
    if total <= 0 or scale <= 0 or pos < 0 or pos > total:
        raise VerificationError(f"Invalid evidence ({pos}, {total}, {scale})")
    return (Fraction(pos, total), Fraction(total, total + scale))


def oracle_stv_to_counts(s: Fraction, c: Fraction, scale: Fraction) -> tuple[Fraction, Fraction]:
    w = scale * c / (1 - c)
    return (s * w, w)


def oracle_observation(post, weight: Fraction, scale: Fraction) -> tuple[Fraction, Fraction]:
    return Fraction(int(post[2]), int(post[3])), weight / (weight + scale)


def oracle_ev_derive(proof) -> list[tuple[object, frozenset[str]]]:
    head = proof[0]
    if head == "Given" and len(proof) == 2:
        return [(proof, frozenset([proof[1]]))]
    if head == "Via" and len(proof) == 3:
        link, body = proof[1], proof[2]
        return [(("Via", link, p), sup | {link}) for p, sup in oracle_ev_derive(body)]
    if head == "Either" and len(proof) == 3:
        return oracle_ev_derive(proof[1]) + oracle_ev_derive(proof[2])
    if head == "Both" and len(proof) == 3:
        out = []
        for p, s in oracle_ev_derive(proof[1]):
            for q, t in oracle_ev_derive(proof[2]):
                out.append((("Both", p, q), s | t))
        return out
    raise VerificationError(f"Malformed evidence proof: {proof!r}")


def oracle_ev_holds(proof, live: set[str]) -> bool:
    return any(sup.issubset(live) for _, sup in oracle_ev_derive(proof))


def oracle_ev_count(proof, live: set[str]) -> int:
    return sum(1 for _, sup in oracle_ev_derive(proof) if sup.issubset(live))


def oracle_ev_explain(proof, live: set[str]) -> Counter:
    witnesses = []
    for tree, sup in oracle_ev_derive(proof):
        if sup.issubset(live):
            witnesses.append(("Proof", tree, tuple(sorted(sup, key=shortlex_key))))
    return Counter(witnesses)


def oracle_ev_minimal(proof) -> Counter:
    unique = set(sup for _, sup in oracle_ev_derive(proof))
    minimal = [s for s in unique if not any(t < s for t in unique)]
    return Counter(tuple(sorted(s, key=shortlex_key)) for s in minimal)


def oracle_ev_mass(proof, weighted_states: list[tuple[int, set[str]]]) -> int:
    return sum(w for w, live in weighted_states if oracle_ev_holds(proof, live))


def oracle_revision(
    topic: str,
    scale: Fraction,
    offers: list[tuple[str, frozenset[str], Fraction, Fraction]],
    live: set[str],
):
    """Exhaustive 2^N disjoint-support search over all subsets of offers."""
    best = Fraction(0)
    winners: list[tuple] = []
    for bits in product((False, True), repeat=len(offers)):
        sel = [o for o, b in zip(offers, bits) if b]
        if not sel:
            continue
        used: set[str] = set()
        disjoint = True
        for _, sup, _, _ in sel:
            if not sup.issubset(live) or (used & sup):
                disjoint = False
                break
            used |= sup
        if not disjoint:
            continue
        total_w = Fraction(0)
        total_p = Fraction(0)
        for _, _, s, c in sel:
            p, w = oracle_stv_to_counts(s, c, scale)
            total_p += p
            total_w += w
        if total_w <= 0 or total_w < best:
            continue
        if total_w > best:
            best = total_w
            winners = []
        names = tuple(sorted((o[0] for o in sel), key=shortlex_key))
        basis = tuple(sorted(used, key=shortlex_key))
        stv = ("STV", fmt_fraction(total_p / total_w), fmt_fraction(total_w / (total_w + scale)))
        winners.append(("Estimate", names, basis, stv))
    if not winners:
        return ("NoEvidence", topic)
    winners.sort(key=lambda est: fmt_sexp(est))
    return ("Alternatives", topic, fmt_fraction(best), tuple(winners))


def oracle_naive_hplus(
    scale: Fraction,
    offers: list[tuple[str, frozenset[str], Fraction, Fraction]],
):
    total_p = Fraction(0)
    total_w = Fraction(0)
    for _, _, s, c in offers:
        p, w = oracle_stv_to_counts(s, c, scale)
        total_p += p
        total_w += w
    return (
        "NaiveEstimate",
        fmt_fraction(total_w),
        ("STV", fmt_fraction(total_p / total_w), fmt_fraction(total_w / (total_w + scale))),
    )


def oracle_select_world(rev_res):
    if rev_res[0] == "NoEvidence" and rev_res[1] == "sticky":
        return ("Undecided", "sticky")
    if rev_res[0] == "Alternatives" and rev_res[1] == "sticky":
        _, _topic, weight, estimates = rev_res
        if len(estimates) == 0:
            return ("InvalidSelection", "EmptyAlternatives")
        if len(estimates) == 1:
            _, names, basis, (_, s_tok, c_tok) = estimates[0]
            s = parse_fraction(s_tok)
            if s > Fraction(1, 2):
                return ("Selected", "sticky", ("STV", s_tok, c_tok), weight, names, basis)
            if s < Fraction(1, 2):
                return ("Selected", "drift", ("STV", s_tok, c_tok), weight, names, basis)
            return ("Ambiguous", "Neutral", ("STV", s_tok, c_tok))
        return ("Ambiguous", "Tie", weight, estimates)
    return ("InvalidSelection", rev_res)


# ---------------------------------------------------------------------------
# Independent Exact Rational Affine-Recurrence Learner Oracle (RREF)
# ---------------------------------------------------------------------------

def extract_named_sequences(forms: list, fn_name: str) -> dict[str, tuple[Fraction, ...]]:
    out: dict[str, tuple[Fraction, ...]] = {}
    for form in forms:
        if (isinstance(form, tuple) and len(form) == 3 and form[0] == "="
                and isinstance(form[1], tuple) and len(form[1]) == 2
                and form[1][0] == fn_name):
            rhs = form[2]
            if isinstance(rhs, tuple) and len(rhs) == 2 and rhs[0] == "quote":
                out[form[1][1]] = tuple(parse_fraction(x) for x in rhs[1])
    return out


def oracle_solve_order(seq: tuple[Fraction, ...], k: int):
    if k < 0 or len(seq) <= k:
        return "Insufficient"
    rows = [[Fraction(1), *seq[i:i + k + 1]] for i in range(len(seq) - k)]
    width = k + 1
    m = [list(r) for r in rows]
    for col in range(width):
        pivot = next((i for i in range(col, len(m)) if m[i][col] != 0), None)
        if pivot is None:
            return "RankDeficient"
        m[col], m[pivot] = m[pivot], m[col]
        piv = m[col][col]
        unit = [v / piv for v in m[col]]
        m[col] = unit
        for i in range(len(m)):
            if i != col and m[i][col] != 0:
                factor = m[i][col]
                m[i] = [v - factor * u for v, u in zip(m[i], unit)]
    if any(r[width] != 0 for r in m[width:]):
        return "Inconsistent"
    cs = tuple(m[col][width] for col in range(width))
    return ("Recurrence", seq[:k], cs)


def oracle_discover(seq: tuple[Fraction, ...], max_order: int):
    for k in range(max_order + 1):
        if 2 * k >= len(seq):
            break
        sol = oracle_solve_order(seq, k)
        if isinstance(sol, tuple) and sol[0] == "Recurrence":
            init, cs = sol[1], sol[2]
            if oracle_extend(init, cs, len(seq) - k) == seq[k:]:
                return sol
    return "Unresolved"


def oracle_extend(window: tuple[Fraction, ...], cs: tuple[Fraction, ...], count: int) -> tuple[Fraction, ...]:
    win = list(window)
    preds: list[Fraction] = []
    for _ in range(count):
        nxt = cs[0] + sum(c * x for c, x in zip(cs[1:], win))
        preds.append(nxt)
        if win:
            win = win[1:] + [nxt]
    return tuple(preds)


def oracle_eval_holdout(
    train_prefix: tuple[Fraction, ...],
    rule: tuple,
    labels: tuple[Fraction, ...],
):
    _, init, cs = rule
    k = len(init)
    win = train_prefix[-k:] if k > 0 else ()
    preds = oracle_extend(win, cs, len(labels))
    seen = list(train_prefix)
    for offset, (guess, actual) in enumerate(zip(preds, labels)):
        seen.append(actual)
        if guess != actual:
            return (
                "Counterexample",
                str(len(train_prefix) + offset),
                fmt_fraction(guess),
                fmt_fraction(actual),
                ("Observations", tuple(fmt_fraction(x) for x in seen)),
            )
    return ("HeldOutMatched", str(len(labels)), tuple(fmt_fraction(x) for x in preds))


def fmt_candidate(prefix: tuple[Fraction, ...], rule: tuple):
    _, init, cs = rule
    return (
        "Candidate",
        tuple(fmt_fraction(x) for x in prefix),
        ("Recurrence", tuple(fmt_fraction(x) for x in init), tuple(fmt_fraction(x) for x in cs)),
    )


# ---------------------------------------------------------------------------
# Strict Whitelist AST Audit for Held-Out Separation
# ---------------------------------------------------------------------------

def ast_contains_any(node, targets: set[str]) -> bool:
    if isinstance(node, tuple):
        return any(ast_contains_any(x, targets) for x in node)
    return node in targets


def verify_no_holdout_leakage_in_ast(forms: list, ctx: CounterContext) -> None:
    """Strict whitelist audit:
      1. Every occurrence of `heldout-labels` outside its own definitions
         `(= (heldout-labels <w>) ...)` MUST appear ONLY as the 2nd argument of
         a direct `(eval-holdout <hyp> (heldout-labels ...))` call (forbidding
         any binding/aliasing into training paths).
      2. Neither `eval-holdout` nor `eval-holdout-step` may invoke or reference
         any training head (`skill:fit`, `learn:discover`, `learn:fit`,
         `skill:admit`, `train-selected`).
    """
    train_heads = {"skill:fit", "learn:discover", "learn:fit", "skill:admit", "train-selected"}
    eval_calls = 0
    eval_defs = 0

    def check_expr(node, *, parent_head: str | None = None, arg_index: int | None = None):
        nonlocal eval_calls
        if node == "heldout-labels":
            raise VerificationError("Bare reference to heldout-labels outside eval-holdout")
        if not isinstance(node, tuple) or not node:
            return
        head = node[0]
        if head == "heldout-labels":
            ctx.check(
                parent_head == "eval-holdout" and arg_index == 2,
                f"heldout-labels used outside 2nd arg of eval-holdout: {fmt_sexp(node)}",
            )
            eval_calls += 1
            for child in node[1:]:
                check_expr(child)
            return
        if head in train_heads:
            ctx.check(
                not ast_contains_any(node, {"eval-holdout", "eval-holdout-step"}),
                f"Training call must not contain eval-holdout: {fmt_sexp(node)}",
            )
        if isinstance(head, tuple):
            check_expr(head)
        for i, child in enumerate(node[1:], start=1):
            check_expr(child, parent_head=head if isinstance(head, str) else None, arg_index=i)

    for form in forms:
        if isinstance(form, tuple) and len(form) == 3 and form[0] == "=" and isinstance(form[1], tuple):
            def_head = form[1][0]
            if def_head == "heldout-labels":
                ctx.check(
                    not ast_contains_any(form[2], train_heads),
                    "heldout-labels definition must not reference training primitives",
                )
                continue
            if def_head in {"eval-holdout", "eval-holdout-step"}:
                eval_defs += 1
                ctx.check(
                    not ast_contains_any(form[2], train_heads),
                    f"{def_head} must not reference training primitives",
                )
            check_expr(form[2])
        else:
            check_expr(form)

    ctx.check(eval_defs == 2, f"Expected 2 eval-holdout definitions audited, found {eval_defs}")
    ctx.check(eval_calls >= 5, f"Expected >=5 whitelisted eval-holdout call sites, found {eval_calls}")


def verify_leakage_audit_self_test(source_text: str, ctx: CounterContext) -> None:
    """Negative self-test: injecting heldout-labels into let*'s first binding inside
    train-selected MUST be rejected by verify_no_holdout_leakage_in_ast."""
    leaked = source_text.replace(
        "(let* (($prefix (train-prefix $world))",
        "(let* (($prefix (heldout-labels $world))",
        1,
    )
    ctx.check(leaked != source_text, "leakage self-test mutation took effect")
    caught = False
    try:
        verify_no_holdout_leakage_in_ast(parse_sexps(leaked), CounterContext())
    except VerificationError:
        caught = True
    ctx.check(caught, "AST whitelist audit must reject heldout-labels inside let* first binding")


# ---------------------------------------------------------------------------
# Pillar 1: Full Example vs Independent Oracle (+ Out-of-Root Check)
# ---------------------------------------------------------------------------

def verify_example(binary: Path, ctx: CounterContext) -> tuple[str, list[str], dict]:
    source_text = EXAMPLE.read_text(encoding="utf-8")
    forms = parse_sexps(source_text)
    verify_no_holdout_leakage_in_ast(forms, ctx)
    verify_leakage_audit_self_test(source_text, ctx)

    edges = extract_edges(forms)
    audit_proof = extract_nullary_def(forms, "audit-proof")
    trains = extract_named_sequences(forms, "train-prefix")
    holdouts = extract_named_sequences(forms, "heldout-labels")
    ctx.equal(set(trains.keys()), {"sticky", "drift", "damped"}, "train-prefix regimes")
    ctx.equal(set(holdouts.keys()), {"sticky", "drift", "damped"}, "heldout-labels regimes")

    lines = run_relay_file(binary, EXAMPLE, cwd=ROOT)
    with tempfile.TemporaryDirectory() as other_cwd:
        other_lines = run_relay_file(binary, EXAMPLE.resolve(), cwd=Path(other_cwd))
    ctx.equal(other_lines, lines, "out-of-root parity")

    by_tag = parse_tags(lines, expected_tags=EXPECTED_TAGS)

    # Stage 1 oracle checks
    alphabet = ("probe", "pulse")
    ctx.equal(by_tag["Step1A"], (oracle_explain(edges, 4, "sticky", "drift", ("probe",)),), "Step1A")
    ctx.equal(by_tag["Step1B"], (oracle_explain(edges, 4, "sticky", "drift", ("pulse",)),), "Step1B")
    ctx.equal(by_tag["Step1C"], (oracle_synthesize(edges, 4, "sticky", "drift", alphabet, 1),), "Step1C")
    exp_syn = oracle_synthesize(edges, 4, "sticky", "drift", alphabet, 2)
    ctx.equal(by_tag["Step1D"], (exp_syn,), "Step1D")
    ctx.equal(exp_syn, ("Experiment", ("probe", "probe")), "Step1D canonical word")
    word = exp_syn[1]
    ctx.equal(by_tag["Step1E"], (oracle_explain(edges, 4, "sticky", "drift", word),), "Step1E")

    post_11 = oracle_revise(edges, 4, "sticky", "drift", word, ("1", "1"))
    ctx.equal(by_tag["Step1F"], (("Evidence", word, ("1", "1"), post_11),), "Step1F")
    ctx.equal(
        by_tag["Step1G"],
        ((("Sample", "s0", "probe", "1"), ("Sample", "s1", "probe", "1"), ("State", "s2")),),
        "Step1G committed linear facts",
    )
    ctx.equal(by_tag["Step1H"], (("Unknown", "no-match"),), "Step1H consumed linear instrument")

    post_10 = oracle_revise(edges, 4, "sticky", "drift", word, ("1", "0"))
    s_10, c_10 = oracle_observation(post_10, Fraction(4), Fraction(4))
    ctx.equal(
        by_tag["Step1I"],
        (
            post_10,
            ("Report", "alt_exp", "sticky", ("Via", "cal", ("Given", "exp")),
             ("STV", fmt_fraction(s_10), fmt_fraction(c_10))),
        ),
        "Step1I opposite data + WM-PLN bridge",
    )

    # Stage 2 oracle checks
    scale = Fraction(4)
    lab_s, lab_c = oracle_observation(post_11, Fraction(4), scale)
    aux_s, aux_c = oracle_evidence_to_stv(4, 4, scale)
    br_s, br_c = oracle_evidence_to_stv(1, 5, scale)
    offers = [
        ("lab_exp", frozenset(["cal", "exp"]), lab_s, lab_c),
        ("aux_sensor", frozenset(["aux"]), aux_s, aux_c),
        ("bridge", frozenset(["aux", "exp"]), br_s, br_c),
    ]
    weighted_states = [
        (1, set()),
        (1, {"aux"}),
        (1, {"cal", "exp"}),
        (1, {"aux", "exp"}),
        (1, {"aux", "cal", "exp"}),
    ]
    ctx.equal(by_tag["Step2A"], ("1", "1", "1", "0"), "Step2A ledger asserts & duplicate refusal")

    live_all = {"aux", "cal", "exp"}
    exp_min = oracle_ev_minimal(audit_proof)
    exp_holds = "True" if oracle_ev_holds(audit_proof, live_all) else "False"
    exp_cnt = str(oracle_ev_count(audit_proof, live_all))
    exp_explain_all = oracle_ev_explain(audit_proof, live_all)
    exp_mass = str(oracle_ev_mass(audit_proof, weighted_states))
    s2b = by_tag["Step2B"]
    ctx.equal(Counter(s2b[0]), exp_min, "Step2B ev:minimal bag")
    ctx.equal(s2b[1], exp_holds, "Step2B ev:holds")
    ctx.equal(s2b[2], exp_cnt, "Step2B ev:count preserves duplicates")
    ctx.equal(Counter(s2b[3]), exp_explain_all, "Step2B ev:explain exact witness bag")
    ctx.equal(s2b[4], exp_mass, "Step2B ev:mass counts each live world once")

    rev_before = oracle_revision("sticky", scale, offers, live_all)
    naive_est = oracle_naive_hplus(scale, offers)
    s2c = by_tag["Step2C"]
    check_revision_equal(s2c[0], rev_before, "Step2C rev-before", ctx)
    ctx.equal(s2c[1], "Supported", "Step2C confirm before")
    ctx.equal(s2c[2], "NotSupported", "Step2C reject naive double-count claim")
    check_revision_equal(s2c[3], rev_before, "Step2C reversed report order", ctx)
    ctx.equal(s2c[4], naive_est, "Step2C naive-hplus")
    ctx.check(rev_before[2] != naive_est[1], "overlap-aware weight must differ from naive weight")

    # Stage 3 oracle checks (sticky trained on prefix ONLY, evaluated on held-out)
    sel_before = oracle_select_world(rev_before)
    rule_sticky = oracle_discover(trains["sticky"], 3)
    ctx.equal(
        by_tag["Step3A"],
        (sel_before, fmt_candidate(trains["sticky"], rule_sticky)),
        "Step3A selection + sticky learned rule",
    )
    ho_sticky = oracle_eval_holdout(trains["sticky"], rule_sticky, holdouts["sticky"])
    fc_sticky = tuple(
        fmt_fraction(x)
        for x in oracle_extend(trains["sticky"][-len(rule_sticky[1]):], rule_sticky[2], len(holdouts["sticky"]))
    )
    ctx.equal(
        by_tag["Step3B"],
        (ho_sticky, fc_sticky, fc_sticky, ("Executions", "4", "0", "0", "native")),
        "Step3B sticky held-out evaluation + native specialization",
    )
    ho_sticky_on_drift = oracle_eval_holdout(trains["sticky"], rule_sticky, holdouts["drift"])
    ctx.equal(
        by_tag["Step3C"],
        (
            ho_sticky_on_drift,
            fmt_candidate(trains["sticky"], rule_sticky),
            ("Answers", (fmt_fraction(holdouts["sticky"][3]),)),
            ("LocalScope", "6"),
            ("Answers", (fmt_fraction(holdouts["sticky"][0]),)),
            fmt_fraction(holdouts["sticky"][0]),
        ),
        "Step3C rival falsification, untouched prefix, image load, lexical isolation",
    )

    # Stage 4 oracle checks (live withdrawal flips conclusion and learned model)
    live_no_cal = {"aux", "exp"}
    ctx.equal(
        by_tag["Step4A"][:4],
        ("1", "0", ("aux", "exp"), str(oracle_ev_count(audit_proof, live_no_cal))),
        "Step4A withdrawal",
    )
    ctx.equal(
        Counter(by_tag["Step4A"][4]),
        oracle_ev_explain(audit_proof, live_no_cal),
        "Step4A exact surviving witness bag",
    )

    rev_after = oracle_revision("sticky", scale, offers, live_no_cal)
    check_revision_equal(by_tag["Step4B"][0], rev_after, "Step4B rev-after", ctx)
    ctx.equal(by_tag["Step4B"][1:], ("NotSupported", "Supported"), "Step4B confirm stale vs fresh")

    sel_after = oracle_select_world(rev_after)
    ctx.equal(sel_before[1], "sticky", "pre-withdrawal winner is sticky")
    ctx.equal(sel_after[1], "drift", "post-withdrawal winner flips to drift")
    rule_drift = oracle_discover(trains["drift"], 3)
    ho_drift = oracle_eval_holdout(trains["drift"], rule_drift, holdouts["drift"])
    fc_drift = tuple(
        fmt_fraction(x)
        for x in oracle_extend(trains["drift"][-len(rule_drift[1]):], rule_drift[2], len(holdouts["drift"]))
    )
    ho_drift_on_sticky = oracle_eval_holdout(trains["drift"], rule_drift, holdouts["sticky"])
    ctx.equal(
        by_tag["Step4C"],
        (
            sel_after,
            fmt_candidate(trains["drift"], rule_drift),
            ho_drift,
            fc_drift,
            ("Executions", "4", "0", "0", "native"),
            ho_drift_on_sticky,
        ),
        "Step4C drift learned rule, held-out match, native exec, sticky counterexample",
    )

    # Second withdrawal (exp): non-monotonic reversal back to sticky (aux_sensor only)
    live_aux = {"aux"}
    rev_aux = oracle_revision("sticky", scale, offers, live_aux)
    sel_aux = oracle_select_world(rev_aux)
    s4d = by_tag["Step4D"]
    ctx.equal(s4d[:2], ("1", str(oracle_ev_count(audit_proof, live_aux))), "Step4D withdraw exp + count")
    check_revision_equal(s4d[2], rev_aux, "Step4D rev-aux", ctx)
    ctx.equal(s4d[3:], ("NotSupported", "NotSupported", "Supported", sel_aux), "Step4D confirms + selection")

    # Third withdrawal (aux): NoEvidence -> rev:confirm NoEvidence -> Undecided -> NoModel
    rev_empty = oracle_revision("sticky", scale, offers, set())
    sel_empty = oracle_select_world(rev_empty)
    ctx.equal(
        by_tag["Step4E"],
        ("1", rev_empty, "NoEvidence", sel_empty, ("NoModel", sel_empty)),
        "Step4E empty cut confirms NoEvidence and refuses to fabricate model",
    )

    # Stage 5: exact rational regime + adjacent wrong controls
    rule_damped = oracle_discover(trains["damped"], 3)
    ho_damped = oracle_eval_holdout(trains["damped"], rule_damped, holdouts["damped"])
    fc_damped = tuple(
        fmt_fraction(x)
        for x in oracle_extend(trains["damped"][-len(rule_damped[1]):], rule_damped[2], len(holdouts["damped"]))
    )
    ctx.equal(
        by_tag["Step5A"],
        (
            fmt_candidate(trains["damped"], rule_damped),
            ho_damped,
            fc_damped,
            ("Executions", "0", "4", "0", "general"),
        ),
        "Step5A exact rational regime + general fallback",
    )

    ctx.equal(
        by_tag["Step5B"],
        (
            oracle_explain(edges, 2, "dedup_sticky", "dedup_drift", ("probe", "probe")),
            oracle_synthesize(edges, 2, "dedup_sticky", "dedup_drift", alphabet, 2),
            oracle_explain(edges, 4, "sticky", "uncal", ("probe", "probe")),
            oracle_revise(edges, 4, "sticky", "uncal", ("probe", "probe"), ("1", "1")),
            oracle_revise(edges, 4, "sticky", "drift", ("probe", "probe"), ("1", "2")),
            ("NoReport", "Anomaly", ("1", "2")),
        ),
        "Step5B science boundary controls",
    )

    neutral_offers = [("even", frozenset(["a"]), Fraction(1, 2), Fraction(1, 2))]
    neutral_rev = oracle_revision("sticky", scale, neutral_offers, {"a"})
    neutral_sel = oracle_select_world(neutral_rev)
    tie_offers = [
        ("high", frozenset(["a"]), Fraction(1), Fraction(1, 2)),
        ("low", frozenset(["a"]), Fraction(0), Fraction(1, 2)),
    ]
    tie_rev = oracle_revision("sticky", scale, tie_offers, {"a"})
    tie_sel = oracle_select_world(tie_rev)
    s5c = by_tag["Step5C"]
    ctx.equal(
        s5c[:5],
        ("AmbiguousProof", "OutsideChart", "OutsideChart", "ReusedName", "Unknown"),
        "Step5C refusal tags",
    )
    check_selection_equal(s5c[5], neutral_sel, "Step5C neutral 1/2 selection", ctx)
    check_revision_equal(s5c[6], tie_rev, "Step5C tie revision", ctx)
    check_selection_equal(s5c[7], tie_sel, "Step5C tie selection", ctx)
    ctx.equal(s5c[8][0], "NoModel", "Step5C tie NoModel tag")
    check_selection_equal(s5c[8][1], tie_sel, "Step5C tie NoModel payload", ctx)

    ctx.equal(
        by_tag["Step5D"],
        (
            ("Refused", "Different"),
            oracle_solve_order((Fraction(0), Fraction(0), Fraction(0), Fraction(0),
                                Fraction(1), Fraction(1), Fraction(1), Fraction(1)), 4),
            "Fits", "Fits", ("1",), ("2",),
            oracle_discover(tuple(Fraction(x) for x in (1, 3, 2, 4, 3, 6, 2, 4, 1, 4, 7, 11)), 3),
            ("Refused", "Unresolved"),
        ),
        "Step5D learning boundary controls",
    )

    return source_text, lines, {
        "edges": edges,
        "offers": offers,
        "offer_proofs": {
            "lab_exp": ("Via", "cal", ("Given", "exp")),
            "aux_sensor": ("Given", "aux"),
            "bridge": ("Both", ("Given", "exp"), ("Given", "aux")),
        },
        "audit_proof": audit_proof,
        "trains": trains,
        "holdouts": holdouts,
        "rules": {"sticky": rule_sticky, "drift": rule_drift, "damped": rule_damped},
    }


# ---------------------------------------------------------------------------
# Pillar 2: Four-surface syntax round-trip verification
# ---------------------------------------------------------------------------

def verify_four_surfaces(binary: Path, source: Path, expected_lines: list[str], ctx: CounterContext) -> None:
    with tempfile.TemporaryDirectory() as work:
        wdir = Path(work)
        for syn in ("pystyle", "spoken", "atoms"):
            rendered = print_relay_syntax(binary, source, syn, cwd=wdir)
            rt_file = wdir / f"roundtrip.{syn}"
            rt_file.write_text(rendered, encoding="utf-8")
            got = run_relay_file(binary, rt_file, cwd=wdir, syntax=syn)
            ctx.equal(got, expected_lines, f"{source.name} syntax round-trip {syn}")


# ---------------------------------------------------------------------------
# Pillar 3: Exhaustive all-cut + randomized differential oracle sweeps
# ---------------------------------------------------------------------------

def verify_all_cuts_and_randomized(binary: Path, state: dict, ctx: CounterContext) -> None:
    # 3a. Exhaustive 2^3 live cuts formatted directly from extracted state
    offers = state["offers"]
    offer_proofs = state["offer_proofs"]
    audit_proof = state["audit_proof"]
    scale = Fraction(4)
    alphabet = ("aux", "cal", "exp")
    rep_sexps = " ".join(
        f"(Report {name} sticky {fmt_sexp(offer_proofs[name])} "
        f"(STV {fmt_fraction(s)} {fmt_fraction(c)}))"
        for name, _sup, s, c in offers
    )
    cut_prog = [
        "!(import-as! &self evidence ev)",
        "!(import-as! &self revision rev)",
        f"(= (audit-proof) {fmt_sexp(audit_proof)})",
        f"!(bind! &reps ({rep_sexps}))",
        f"!(bind! &idx (rev:compile sticky {fmt_fraction(scale)} &reps))",
    ]
    cuts = []
    for bits in product((False, True), repeat=len(alphabet)):
        live = tuple(x for x, b in zip(alphabet, bits) if b)
        live_sexp = "(" + " ".join(live) + ")"
        cuts.append(set(live))
        cut_prog.append(
            f"!(Cut {live_sexp} (ev:holds (audit-proof) (quote {live_sexp})) "
            f"(ev:count (audit-proof) (quote {live_sexp})) "
            f"(rev:at &idx (quote {live_sexp})))"
        )
    lines = run_relay_code(binary, "\n".join(cut_prog) + "\n", cwd=ROOT)
    ctx.equal(len(lines), len(cuts), "all-8-cuts output count")
    for live, line in zip(cuts, lines):
        ans = parse_result_line(line)[0]
        exp_holds = "True" if oracle_ev_holds(audit_proof, live) else "False"
        exp_cnt = str(oracle_ev_count(audit_proof, live))
        exp_rev = oracle_revision("sticky", scale, offers, live)
        ctx.equal(ans[2], exp_holds, f"cut {sorted(live)} ev:holds")
        ctx.equal(ans[3], exp_cnt, f"cut {sorted(live)} ev:count")
        check_revision_equal(ans[4], exp_rev, f"cut {sorted(live)} rev:at", ctx)

    # 3b. Randomized competing worlds with duplicate tickets + explain + uncalibrated negatives
    rng = random.Random(20261228)
    sci_prog = ["!(import! &self science (explain revise synthesize))"]
    sci_expected = []
    controls = ("a", "b")
    for case_i in range(10):
        width = rng.choice((2, 3, 4))
        m1, m2 = f"left{case_i}", f"right{case_i}"
        case_edges: dict[tuple[str, str, str], list[tuple[str, str]]] = {}
        for m in (m1, m2):
            for st in ("start", "s1"):
                for act in controls:
                    tickets = []
                    for _ in range(width):
                        o = str(rng.randrange(2))
                        dst = rng.choice(("start", "s1"))
                        tickets.append((o, dst))
                        sci_prog.append(f"(Edge {m} {st} {act} {o} {dst})")
                    case_edges[(m, st, act)] = tickets
        probe_word = ("a", "b")
        sci_prog.append(f"!(SciExp {case_i} (explain {width} {m1} {m2} (quote (a b))))")
        sci_expected.append(("SciExp", str(case_i), oracle_explain(case_edges, width, m1, m2, probe_word)))
        syn_exp = oracle_synthesize(case_edges, width, m1, m2, controls, 2)
        sci_prog.append(f"!(SciSyn {case_i} (synthesize {width} {m1} {m2} (quote (a b)) 2))")
        sci_expected.append(("SciSyn", str(case_i), syn_exp))
        for obs in (("0", "0"), ("1", "1"), ("0", "2")):
            sci_prog.append(
                f"!(SciRev {case_i} (revise {width} {m1} {m2} (quote (a b)) (quote {fmt_sexp(obs)})))"
            )
            sci_expected.append(("SciRev", str(case_i), oracle_revise(case_edges, width, m1, m2, probe_word, obs)))
        if case_i < 4:
            # Drop one ticket from m2 at (start, a) to build an uncalibrated twin
            um2 = f"uncal{case_i}"
            uncal_edges = dict(case_edges)
            for st in ("start", "s1"):
                for act in controls:
                    tks = list(case_edges[(m2, st, act)])
                    if st == "start" and act == "a":
                        tks = tks[:-1]
                    uncal_edges[(um2, st, act)] = tks
                    for o, dst in tks:
                        sci_prog.append(f"(Edge {um2} {st} {act} {o} {dst})")
            sci_prog.append(f"!(SciUncalExp {case_i} (explain {width} {m1} {um2} (quote (a b))))")
            sci_expected.append(("SciUncalExp", str(case_i), oracle_explain(uncal_edges, width, m1, um2, probe_word)))
            sci_prog.append(f"!(SciUncalRev {case_i} (revise {width} {m1} {um2} (quote (a b)) (quote (0 0))))")
            sci_expected.append(("SciUncalRev", str(case_i), oracle_revise(uncal_edges, width, m1, um2, probe_word, ("0", "0"))))
    sci_lines = run_relay_code(binary, "\n".join(sci_prog) + "\n", cwd=ROOT)
    ctx.equal(len(sci_lines), len(sci_expected), "randomized science output count")
    for line, exp in zip(sci_lines, sci_expected):
        ctx.equal(parse_result_line(line)[0], exp, f"randomized science {exp[:2]}")

    # 3c. Randomized overlapping WM-PLN revision vs exhaustive 2^N oracle
    rev_prog = ["!(import-as! &self revision rev)"]
    rev_expected = []
    for case_i in range(12):
        atoms = ("a", "b", "c", "d") if case_i % 2 else ("a", "b", "c")
        sc = rng.choice((Fraction(4), Fraction(1), Fraction(3, 5), Fraction(800)))
        n_rep = 2 + (case_i % 4)
        case_offers = []
        rep_sexps = []
        for j in range(n_rep):
            sup_list = sorted(rng.sample(atoms, 1 + rng.randrange(min(3, len(atoms)))), key=shortlex_key)
            s = Fraction(rng.randrange(9), 8)
            c = Fraction(rng.randrange(1, 5), 5)
            name = f"r{j}"
            case_offers.append((name, frozenset(sup_list), s, c))
            pf = f"(Given {sup_list[0]})"
            for tok in sup_list[1:]:
                pf = f"(Both {pf} (Given {tok}))"
            rep_sexps.append(f"(Report {name} t {pf} (STV {fmt_fraction(s)} {fmt_fraction(c)}))")
        rev_prog.append(f"!(bind! &ri{case_i} (rev:compile t {fmt_fraction(sc)} (quote ({' '.join(rep_sexps)}))))")
        for bits in product((False, True), repeat=len(atoms)):
            live = tuple(x for x, b in zip(atoms, bits) if b)
            rev_prog.append(f"!(RevCase {case_i} (rev:at &ri{case_i} (quote ({' '.join(live)}))))")
            rev_expected.append(("RevCase", str(case_i), oracle_revision("t", sc, case_offers, set(live))))
    rev_lines = run_relay_code(binary, "\n".join(rev_prog) + "\n", cwd=ROOT)
    ctx.equal(len(rev_lines), len(rev_expected), "randomized revision output count")
    for line, exp in zip(rev_lines, rev_expected):
        got = parse_result_line(line)[0]
        ctx.equal(got[:2], exp[:2], f"randomized revision tag {exp[:2]}")
        check_revision_equal(got[2], exp[2], f"randomized revision {exp[:2]}", ctx)

    # 3d. Randomized exact integer & rational affine recurrences with train/held-out split
    lrn_prog = ["!(import! &self learn)", "!(import! &self skill)"]
    lrn_expected = []
    rational_count = 0
    for case_i in range(10):
        order = case_i % 4
        is_rat = (case_i % 3 == 0 and order >= 1)
        if is_rat:
            init = tuple(Fraction(rng.randint(1, 6), 2) for _ in range(order))
            cs = (Fraction(rng.randint(-3, 3), 2),) + tuple(Fraction(rng.choice((-1, 1, 2)), 2) for _ in range(order))
        else:
            init = tuple(Fraction(rng.randint(-3, 5)) for _ in range(order))
            cs = (Fraction(rng.randint(-2, 3)),) + tuple(Fraction(rng.choice((-1, 1, 2))) for _ in range(order))
        t_len = max(4, 2 * order + 3)
        full = init + oracle_extend(init, cs, t_len + 3 - order)
        train_p = full[:t_len]
        ho_p = full[t_len:]
        exp_rule = oracle_discover(train_p, 3)
        ctx.check(exp_rule != "Unresolved", f"randomized learner case {case_i} unexpectedly unresolved")
        if is_rat:
            rational_count += 1
        p_sexp = fmt_sexp(tuple(fmt_fraction(x) for x in train_p))
        y0 = fmt_fraction(ho_p[0])
        bad_y0 = fmt_fraction(ho_p[0] + 1)
        lrn_prog.append(f"!(bind! &lh{case_i} (skill:admit (skill:fit (quote {p_sexp}) 3)))")
        lrn_prog.append(
            f"!(LrnCase {case_i} (skill:evidence &lh{case_i}) "
            f"(learn:forecast (let (Candidate $p $r) (skill:evidence &lh{case_i}) $r) (quote {p_sexp}) 3) "
            f"(case (skill:revise &lh{case_i} {y0}) (((Continues $n) Continues) ($x $x))) "
            f"(skill:revise &lh{case_i} {bad_y0}))"
        )
        exp_fc = tuple(
            fmt_fraction(x)
            for x in oracle_extend(train_p[-len(exp_rule[1]):] if exp_rule[1] else (), exp_rule[2], 3)
        )
        bad_ce = oracle_eval_holdout(train_p, exp_rule, (ho_p[0] + 1,))
        lrn_expected.append((
            "LrnCase",
            str(case_i),
            fmt_candidate(train_p, exp_rule),
            exp_fc,
            "Continues",
            bad_ce,
        ))
    ctx.equal(len(lrn_expected), 10, "all 10 randomized learner cases ran")
    ctx.check(rational_count >= 3, f"expected >=3 rational learner cases, got {rational_count}")
    lrn_lines = run_relay_code(binary, "\n".join(lrn_prog) + "\n", cwd=ROOT)
    ctx.equal(len(lrn_lines), len(lrn_expected), "randomized learner output count")
    for line, exp in zip(lrn_lines, lrn_expected):
        ctx.equal(parse_result_line(line)[0], exp, f"randomized learner {exp[:2]}")


# ---------------------------------------------------------------------------
# Pillar 4: Live Causal Mutation Controls & Total Boundary Controls
# ---------------------------------------------------------------------------

def verify_mutation_controls(
    binary: Path,
    source_text: str,
    baseline_lines: list[str],
    state: dict,
    ctx: CounterContext,
) -> None:
    base = parse_tags(baseline_lines, expected_tags=EXPECTED_TAGS)
    edges = state["edges"]
    trains = state["trains"]
    holdouts = state["holdouts"]
    rules = state["rules"]
    scale = Fraction(4)

    # M1: Held-out perturbation invariance across ALL three regimes (sticky idx 6,
    # drift idx 6, and rational damped at multi-step idx 7): tampering with held-out
    # labels MUST leave learned rules/forecasts/native outputs/Step3C invariant and
    # MUST trigger exact Counterexample at the tampered index.
    m1_sticky_ho = (Fraction(999),) + holdouts["sticky"][1:]
    m1_drift_ho = (Fraction(888),) + holdouts["drift"][1:]
    m1_damped_ho = (holdouts["damped"][0], Fraction(999)) + holdouts["damped"][2:]
    m1_src = source_text.replace(
        "(= (heldout-labels sticky) (quote (46 75 122 198)))",
        f"(= (heldout-labels sticky) (quote {fmt_sexp(m1_sticky_ho)}))",
        1,
    ).replace(
        "(= (heldout-labels drift)  (quote (65 129 257 513)))",
        f"(= (heldout-labels drift)  (quote {fmt_sexp(m1_drift_ho)}))",
        1,
    ).replace(
        "(= (heldout-labels damped) (quote (67/8 131/16 259/32 515/64)))",
        f"(= (heldout-labels damped) (quote {fmt_sexp(m1_damped_ho)}))",
        1,
    )
    ctx.check(m1_src != source_text, "M1 replacement took effect")
    m1 = parse_tags(run_relay_code(binary, m1_src, cwd=ROOT), expected_tags=EXPECTED_TAGS)
    ctx.equal(m1["Step3A"], base["Step3A"], "M1 sticky trained model invariant to held-out perturbation")
    ctx.equal(m1["Step3B"][1:], base["Step3B"][1:], "M1 sticky forecast and native apply invariant")
    ctx.equal(
        m1["Step3B"][0],
        oracle_eval_holdout(trains["sticky"], rules["sticky"], m1_sticky_ho),
        "M1 sticky held-out catches tampered label at idx 6",
    )
    ctx.equal(m1["Step3C"][1:], base["Step3C"][1:], "M1 Step3C prefix/image/scope/query/apply invariant")
    ctx.equal(m1["Step4C"][0:2], base["Step4C"][0:2], "M1 drift trained model invariant to held-out perturbation")
    ctx.equal(m1["Step4C"][3:5], base["Step4C"][3:5], "M1 drift native apply invariant")
    ctx.equal(
        m1["Step4C"][2],
        oracle_eval_holdout(trains["drift"], rules["drift"], m1_drift_ho),
        "M1 drift held-out catches tampered label at idx 6",
    )
    ctx.equal(m1["Step5A"][0], base["Step5A"][0], "M1 damped rational model invariant")
    ctx.equal(m1["Step5A"][2:], base["Step5A"][2:], "M1 damped general apply & stats invariant")
    ctx.equal(
        m1["Step5A"][1],
        oracle_eval_holdout(trains["damped"], rules["damped"], m1_damped_ho),
        "M1 damped held-out catches multi-step tampered label at idx 7",
    )

    # M2: Stage-1 linear instrument counterfactual — flipping instrument data (1 1) -> (1 0)
    # and weakening aux_sensor (4/4 -> 1/4) causally propagates through Stage 1 -> ledger ->
    # Stage 2 -> Stage 3 -> held-out evaluation, computed entirely from the oracle.
    m2_src = source_text.replace(
        "!(bind! &trial (world:new (quote ((State s0) (Next s0 probe 1 s1) (Next s1 probe 1 s2)))))",
        "!(bind! &trial (world:new (quote ((State s0) (Next s0 probe 1 s1) (Next s1 probe 0 s2)))))",
        1,
    ).replace(
        "!(bind! &aux-report (Report aux_sensor sticky (Given aux) (evidence->stv 4 4 4)))",
        "!(bind! &aux-report (Report aux_sensor sticky (Given aux) (evidence->stv 1 4 4)))",
        1,
    ) + "\n!(M2Ledger (match &ledger (Withdrawn exp $payload) $payload))\n"
    ctx.check(m2_src != source_text, "M2 replacement took effect")
    m2 = parse_tags(run_relay_code(binary, m2_src, cwd=ROOT), expected_tags=EXPECTED_TAGS + ["M2Ledger"])
    m2_post = oracle_revise(edges, 4, "sticky", "drift", ("probe", "probe"), ("1", "0"))
    m2_lab_s, m2_lab_c = oracle_observation(m2_post, Fraction(4), scale)
    m2_aux_s, m2_aux_c = oracle_evidence_to_stv(1, 4, scale)
    m2_br_s, m2_br_c = oracle_evidence_to_stv(1, 5, scale)
    m2_offers = [
        ("lab_exp", frozenset(["cal", "exp"]), m2_lab_s, m2_lab_c),
        ("aux_sensor", frozenset(["aux"]), m2_aux_s, m2_aux_c),
        ("bridge", frozenset(["aux", "exp"]), m2_br_s, m2_br_c),
    ]
    m2_rev = oracle_revision("sticky", scale, m2_offers, {"aux", "cal", "exp"})
    m2_sel = oracle_select_world(m2_rev)
    m2_naive = oracle_naive_hplus(scale, m2_offers)
    m2_fc_drift = tuple(
        fmt_fraction(x)
        for x in oracle_extend(trains["drift"][-len(rules["drift"][1]):], rules["drift"][2], len(holdouts["drift"]))
    )
    ctx.equal(m2["Step1F"], (("Evidence", ("probe", "probe"), ("1", "0"), m2_post),), "M2 posterior")
    ctx.equal(m2["M2Ledger"], (("ExperimentRun", ("probe", "probe"), ("1", "0")),), "M2 causal ledger payload")
    check_revision_equal(m2["Step2C"][0], m2_rev, "M2 rev-before", ctx)
    ctx.equal(m2["Step2C"][1], "Supported", "M2 derived est-before confirmed")
    ctx.equal(m2["Step2C"][2], "NotSupported", "M2 derived est-naive rejected")
    ctx.equal(m2["Step2C"][4], m2_naive, "M2 naive-hplus")
    ctx.equal(m2["Step3A"], (m2_sel, fmt_candidate(trains["drift"], rules["drift"])), "M2 selects & trains drift")
    ctx.equal(
        m2["Step3B"],
        (
            oracle_eval_holdout(trains["drift"], rules["drift"], holdouts["drift"]),
            m2_fc_drift,
            m2_fc_drift,
            ("Executions", "4", "0", "0", "native"),
        ),
        "M2 evaluates drift held-out stream dynamically",
    )
    ctx.equal(
        m2["Step3C"][0],
        oracle_eval_holdout(trains["drift"], rules["drift"], holdouts["sticky"]),
        "M2 falsifies rival sticky held-out stream dynamically",
    )

    # M3: Deleting ONE duplicate Edge ticket in sticky breaks width-4 calibration;
    # EVERY step still emits cleanly (no vanishing lines), exp is NOT asserted,
    # rev:compile and naive-hplus both return InvalidReport, and learner refuses.
    m3_src = source_text.replace("(Edge sticky warm probe 1 warm)\n", "", 1)
    ctx.check(m3_src != source_text, "M3 replacement took effect")
    m3 = parse_tags(run_relay_code(binary, m3_src, cwd=ROOT), expected_tags=EXPECTED_TAGS)
    ctx.equal(m3["Step1E"], (("Unknown", ("probe", "probe")),), "M3 missing duplicate edge fails calibration")
    ctx.equal(m3["Step1D"], (("Unknown", "2"),), "M3 synthesis refuses uncalibrated model")
    ctx.equal(m3["Step1F"], (("Unknown", "2"),), "M3 investigate refuses uncalibrated model")
    ctx.equal(m3["Step2A"], ("1", "0", "1", "0"), "M3 record-experiment refuses to assert failed run")
    ctx.equal(m3["Step2C"][0], "InvalidReport", "M3 rev:compile propagates InvalidReport")
    ctx.equal(m3["Step2C"][4], "InvalidReport", "M3 naive-hplus propagates InvalidReport without vanishing")
    ctx.equal(m3["Step3A"][0], ("InvalidSelection", "InvalidReport"), "M3 select-world refuses InvalidReport")
    ctx.equal(m3["Step3B"][0], "InvalidHypothesis", "M3 eval-holdout refuses NoHypothesis cleanly")

    # M4: Collapsing the duplicate Either arm in audit-proof changes ev:count 3 -> 2
    # while leaving ev:minimal and ev:mass untouched.
    m4_src = source_text.replace(
        "(= (audit-proof)\n"
        "   (Either (Both (Via cal (Given exp)) (Given aux))\n"
        "           (Either (Both (Via cal (Given exp)) (Given aux))\n"
        "                   (Both (Given exp) (Given aux)))))",
        "(= (audit-proof)\n"
        "   (Either (Both (Via cal (Given exp)) (Given aux))\n"
        "           (Both (Given exp) (Given aux))))",
        1,
    )
    ctx.check(m4_src != source_text, "M4 replacement took effect")
    m4 = parse_tags(run_relay_code(binary, m4_src, cwd=ROOT), expected_tags=EXPECTED_TAGS)
    m4_proof = (
        "Either",
        ("Both", ("Via", "cal", ("Given", "exp")), ("Given", "aux")),
        ("Both", ("Given", "exp"), ("Given", "aux")),
    )
    ctx.equal(Counter(m4["Step2B"][0]), oracle_ev_minimal(m4_proof), "M4 ev:minimal unchanged")
    ctx.equal(m4["Step2B"][2], str(oracle_ev_count(m4_proof, {"aux", "cal", "exp"})), "M4 ev:count drops 3 -> 2")
    ctx.equal(Counter(m4["Step2B"][3]), oracle_ev_explain(m4_proof, {"aux", "cal", "exp"}), "M4 ev:explain 2 witnesses")
    ctx.equal(m4["Step2B"][4], base["Step2B"][4], "M4 ev:mass unchanged")

    # M5: Giving bridge a fresh disjoint source br makes rev:at legitimately combine
    # all three reports and match naive-hplus (oracle-computed).
    m5_src = source_text.replace(
        "!(bind! &bridge-report (Report bridge sticky (Both (Given exp) (Given aux)) (evidence->stv 1 5 4)))",
        "!(bind! &bridge-report (Report bridge sticky (Given br) (evidence->stv 1 5 4)))",
        1,
    ).replace(
        "!(bind! &ledger (new-space))",
        "!(bind! &ledger (new-space))\n!(ev:assert &ledger br independent_bridge)",
        1,
    )
    ctx.check(m5_src != source_text, "M5 replacement took effect")
    m5_lines = run_relay_code(binary, m5_src, cwd=ROOT)
    extra_lines = [ln for ln in m5_lines if not ln.startswith("[(Step")]
    ctx.equal(extra_lines, ["[1]"], "M5 single injected ev:assert line")
    m5_tagged = [ln for ln in m5_lines if ln.startswith("[(Step")]
    m5 = parse_tags(m5_tagged, expected_tags=EXPECTED_TAGS)
    m5_offers = [
        state["offers"][0],
        state["offers"][1],
        ("bridge", frozenset(["br"]), state["offers"][2][2], state["offers"][2][3]),
    ]
    m5_rev = oracle_revision("sticky", scale, m5_offers, {"br", "aux", "cal", "exp"})
    m5_naive = oracle_naive_hplus(scale, m5_offers)
    check_revision_equal(m5["Step2C"][0], m5_rev, "M5 disjoint bridge combines additively", ctx)
    ctx.equal(m5["Step2C"][0][2], m5_naive[1], "M5 disjoint weight equals naive-hplus weight")
    ctx.equal(m5["Step2C"][0][3][0][3], m5_naive[2], "M5 disjoint STV equals naive-hplus STV")

    # M6: Adjacent wrong API and helper totality boundary controls
    helper_defs = source_text.split("; ---------------------------------------------------------------------------\n; 3. Stage 1")[0]
    neg_prog = helper_defs + """
!(Neg 1 (rev:compile sticky 0 ()))
!(Neg 2 (rev:compile sticky -4 ()))
!(Neg 3 (rev:compile sticky nope ()))
!(Neg 4 (rev:compile sticky 4 (quote ((Report r other (Given a) (STV 1/2 1/2))))))
!(Neg 5 (rev:compile sticky 4 (quote ((Report r sticky (Given a) (STV 0.5 1/2))))))
!(Neg 6 (rev:compile sticky 4 (quote ((Report r sticky (Given $open) (STV 1/2 1/2))))))
!(Neg 7 (rev:compile sticky 4 (quote ((Report r sticky (Given a) (STV -1/2 1/2))))))
!(Neg 8 (rev:compile sticky 4 (quote ((Report r sticky (BadProof a) (STV 1/2 1/2))))))
!(Neg 9 (rev:at (rev:compile sticky 4 (quote ((Report r sticky (Given a) (STV 1/2 1/2))))) not-a-list))
!(Neg 10 (rev:confirm sticky 4 (quote ((Report r sticky (Given a) (STV 1/2 1/2)))) (quote (a)) (quote (Estimate (r) ($open) (STV 1/2 1/2)))))
!(Neg 11 (ev:holds (Given a) not-a-list))
!(Neg 12 (ev:mass (Given a) (quote ((Weight -1 (a))))))
!(Neg 13 (learn:discover (quote (1 2.0 3)) 2))
!(Neg 14 (learn:discover (quote (1 2 3)) -1))
!(Neg 15 (learn:check (quote (Recurrence (1 1) (0 1))) (quote (1 1 2))))
!(Neg 16 (learn:check (quote (Recurrence (1 2) (0 1 1))) (quote (1 2))))
!(bind! &okh (skill:admit (skill:fit (quote (2 3 5 9 17 33)) 3)))
!(Neg 17 (skill:query &okh -1))
!(Neg 18 (skill:query &okh 1/2))
!(Neg 19 (skill:revise &okh 1.5))
!(Neg 20 (skill:prepare (Hypothesis (quote (2 3 6 10 17 28)) (Recurrence (quote (2)) (quote (-1 2))) forged)))
!(Neg 21 (evidence->stv 1.0 2 4))
!(Neg 22 (evidence->stv foo 2 4))
!(Neg 23 (evidence->stv 5 4 4))
!(Neg 24 (rev:from-posterior r (Given e) 0 4 (Evidence (quote (probe probe)) (quote (1 1)) (Posterior sticky 3 4))))
!(Neg 25 (naive-hplus 4 ()))
!(Neg 26 (naive-hplus 4 (quote ((Report r sticky (Given a) (STV 1/2 0))))))
!(Neg 27 (naive-hplus 4 (quote ((Report r sticky (Given a) (STV 1/2 1))))))
!(Neg 28 (naive-hplus 4 (quote ((NoReport Unknown 2)))))
!(Neg 29 (naive-hplus 0 ()))
!(Neg 30 (select-world (quote (Alternatives other_world 4 ((Estimate (r) (a) (STV 3/4 1/2)))))))
!(Neg 31 (select-world (quote (Alternatives sticky 4 ()))))
!(Neg 32 (eval-holdout (NoModel foo) ()))
!(Neg 33 (eval-holdout &okh ()))
!(Neg 34 (naive-hplus nope ()))
!(Neg 35 (select-world (quote (Alternatives sticky 4 not-a-list))))
!(Neg 36 (select-world (quote (Alternatives sticky 4 ((Estimate (r) (a) (STV bad 1/2)))))))
"""
    neg_expected = [
        ("Neg", "1", "InvalidScale"),
        ("Neg", "2", "InvalidScale"),
        ("Neg", "3", "InvalidScale"),
        ("Neg", "4", "InvalidReport"),
        ("Neg", "5", "InvalidReport"),
        ("Neg", "6", "InvalidReport"),
        ("Neg", "7", "InvalidReport"),
        ("Neg", "8", "InvalidProof"),
        ("Neg", "9", "InvalidLedger"),
        ("Neg", "10", "InvalidClaim"),
        ("Neg", "11", "Unknown"),
        ("Neg", "12", "Unknown"),
        ("Neg", "13", "Malformed"),
        ("Neg", "14", "Malformed"),
        ("Neg", "15", "Malformed"),
        ("Neg", "16", "Insufficient"),
        ("Neg", "17", "BadIndex"),
        ("Neg", "18", "BadIndex"),
        ("Neg", "19", "Malformed"),
        ("Neg", "20", "Rejected"),
        ("Neg", "21", "InvalidEvidence"),
        ("Neg", "22", "InvalidEvidence"),
        ("Neg", "23", "InvalidEvidence"),
        ("Neg", "24", ("NoReport", "InvalidCalibration", ("0", "4"))),
        ("Neg", "25", "NoEvidence"),
        ("Neg", "26", "OutsideChart"),
        ("Neg", "27", "OutsideChart"),
        ("Neg", "28", "InvalidReport"),
        ("Neg", "29", "InvalidScale"),
        ("Neg", "30", ("InvalidSelection", ("Alternatives", "other_world", "4", (("Estimate", ("r",), ("a",), ("STV", "3/4", "1/2")),)))),
        ("Neg", "31", ("InvalidSelection", "EmptyAlternatives")),
        ("Neg", "32", "InvalidHypothesis"),
        ("Neg", "33", "NoHoldoutLabels"),
        ("Neg", "34", "InvalidScale"),
        ("Neg", "35", ("InvalidSelection", ("Alternatives", "sticky", "4", "not-a-list"))),
        ("Neg", "36", ("InvalidSelection", ("Estimate", ("r",), ("a",), ("STV", "bad", "1/2")))),
    ]
    neg_lines = run_relay_code(binary, neg_prog, cwd=ROOT)
    ctx.equal(len(neg_lines), len(neg_expected), "M6 negative control count")
    for line, exp in zip(neg_lines, neg_expected):
        ctx.equal(parse_result_line(line)[0], exp, f"M6 negative control {exp[1]}")


def verify_calibration(binary: Path, source: str, ctx: CounterContext) -> None:
    # Replicating every edge d times gives d² copies of each two-step
    # path. It leaves the experiment and the weight of the trial alone.
    tickets = [s for s in source.splitlines() if s.startswith(("(Edge sticky ", "(Edge drift "))]
    for copies in (1, 2, 3):
        program = "\n".join([
            "!(import! &self science (revise))",
            "!(import-as! &self revision rev)",
            *tickets * copies,
            f"!(bind! &trial (revise {4*copies} sticky drift (quote (probe probe)) (quote (1 1))))",
            "!(let $p &trial (Observed $p))",
            "!(rev:from-posterior x (Given source) 4 4 &trial)",
            "!(rev:from-posterior x (Given source) 4 8 &trial)",
            "!(rev:from-posterior x (Given source) 4 0 &trial)",
            "!(rev:from-posterior x (Given source) 4 4 (Posterior sticky 5 4))",
            "!(rev:from-posterior x (Given source) 4 4 (Posterior sticky 0 0))",
            "!(rev:from-posterior x (Given source) 4 4 (Posterior sticky $u 4))",
        ])
        rows = [parse_result_line(line)[0] for line in run_relay_code(binary, program, cwd=ROOT)]
        expected = [
            ("Observed", ("Posterior", "sticky", str(3*copies**2), str(4*copies**2))),
            ("Report", "x", "sticky", ("Given", "source"), ("STV", "3/4", "1/2")),
            ("Report", "x", "sticky", ("Given", "source"), ("STV", "3/4", "2/3")),
            ("NoReport", "InvalidCalibration", ("4", "0")),
            ("NoReport", "InvalidRatio", ("5", "4")),
            ("NoReport", "InvalidRatio", ("0", "0")),
            ("NoReport", "Open", ()),
        ]
        ctx.equal(len(rows), len(expected), "calibration output count")
        for i, row in enumerate(expected):
            ctx.equal(rows[i], row, f"calibration at {copies} copies, row {i}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta", help="path to cetta executable")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)

    ctx = CounterContext()
    source_text, baseline_lines, state = verify_example(binary, ctx)
    verify_four_surfaces(binary, EXAMPLE, baseline_lines, ctx)
    # The six transfer examples need no external training corpus.
    verify_transfer_example(binary)
    for name in ("transfer.metta", "forecast_test.metta"):
        source = EXAMPLE.with_name(name)
        verify_four_surfaces(binary, source, run_relay_file(binary, source, cwd=ROOT), ctx)
    verify_all_cuts_and_randomized(binary, state, ctx)
    verify_mutation_controls(binary, source_text, baseline_lines, state, ctx)
    verify_calibration(binary, source_text, ctx)

    print(
        f"PASS: scientist_learning verified ({ctx.passed} checks: example oracle, "
        "out-of-root, 4 surfaces, 8 cuts, transfer, separating observations, randomized science/revision/learning, "
        "strict held-out whitelist + 3-regime perturbation invariance, 5 causal "
        "mutations, 36 boundary controls, replicated-ticket calibration)"
    )
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except VerificationError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        raise SystemExit(1)
