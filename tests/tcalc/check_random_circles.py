#!/usr/bin/env python3
"""Check random cyclic closed judgments against a pure Python least-fixpoint oracle.

Generates finite programs with 3 to 6 judgments over 3 to 5 constants of sort
"T", each taking one input and zero or one output, with about half marked
`(first)` and 6 to 15 inferences (0 to 3 premises, no absences) biased toward
direct and mutual recursion. One program in five is a circle of judgments with
`(first)` that wait for each other. Computes the full least fixpoint directly in
Python and checks every `(query p ("c"))` verdict and answer set.
"""

import argparse
from dataclasses import dataclass
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile


@dataclass(frozen=True)
class Premise:
    judgment: int
    arg: str
    out: str | None


@dataclass(frozen=True)
class Rule:
    judgment: int
    subject: str
    result: str | None
    premises: tuple[Premise, ...]


@dataclass(frozen=True)
class Program:
    constants: tuple[str, ...]
    returns: tuple[bool, ...]
    firsts: frozenset[int]
    rules: tuple[Rule, ...]
    queries: tuple[tuple[int, str], ...]
    budget: int = 1000000


def fmt_term(term: str) -> str:
    return term if term.startswith("$") else f'("{term}")'


def render_program(prog: Program) -> str:
    lines = [f"(budget {prog.budget})"]
    for c in prog.constants:
        lines.append(f'(result-sort "{c}" "T")')
    for j, has_out in enumerate(prog.returns):
        first = " (first)" if j in prog.firsts else ""
        if has_out:
            lines.append(f'(mode p{j} (in 0) (out 1) (sorts "T" "T"){first})')
        else:
            lines.append(f'(mode p{j} (in 0) (sorts "T"){first})')
    for idx, rule in enumerate(prog.rules):
        prem_parts = []
        for prem in rule.premises:
            if prem.out is not None:
                prem_parts.append(f"(p{prem.judgment} {fmt_term(prem.arg)} {fmt_term(prem.out)})")
            else:
                prem_parts.append(f"(p{prem.judgment} {fmt_term(prem.arg)})")
        lhs = (" " + " ".join(prem_parts)) if prem_parts else ""
        if rule.result is not None:
            rhs = f"(p{rule.judgment} {fmt_term(rule.subject)} {fmt_term(rule.result)})"
        else:
            rhs = f"(p{rule.judgment} {fmt_term(rule.subject)})"
        lines.append(f"(infer r{idx}{lhs} --- {rhs})")
    for j, c in prog.queries:
        lines.append(f'(query p{j} ("{c}"))')
    return "\n".join(lines) + "\n"


def generate_program(rng: random.Random, budget: int) -> Program:
    n_consts = rng.randint(3, 5)
    constants = tuple(f"c{i}" for i in range(n_consts))
    n_judg = rng.randint(3, 6)
    returns = tuple(rng.random() < 0.55 for _ in range(n_judg))

    # About half of the judgments have (first).
    first_count = n_judg // 2 + (1 if (n_judg % 2 == 1 and rng.random() < 0.5) else 0)
    if rng.random() < 0.15:
        # Also test all-without-first pages regularly for exact completeness.
        firsts = frozenset()
    else:
        firsts = frozenset(rng.sample(range(n_judg), first_count))

    n_rules = rng.randint(6, 15)
    rules: list[Rule] = []
    names = 0

    def make_premise(target: int, known: list[str], prefer_var: bool = True) -> Premise:
        nonlocal names
        if known and (prefer_var and rng.random() < 0.8 or rng.random() < 0.6):
            arg = rng.choice(known)
        else:
            arg = rng.choice(constants)
        out: str | None = None
        if returns[target]:
            choice_roll = rng.random()
            if choice_roll < 0.55:
                names += 1
                out = f"$y{names}"
                known.append(out)
            elif known and choice_roll < 0.8:
                out = rng.choice(known)
            else:
                out = rng.choice(constants)
        return Premise(target, arg, out)

    def pick_result(j: int, known: list[str]) -> str | None:
        if not returns[j]:
            return None
        if known and rng.random() < 0.72:
            # Bias slightly toward the latest bound variable so outputs propagate through cycles.
            if rng.random() < 0.55:
                return known[-1]
            return rng.choice(known)
        return rng.choice(constants)

    # 1. Seed a genuine mutual cycle spanning 2..n_judg judgments so questions return via others.
    cycle_len = rng.randint(2, min(4, n_judg))
    cycle = rng.sample(range(n_judg), cycle_len)
    for idx in range(cycle_len):
        head = cycle[idx]
        nxt = cycle[(idx + 1) % cycle_len]
        subject = "$x" if rng.random() < 0.85 else rng.choice(constants)
        known = ["$x"] if subject == "$x" else []
        prems = [make_premise(nxt, known, prefer_var=True)]
        if rng.random() < 0.45:
            extra_target = rng.choice([head, nxt, rng.randrange(n_judg)])
            prems.append(make_premise(extra_target, known, prefer_var=True))
        rules.append(Rule(head, subject, pick_result(head, known), tuple(prems)))

    # 2. Seed at least one direct self-recursive rule (same input or transitive chain).
    self_j = rng.randrange(n_judg)
    subject = "$x" if rng.random() < 0.9 else rng.choice(constants)
    known = ["$x"] if subject == "$x" else []
    prems = [make_premise(self_j, known, prefer_var=True)]
    if returns[self_j] and rng.random() < 0.6:
        # Transitive self-recursion: (p $x $y1) (p $y1 $y2) --- (p $x $y2)
        prems.append(make_premise(self_j, [known[-1]] if known else [], prefer_var=True))
        if prems[-1].out and prems[-1].out.startswith("$") and prems[-1].out not in known:
            known.append(prems[-1].out)
    rules.append(Rule(self_j, subject, pick_result(self_j, known), tuple(prems)))

    # 3. Fill remaining rules up to n_rules with a mix of base facts (0 premises) and 1..3-premise rules.
    while len(rules) < n_rules:
        head = rng.randrange(n_judg)
        n_prems = rng.choices([0, 1, 2, 3], weights=[28, 30, 27, 15], k=1)[0]
        if n_prems == 0:
            subject = rng.choice(constants) if rng.random() < 0.8 else "$x"
            known = ["$x"] if subject == "$x" else []
            rules.append(Rule(head, subject, pick_result(head, known), ()))
            continue
        subject = "$x" if rng.random() < 0.75 else rng.choice(constants)
        known = ["$x"] if subject == "$x" else []
        prems = []
        for _ in range(n_prems):
            # Bias toward self or cycle members so re-entrant queries happen frequently.
            roll = rng.random()
            if roll < 0.3:
                target = head
            elif roll < 0.65:
                target = rng.choice(cycle)
            else:
                target = rng.randrange(n_judg)
            prems.append(make_premise(target, known))
        rules.append(Rule(head, subject, pick_result(head, known), tuple(prems)))

    # Shuffle rule order so cyclic rules appear both before and after base facts.
    rng.shuffle(rules)
    queries = tuple((j, c) for j in range(n_judg) for c in constants)
    return Program(constants, returns, firsts, tuple(rules), queries, budget=budget)


def generate_waiting_circle(rng: random.Random, budget: int) -> Program:
    """A circle of judgments with `(first)` that ask each other before they try anything else.

    Few of the others have facts, so most of them have tried all that they can while they still wait in the
    circle. A judgment outside asks one of them after another one: it was not answered then, and is now."""
    constants = tuple(f"c{i}" for i in range(rng.randint(1, 3)))
    size = rng.randint(2, 4)
    without_facts, asking = size, size + 1
    firsts = frozenset(range(size)) | frozenset(j for j in (without_facts, asking) if rng.random() < 0.5)
    rules = [Rule(j, "$x", None, (Premise((j + 1) % size, "$x", None),)) for j in range(size)]
    later = [Rule(rng.randrange(size), rng.choice(("$x", *constants)), None, ())]
    for _ in range(rng.randint(1, 2 * size)):
        targets = rng.choices((without_facts, *range(size)), k=rng.randint(1, 2))
        later.append(Rule(rng.randrange(size), "$x", None, tuple(Premise(q, "$x", None) for q in targets)))
    rng.shuffle(later)
    asked = rng.sample(range(size), rng.randint(2, size))
    rules += [*later, Rule(asking, "$x", None, tuple(Premise(q, "$x", None) for q in asked))]
    queries = tuple((j, c) for j in range(size + 2) for c in constants)
    return Program(constants, (False,) * (size + 2), firsts, tuple(rules), queries, budget=budget)


def least_fixpoint(prog: Program) -> list[set[tuple[str, str | None]]]:
    """Compute all derivable facts over the finite constant set by pure fixpoint iteration."""
    facts: list[set[tuple[str, str | None]]] = [set() for _ in prog.returns]

    def match_premises(premises: tuple[Premise, ...], pos: int, env: dict[str, str]):
        if pos == len(premises):
            yield env
            return
        prem = premises[pos]
        want_in = env.get(prem.arg, prem.arg)
        for fact_in, fact_out in tuple(facts[prem.judgment]):
            if fact_in != want_in:
                continue
            if prem.out is None:
                yield from match_premises(premises, pos + 1, env)
            elif prem.out.startswith("$") and prem.out not in env:
                assert fact_out is not None
                yield from match_premises(premises, pos + 1, {**env, prem.out: fact_out})
            else:
                want_out = env.get(prem.out, prem.out)
                if fact_out == want_out:
                    yield from match_premises(premises, pos + 1, env)

    changed = True
    while changed:
        changed = False
        for rule in prog.rules:
            subjects = prog.constants if rule.subject == "$x" else (rule.subject,)
            for subj in subjects:
                init_env = {"$x": subj} if rule.subject == "$x" else {}
                for env in match_premises(rule.premises, 0, init_env):
                    if rule.result is None:
                        fact = (subj, None)
                    else:
                        fact = (subj, env.get(rule.result, rule.result))
                    if fact not in facts[rule.judgment]:
                        facts[rule.judgment].add(fact)
                        changed = True
    return facts


def reachable_below(prog: Program) -> list[set[int]]:
    """For each judgment p, all judgments q reachable via >= 1 premise edge from p."""
    n = len(prog.returns)
    adj: list[set[int]] = [set() for _ in range(n)]
    for rule in prog.rules:
        for prem in rule.premises:
            adj[rule.judgment].add(prem.judgment)
    below: list[set[int]] = []
    for start in range(n):
        seen: set[int] = set()
        stack = list(adj[start])
        while stack:
            cur = stack.pop()
            if cur not in seen:
                seen.add(cur)
                stack.extend(adj[cur] - seen)
        below.append(seen)
    return below


def run_tcalc(binary: str, program_text: str, work_dir: Path) -> list[tuple[str, str, list[str]]]:
    """Run `binary --lang tcalc FILE` and parse every `(queried J VERDICT)` and its `(answer ...)`s."""
    prog_file = work_dir / "program.tcalc"
    prog_file.write_text(program_text)
    proc = subprocess.run(
        [binary, "--lang", "tcalc", str(prog_file)],
        text=True,
        capture_output=True,
        timeout=600,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"cetta exited with {proc.returncode}\nstderr:\n{proc.stderr}\nstdout:\n{proc.stdout}"
        )
    said: list[tuple[str, str, list[str]]] = []
    answers: list[str] = []
    for line in proc.stdout.splitlines():
        if "error" in line:
            raise RuntimeError(f"error line in tcalc output: {line}")
        if m := re.match(r"\(answer (\w+) (.*) \((?:evidence|root) \d+\)\)$", line):
            ans = re.sub(r"^\(arguments (.*)\)$", r"\1", m.group(2))
            answers.append(ans)
        elif m := re.match(r"\((?:queried|derived) (\w+) (\w+)\)$", line):
            said.append((m.group(1), m.group(2), answers))
            answers = []
    return said


def first_judgment_can_cut(
    prog: Program,
    q: int,
    facts: list[set[tuple[str, str | None]]],
    strict_undecided: bool,
) -> bool:
    """Whether a (first) judgment q can cause a caller to miss another answer."""
    if q not in prog.firsts or not prog.returns[q]:
        return False
    if not facts[q]:
        return False
    # Check whether q actually has > 1 distinct output for some input in the fixpoint.
    by_in: dict[str, set[str | None]] = {}
    for inp, out in facts[q]:
        by_in.setdefault(inp, set()).add(out)
    has_multi_fact = any(len(outs) > 1 for outs in by_in.values())
    if strict_undecided or has_multi_fact:
        return has_multi_fact
    # Under (first), once one rule produces an answer, later inferences or other
    # premise answers are intentionally not explored (even if they would fail),
    # which yields `undecided` when the caller rejects that first answer.
    q_rules = [r for r in prog.rules if r.judgment == q]
    if len(q_rules) >= 2:
        return True
    if len(q_rules) == 1:
        return any(prog.returns[p.judgment] for p in q_rules[0].premises)
    return False


def pick_lie_target(
    prog: Program,
    facts: list[set[tuple[str, str | None]]],
    below: list[set[int]],
    strict_undecided: bool,
) -> tuple[int, str, str | None, bool] | None:
    """Choose a single expected fact to add or remove so the check must fail.

    Returns (judgment, constant, output_or_none, add_flag), using only the
    program and its least fixpoint (never peeking at the runtime output).
    """
    # Best: a query with no (first) on or below it (exact match is required).
    for j, c in prog.queries:
        if j not in prog.firsts and not any(q in prog.firsts for q in below[j]):
            present = sorted(out for inp, out in facts[j] if inp == c)
            if present:
                return (j, c, present[0], False)
            out = prog.constants[0] if prog.returns[j] else None
            return (j, c, out, True)
    # Next best: a query with exactly one true fact and no undecided loophole
    # (removing that single fact guarantees any returned answer is unsound).
    for j, c in prog.queries:
        present = sorted(out for inp, out in facts[j] if inp == c)
        cut_below = any(first_judgment_can_cut(prog, q, facts, strict_undecided) for q in below[j])
        if len(present) == 1 and not cut_below:
            return (j, c, present[0], False)
    # Fallback: a query with zero facts and no cut_below (adding a fact breaks refusal).
    for j, c in prog.queries:
        present = [out for inp, out in facts[j] if inp == c]
        cut_below = any(first_judgment_can_cut(prog, q, facts, strict_undecided) for q in below[j])
        if not present and not cut_below:
            out = prog.constants[0] if prog.returns[j] else None
            return (j, c, out, True)
    return None


def check_program(
    binary: str,
    prog: Program,
    work_dir: Path,
    *,
    lie: bool = False,
    strict_undecided: bool = False,
    stats: dict[str, int] | None = None,
) -> tuple[str | None, bool]:
    """Return (error_or_None, lie_applied)."""
    facts = least_fixpoint(prog)
    below = reachable_below(prog)
    lie_applied = False
    if lie:
        target = pick_lie_target(prog, facts, below, strict_undecided)
        if target is not None:
            tj, tc, tout, add_flag = target
            if add_flag:
                facts[tj].add((tc, tout))
            else:
                facts[tj].remove((tc, tout))
            lie_applied = True

    text = render_program(prog)
    said = run_tcalc(binary, text, work_dir)
    if len(said) != len(prog.queries):
        return f"expected {len(prog.queries)} query verdicts, got {len(said)}", lie_applied

    for (j, c), (j_name, verdict, answers) in zip(prog.queries, said):
        if j_name != f"p{j}":
            return f"query judgment mismatch: expected p{j}, got {j_name}", lie_applied
        true_ans = {
            f'("{out}")' if out is not None else "arguments"
            for inp, out in facts[j]
            if inp == c
        }
        has_first_on_or_below = (j in prog.firsts) or any(q in prog.firsts for q in below[j])
        ctx = f"(query p{j} (\"{c}\")): verdict={verdict} answers={answers} expected={sorted(true_ans)}"

        if verdict == "incomplete":
            return f"incomplete verdict on finite program: {ctx}", lie_applied
        if verdict not in ("answered", "refused", "undecided"):
            return f"unexpected verdict {verdict!r}: {ctx}", lie_applied
        if len(answers) != len(set(answers)):
            return f"duplicate answers: {ctx}", lie_applied
        if not set(answers) <= true_ans:
            return f"unsound answer not in least fixpoint: {ctx}", lie_applied
        if verdict == "answered" and not answers:
            return f"answered verdict with empty answers: {ctx}", lie_applied
        if verdict == "refused" and answers:
            return f"refused verdict with non-empty answers: {ctx}", lie_applied
        if verdict == "undecided" and answers and (j in prog.firsts or not prog.returns[j]):
            return f"undecided verdict with non-empty answers on single-answer judgment: {ctx}", lie_applied
        if j in prog.firsts and len(answers) > 1:
            return f"(first) judgment returned more than one answer: {ctx}", lie_applied

        if not has_first_on_or_below:
            if verdict == "undecided":
                return f"undecided without any (first) on or below p{j}: {ctx}", lie_applied
            if set(answers) != true_ans:
                return f"incomplete answer set without (first): {ctx}", lie_applied
            if (verdict == "refused") != (not true_ans):
                return f"wrong refusal without (first): {ctx}", lie_applied
        else:
            if verdict == "refused" and true_ans:
                return f"refused despite existing fixpoint fact: {ctx}", lie_applied
            if verdict == "answered" and j not in prog.firsts and set(answers) != true_ans:
                return f"answered without all answers, and not called undecided: {ctx}", lie_applied
            if verdict == "undecided":
                cut_below = any(
                    first_judgment_can_cut(prog, q, facts, strict_undecided)
                    for q in below[j]
                )
                if not cut_below and (not true_ans or bool(answers)):
                    return f"undecided without a multi-branch (first) below p{j}: {ctx}", lie_applied
        if stats is not None:
            stats[verdict] += 1
            if has_first_on_or_below:
                stats["with_first"] += 1
            else:
                stats["exact"] += 1
    return None, lie_applied


def shrink_program(
    binary: str,
    prog: Program,
    work_dir: Path,
    *,
    strict_undecided: bool = False,
) -> tuple[Program, str]:
    """Greedily minimize a failing program by dropping queries, rules, premises, and (first)."""
    err, _ = check_program(binary, prog, work_dir, strict_undecided=strict_undecided)
    assert err is not None

    def try_candidate(cand: Program) -> bool:
        nonlocal prog, err
        if not cand.queries or not cand.rules:
            return False
        cand_err, _ = check_program(binary, cand, work_dir, strict_undecided=strict_undecided)
        if cand_err is not None:
            prog, err = cand, cand_err
            return True
        return False

    improved = True
    while improved:
        improved = False
        # 1. Try narrowing to a single failing query first.
        if len(prog.queries) > 1:
            for q in prog.queries:
                if try_candidate(Program(prog.constants, prog.returns, prog.firsts, prog.rules, (q,), prog.budget)):
                    improved = True
                    break
            if not improved:
                for i in range(len(prog.queries)):
                    qs = prog.queries[:i] + prog.queries[i + 1 :]
                    if try_candidate(Program(prog.constants, prog.returns, prog.firsts, prog.rules, qs, prog.budget)):
                        improved = True
                        break
        # 2. Drop whole rules.
        for i in range(len(prog.rules)):
            rs = prog.rules[:i] + prog.rules[i + 1 :]
            if try_candidate(Program(prog.constants, prog.returns, prog.firsts, rs, prog.queries, prog.budget)):
                improved = True
                break
        if improved:
            continue
        # 3. Drop `(first)` flags where unnecessary.
        for j in sorted(prog.firsts):
            fs = prog.firsts - {j}
            if try_candidate(Program(prog.constants, prog.returns, fs, prog.rules, prog.queries, prog.budget)):
                improved = True
                break
        if improved:
            continue
        # 4. Drop premises from rules (keeping variable references well-bound).
        for ri, rule in enumerate(prog.rules):
            for pi in range(len(rule.premises)):
                new_prems = rule.premises[:pi] + rule.premises[pi + 1 :]
                bound = {"$x"} if rule.subject == "$x" else set()
                valid = True
                for p in new_prems:
                    if p.arg.startswith("$") and p.arg not in bound:
                        valid = False
                        break
                    if p.out and p.out.startswith("$"):
                        bound.add(p.out)
                if rule.result and rule.result.startswith("$") and rule.result not in bound:
                    valid = False
                if not valid:
                    continue
                new_rule = Rule(rule.judgment, rule.subject, rule.result, new_prems)
                rs = prog.rules[:ri] + (new_rule,) + prog.rules[ri + 1 :]
                if try_candidate(Program(prog.constants, prog.returns, prog.firsts, rs, prog.queries, prog.budget)):
                    improved = True
                    break
            if improved:
                break
    return prog, err


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", help="path to cetta binary")
    parser.add_argument("seed", nargs="?", type=int, default=1, help="PRNG seed (default: 1)")
    parser.add_argument("programs", nargs="?", type=int, default=300, help="number of random programs (default: 300)")
    parser.add_argument("--budget", type=int, default=1000000, help="per-program tcalc budget (default: 1000000)")
    parser.add_argument("--lie", action="store_true", help="mutate one expected fact to prove the test fails loudly")
    parser.add_argument("--no-shrink", action="store_true", help="do not shrink failing programs")
    parser.add_argument(
        "--strict-undecided",
        action="store_true",
        help="only allow undecided when a fact exists or a (first) judgment below has > 1 fixpoint fact for an input",
    )
    args = parser.parse_args()

    rng = random.Random(args.seed)
    total_queries = 0
    stats = {"answered": 0, "refused": 0, "undecided": 0, "exact": 0, "with_first": 0}
    lie_pending = args.lie

    with tempfile.TemporaryDirectory(prefix="tcalc_circles_") as tmp:
        work_dir = Path(tmp)
        for idx in range(args.programs):
            prog = (generate_waiting_circle if rng.random() < 0.2 else generate_program)(rng, args.budget)
            err, lie_applied = check_program(
                args.cetta,
                prog,
                work_dir,
                lie=lie_pending,
                strict_undecided=args.strict_undecided,
                stats=stats,
            )
            if lie_applied:
                lie_pending = False
            if err is not None:
                tag = "EXPECTED FAIL (--lie)" if lie_applied else "FAIL"
                print(f"{tag} on program {idx} (seed={args.seed}): {err}", file=sys.stderr)
                if not lie_applied and not args.no_shrink:
                    small, small_err = shrink_program(
                        args.cetta, prog, work_dir, strict_undecided=args.strict_undecided
                    )
                    print(f"MINIMAL FAIL: {small_err}", file=sys.stderr)
                    print("--- minimal .tcalc ---", file=sys.stderr)
                    print(render_program(small), file=sys.stderr, end="")
                    print("--- end ---", file=sys.stderr)
                else:
                    print("--- .tcalc ---", file=sys.stderr)
                    print(render_program(prog), file=sys.stderr, end="")
                    print("--- end ---", file=sys.stderr)
                return 1
            total_queries += len(prog.queries)

    if args.lie:
        print("FAIL: --lie did not trigger a failure", file=sys.stderr)
        return 1

    print(
        f"PASS: {args.programs} random cyclic programs ({total_queries} queries: "
        f"{stats['answered']} answered, {stats['refused']} refused, {stats['undecided']} undecided; "
        f"{stats['exact']} exact, {stats['with_first']} with-first; seed={args.seed}) "
        f"matched the least-fixpoint oracle"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
