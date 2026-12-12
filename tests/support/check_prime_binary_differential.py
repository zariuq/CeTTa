#!/usr/bin/env python3
"""Differential test of two CeTTa binaries on Prime programs.

Each program runs under a reference binary and a candidate binary on the
seven Prime routes (the default, the prepared pure reference, the relational
plan reference, the slot frame reference, the collector off, the collector
with a 1 MB budget, and the prepared pure reference with that collector).
stdout, stderr and the exit status must be byte-identical.  A difference
fails the test and is reduced to its smallest program: top-level forms are
dropped, depths lowered and subterms replaced by their parts while the
difference persists.

The programs are the generated corpus (prime_differential_programs.py) and
the named fixtures below, which always run.

usage: check_prime_binary_differential.py --reference BIN --candidate BIN
       [--seed S] [--count N] [--start I] [--named] [--program FILE ...]
       [--routes NAME,...] [--jobs J] [--timeout SECONDS] [--out DIR]
       [--no-shrink]
Exit 0: no difference; 1: a difference; 2: a usage or execution error.
"""

import argparse
import collections
import concurrent.futures
import os
import re
import shlex
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import prime_differential_programs as programs  # noqa: E402

ROUTES = collections.OrderedDict([
    ("default", {}),
    ("prepared-pure-reference", {"CETTA_PREPARED_PURE_REFERENCE": "1"}),
    ("relational-plan-reference", {"CETTA_PRIME_RELATIONAL_PLAN_REFERENCE": "1"}),
    ("slot-frame-reference", {"CETTA_PETTA_EQUATION_SLOT_FRAME_REFERENCE": "1"}),
    ("collector-1mb", {"CETTA_GC": "1", "CETTA_GC_BUDGET_MB": "1"}),
    ("collector-off", {"CETTA_GC": "0"}),
    ("prepared-pure-reference-collector-1mb", {
        "CETTA_PREPARED_PURE_REFERENCE": "1", "CETTA_GC": "1",
        "CETTA_GC_BUDGET_MB": "1"}),
])

# Fixtures that pin the binding routes a call's caller can observe and the
# closure captures of Need cells; they run whatever the seed.
NAMED_FIXTURES = (
    "tests/prime/call_environment_trimming.metta",
    "tests/prime/need_closure_capture.metta",
    "tests/prime/need_origin_boundary.metta",
    "tests/prime/need_case_pattern_values.metta",
    "tests/prime/need_match_pattern_values.metta",
    "tests/prime/need_sequential_unification_refinement.metta",
    "tests/prime/need_suspension_rights.metta",
    "tests/prime/need_sharing_boundary.metta",
    "tests/prime/need_explicit_control.metta",
)

TIMEOUT_STATUS = "timeout"


def run_one(prefix, binary, path, env_extra, timeout, cwd):
    env = dict(os.environ)
    env.update(env_extra)
    try:
        proc = subprocess.run(prefix + [binary, "--lang", "prime", path],
                              capture_output=True, timeout=timeout, env=env,
                              cwd=cwd)
        return proc.stdout, proc.stderr, proc.returncode
    except subprocess.TimeoutExpired as exc:
        return exc.stdout or b"", exc.stderr or b"", TIMEOUT_STATUS


def stopped(result):
    """A run that did not finish: a timeout or a signal (a negative status,
    or 128 + the signal from a runner prefix)."""
    status = result[2]
    return status == TIMEOUT_STATUS or status < 0 or status in (137, 143)


class Runner:
    def __init__(self, reference, candidate, timeout, cwd, scratch, prefix):
        self.prefix = prefix
        self.reference = reference
        self.candidate = candidate
        self.timeout = timeout
        self.cwd = cwd
        self.scratch = scratch
        self.counter = 0

    def compare_text(self, text, route):
        self.counter += 1
        fd, path = tempfile.mkstemp(suffix=".metta", dir=self.scratch)
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(text)
        try:
            return self.compare_path(path, route)
        finally:
            os.unlink(path)

    def compare_path(self, path, route):
        env = ROUTES[route]
        ref = run_one(self.prefix, self.reference, path, env, self.timeout, self.cwd)
        cand = run_one(self.prefix, self.candidate, path, env, self.timeout, self.cwd)
        return ref, cand


FRESH_VAR_RE = re.compile(rb'(\$[A-Za-z0-9_\-+\?!]*)#\d+')


def canonicalize_fresh_vars(data):
    """Bijectively rename generated `#digits` variable suffixes in order of
    first appearance, fixing non-suffixed query variables and preserving
    sharing, duplicates, and token order."""
    mapping = {}

    def replace(match):
        token = match.group(0)
        prefix = match.group(1)
        mapped = mapping.get(token)
        if mapped is None:
            mapped = b"%s#@%d" % (prefix, len(mapping))
            mapping[token] = mapped
        return mapped

    return FRESH_VAR_RE.sub(replace, data)


def results_match(ref, cand, alpha_equiv=False):
    if ref == cand:
        return True
    if not alpha_equiv:
        return False
    if ref[2] != cand[2]:
        return False
    return (canonicalize_fresh_vars(ref[0]) == canonicalize_fresh_vars(cand[0]) and
            canonicalize_fresh_vars(ref[1]) == canonicalize_fresh_vars(cand[1]))


def classify_difference(ref, cand):
    if ref[2] != cand[2]:
        return "status-diff"
    if (canonicalize_fresh_vars(ref[0]) == canonicalize_fresh_vars(cand[0]) and
            canonicalize_fresh_vars(ref[1]) == canonicalize_fresh_vars(cand[1])):
        return "fresh-var-rename-only"
    if (b"stack-exhausted" in ref[1] and b"stack-exhausted" in cand[1]) or (
            b"StackOverflow" in ref[0] and b"StackOverflow" in cand[0]):
        return "stack-overflow-subject-diff"
    return "semantic-diff"


def outcome_kind(result):
    out, err, status = result
    if stopped(result):
        return "stopped"
    if b"(Error " in out or err.strip():
        return "error"
    if out.strip():
        return "answers"
    return "empty"


# ---- shrinking --------------------------------------------------------------

def tokenize(text):
    tokens = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
        elif c == ";":
            while i < n and text[i] != "\n":
                i += 1
        elif c in "()":
            tokens.append(c)
            i += 1
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            tokens.append(text[i:j + 1])
            i = j + 1
        else:
            j = i
            while j < n and not text[j].isspace() and text[j] not in '();"':
                j += 1
            tokens.append(text[i:j])
            i = j
    return tokens


def parse_forms(text):
    """Top-level forms as (bang, tree) pairs; a tree is a str or a list."""
    tokens = tokenize(text)
    pos = 0

    def parse():
        nonlocal pos
        tok = tokens[pos]
        pos += 1
        if tok == "(":
            items = []
            while tokens[pos] != ")":
                items.append(parse())
            pos += 1
            return items
        return tok

    forms = []
    while pos < len(tokens):
        bang = False
        if tokens[pos] == "!":
            bang = True
            pos += 1
        forms.append((bang, parse()))
    return forms


def render_tree(tree):
    if isinstance(tree, str):
        return tree
    return "(" + " ".join(render_tree(t) for t in tree) + ")"


def render_forms(forms):
    return "".join(("!" if bang else "") + render_tree(tree) + "\n"
                   for bang, tree in forms)


def subterm_paths(tree, prefix=()):
    yield prefix
    if isinstance(tree, list):
        for i, child in enumerate(tree):
            yield from subterm_paths(child, prefix + (i,))


def get_at(tree, path):
    for i in path:
        tree = tree[i]
    return tree


def replace_at(tree, path, value):
    if not path:
        return value
    copy = list(tree)
    copy[path[0]] = replace_at(tree[path[0]], path[1:], value)
    return copy


def tree_size(tree):
    if isinstance(tree, str):
        return 1
    return 1 + sum(tree_size(t) for t in tree)


def shrink(text, still_differs, budget):
    """Greedy reduction while still_differs(text) holds."""
    forms = parse_forms(text)
    attempts = 0

    def accept(candidate_forms):
        nonlocal attempts
        attempts += 1
        return still_differs(render_forms(candidate_forms))

    progress = True
    while progress and attempts < budget:
        progress = False
        # Drop whole top-level forms.
        i = 0
        while i < len(forms) and attempts < budget:
            trial = forms[:i] + forms[i + 1:]
            if trial and accept(trial):
                forms = trial
                progress = True
            else:
                i += 1
        # Lower numbers (depths) and simplify subterms.
        for fi in range(len(forms)):
            changed = True
            while changed and attempts < budget:
                changed = False
                bang, tree = forms[fi]
                for path in list(subterm_paths(tree)):
                    if attempts >= budget:
                        break
                    sub = get_at(tree, path)
                    candidates = []
                    if isinstance(sub, str) and sub.isdigit() and int(sub) > 1:
                        k = int(sub)
                        candidates = [str(v) for v in sorted({1, k // 2, k - 1}) if v < k]
                    elif isinstance(sub, list) and path:
                        candidates = [c for c in sub if tree_size(c) < tree_size(sub)]
                        candidates.append("0")
                    for cand in candidates:
                        new_tree = replace_at(tree, path, cand)
                        trial = forms[:fi] + [(bang, new_tree)] + forms[fi + 1:]
                        if accept(trial):
                            forms = trial
                            tree = new_tree
                            changed = progress = True
                            break
                    if changed:
                        break
    return render_forms(forms), attempts


# ---- the corpus ------------------------------------------------------------

def corpus(args):
    items = []
    if args.named:
        for rel in NAMED_FIXTURES:
            path = os.path.join(args.cwd, rel)
            if not os.path.exists(path):
                raise SystemExit("missing named fixture %s" % rel)
            with open(path, encoding="utf-8") as f:
                items.append((rel, f.read()))
    for path in args.program or ():
        with open(path, encoding="utf-8") as f:
            items.append((path, f.read()))
    for i in range(args.start, args.start + args.count):
        items.append(("seed %d program %d" % (args.seed, i),
                      programs.generate(args.seed, i)))
    return items


def summarize(result):
    out, err, status = result
    tail = (out + err)[-400:].decode("utf-8", "replace")
    return "status=%s %s" % (status, tail.replace("\n", "\\n"))


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--reference", required=True)
    ap.add_argument("--candidate", required=True)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=100)
    ap.add_argument("--start", type=int, default=0)
    ap.add_argument("--named", action="store_true",
                    help="also run the named fixtures")
    ap.add_argument("--program", action="append",
                    help="also run this program file")
    ap.add_argument("--routes", default=",".join(ROUTES))
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout", type=float, default=60.0)
    ap.add_argument("--out", help="directory for differing programs")
    ap.add_argument("--no-shrink", action="store_true")
    ap.add_argument("--alpha-equiv", action="store_true",
                    help="compare outputs up to bijective renaming of generated #digits fresh variables")
    ap.add_argument("--runner-prefix", default="",
                    help="command words each binary run starts with")
    ap.add_argument("--progress", help="file that receives one line per run pair")
    ap.add_argument("--shrink-budget", type=int, default=600)
    ap.add_argument("--cwd", default=os.getcwd(),
                    help="tree the named fixtures are read from and runs start in")
    args = ap.parse_args()

    for b in (args.reference, args.candidate):
        if not os.access(b, os.X_OK):
            print("not an executable: %s" % b)
            return 2
    routes = [r for r in args.routes.split(",") if r]
    for r in routes:
        if r not in ROUTES:
            print("unknown route %s (known: %s)" % (r, ", ".join(ROUTES)))
            return 2
    reference = os.path.abspath(args.reference)
    candidate = os.path.abspath(args.candidate)
    out_dir = args.out
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
    scratch = tempfile.mkdtemp(prefix="prime-binary-differential-")
    runner = Runner(reference, candidate, args.timeout, args.cwd, scratch,
                    shlex.split(args.runner_prefix))
    progress = open(args.progress, "a", encoding="utf-8") if args.progress else None

    items = corpus(args)
    tasks = [(name, text, route) for name, text in items for route in routes]
    kinds = collections.Counter()
    diff_classes = collections.Counter()
    differences = []
    both_stopped = []
    started = time.time()

    def work(task):
        name, text, route = task
        ref, cand = runner.compare_text(text, route)
        return name, text, route, ref, cand

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for name, text, route, ref, cand in pool.map(work, tasks):
            kinds[outcome_kind(cand)] += 1
            if not results_match(ref, cand, args.alpha_equiv):
                diff_class = classify_difference(ref, cand)
                diff_classes[diff_class] += 1
                verdict = "DIFF(%s)" % diff_class
                differences.append((name, text, route, ref, cand, diff_class))
            elif ref != cand:
                diff_classes["fresh-var-rename-only"] += 1
                verdict = "alpha-same"
            elif stopped(ref):
                verdict = "STOPPED"
                both_stopped.append((name, route))
            else:
                verdict = "same"
            if progress:
                progress.write("%s %s [%s] %s\n" % (verdict, name, route, ref[2]))
                progress.flush()

    elapsed = time.time() - started
    print("programs=%d routes=%d runs=%d differences=%d both-stopped=%d "
          "elapsed=%.1fs" % (len(items), len(routes), len(tasks),
                              len(differences), len(both_stopped), elapsed))
    print("candidate outcomes: " + " ".join(
        "%s=%d" % (k, kinds[k]) for k in ("answers", "empty", "error", "stopped")))
    if diff_classes:
        print("difference classes: " + " ".join(
            "%s=%d" % (k, diff_classes[k]) for k in sorted(diff_classes)))
    for name, route in both_stopped:
        print("BOTH-STOPPED %s [%s]" % (name, route))

    reported = set()
    for index, (name, text, route, ref, cand, diff_class) in enumerate(differences):
        print("DIFF [%s] %s [%s]" % (diff_class, name, route))
        print("  reference: %s" % summarize(ref))
        print("  candidate: %s" % summarize(cand))
        if out_dir:
            stem = os.path.join(out_dir, "diff-%03d" % index)
            with open(stem + ".metta", "w", encoding="utf-8") as f:
                f.write(text)
        if args.no_shrink or name in reported:
            continue
        reported.add(name)

        def still_differs(candidate_text, route=route):
            r, c = runner.compare_text(candidate_text, route)
            return not results_match(r, c, args.alpha_equiv)

        small, attempts = shrink(text, still_differs, args.shrink_budget)
        r, c = runner.compare_text(small, route)
        print("  smallest program (%d attempts):" % attempts)
        for line in small.splitlines():
            print("    " + line)
        print("  smallest reference: %s" % summarize(r))
        print("  smallest candidate: %s" % summarize(c))
        if out_dir:
            with open(os.path.join(out_dir, "diff-%03d.min.metta" % index),
                      "w", encoding="utf-8") as f:
                f.write(small)
    os.rmdir(scratch)
    return 1 if differences else 0


if __name__ == "__main__":
    sys.exit(main())
