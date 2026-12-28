#!/usr/bin/env python3
"""Run SWI-Prolog's own tests, extracted as programs, on swipl and on CeTTa.

    swipl tests/prolog/upstream/extract.pl -- DIR FILE...
    tests/prolog/upstream.py CETTA DIR [--jobs N] [--only TEXT] [--seconds S]

FILE is a test file of a checkout of swipl-devel, such as tests/core/test_arith.pl.
A test counts only where swipl passes it in this form. swipl's results are kept
in DIR.swi.json, CeTTa's last results in DIR.cetta.json.

Use --renew-from OLD with a new DIR to run the original extracted test bodies
with the current driver. The original cases and their results are untouched."""
import argparse, collections, json, os, re, resource, subprocess, tempfile, time
from pathlib import Path
from case_workers import add_jobs, ordered_cases
a = argparse.ArgumentParser(); a.add_argument("cetta"); a.add_argument("dir"); add_jobs(a)
a.add_argument("--only"); a.add_argument("--seconds", type=float, default=10)
a.add_argument("--renew-from", type=Path, help="copy the original cases with an updated driver")
a.add_argument("--fresh", action="store_true", help="ignore the previous SWI results")
a.add_argument("--strict", action="store_true", help="fail on any missing or mismatching qualified result")
a = a.parse_args()


def renew(old, new):
    """Replace only the driver following each generated the_test/2 fact."""
    cases = sorted(old.glob("*.pl"))
    if not cases or new.exists() or any(new.with_name(new.name + suffix).exists()
                                        for suffix in (".swi.json", ".cetta.json")):
        raise ValueError("Expected an existing extraction and a fresh destination")
    runner = Path(__file__).with_name("upstream").joinpath("runner.pl").read_bytes()
    marker = b"\n:-(test_main,','(the_test(A,B),"
    new.mkdir()
    for path in cases:
        data = path.read_bytes()
        head, separator, tail = data.partition(marker)
        if (not separator or marker in tail or
                not head.splitlines()[-1].startswith(b"the_test(") or
                not tail.rstrip().endswith(b":-(initialization(test_main)).")):
            raise ValueError(f"{path.name} has an unexpected driver boundary")
        (new / path.name).write_bytes(head + b"\n" + runner +
                                     b"\n:- initialization('$cetta_test_entry').\n")


if a.renew_from:
    renew(a.renew_from.resolve(), Path(a.dir).resolve())
D = Path(a.dir).resolve(); files = sorted(p for p in D.glob("*.pl") if not a.only or a.only in p.name)
if not files:
    raise SystemExit("No upstream cases selected")
# Children inherit this setting before any worker threads are started.
resource.setrlimit(resource.RLIMIT_CORE, (0, resource.getrlimit(resource.RLIMIT_CORE)[1]))
def run(cmd):
    with tempfile.TemporaryDirectory() as tmp:
        try: r = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, timeout=a.seconds, cwd=tmp)
        except subprocess.TimeoutExpired: return "no end"
        out = r.stdout.decode("utf8", "replace"); m = re.findall(r"^#result (.*)$", out, re.M)
        if m and not r.returncode: return m[-1][:400]
        return f"no result, exit {r.returncode}: " + (r.stderr.decode("utf8", "replace").strip().split("\n")[-1][:300])
def both(cmd, todo):
    def case(path):
        return path.name, run(cmd + [str(path)])
    return dict(ordered_cases(case, todo, a.jobs))
t0 = time.time(); keep = D.with_name(D.name + ".swi.json"); swi = json.loads(keep.read_text()) if keep.exists() and not a.fresh else {}
swi.update(both(["swipl", "-q", "-f", "none", "-g", "halt"], [p for p in files if p.name not in swi])); keep.write_text(json.dumps(swi, indent=0))
use = [p for p in files if swi[p.name] == "pass"]; t1 = time.time()
got = both([os.path.abspath(a.cetta), "--lang", "prolog", "--profile", "swi"], use)
D.with_name(D.name + ".cetta.json").write_text(json.dumps(got, indent=0))
tab = collections.defaultdict(lambda: [0, 0, 0])
for p in files:
    k = "__".join(p.name.split("__")[:2]); tab[k][0] += 1
    if p.name in got: tab[k][1] += 1; tab[k][2] += got[p.name] == "pass"
for k, (n, u, g) in sorted(tab.items()): print(f"{k:42} {n:4} tests, {u:4} count, CeTTa passes {g:4}")
n = len(use); g = sum(v == "pass" for v in got.values())
print(f"all: {len(files)} tests, {n} count, CeTTa passes {g} ({100*g/max(n,1):.1f}%); swipl {t1-t0:.0f} s, CeTTa {time.time()-t1:.0f} s")
if a.strict:
    failed = [p for p in use if got.get(p.name) != "pass"]
    for path in failed:
        print(path.name, got.get(path.name, "missing"))
    if failed or not use:
        raise SystemExit(1)
