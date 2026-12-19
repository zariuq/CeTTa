"""Compare user instructions of the same Prolog entry forms in two builds.

    python3 benchmarks/prolog/entries.py CANDIDATE --reference REFERENCE --apps APPS \\
        [--observer OBSERVER] [--reference-observer OBSERVER] [--runs 3] [--limit 5]
        [--json FILE]

Both executables run identical workloads, each through one entry form:

* the verification goal of 27 applications from SWI-Prolog/bench, as the
  query once(verify),write(ok),nl,halt. in the iso profile;
* a file of 20,000 directives that a shared activation admits, and one of
  2,000 initializers, in the iso and swi profiles;
* a naive reverse of varying input with a checksum, entered as a query,
  through once/1, as an initializer and, in the swi profile, as a main
  initializer.

APPS is a directory with the programs/ folder of SWI-Prolog/bench. The
report records its git revision when it is a checkout, the SHA-256 of
every program and whether the set equals the one at the revision that
docs/prolog.txt names. User instructions come from perf stat -e
instructions:u. Each workload runs RUNS times per executable in
alternating order, and the median is reported with the ratio
candidate/reference. With an observation build of the candidate, or of
the reference, each workload's records show whether its goals ran on
shared activations or on cells, and which operations moved them to cells.
Programs that differ from that revision are measured too; the report says
so. The gate passes when no workload costs more than LIMIT percent above
the reference. Every run must print the expected output, and every --only
filter must match at least one workload.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

APPLICATIONS = """boyer browse chat_parser chrlike crypt datastruct derive divide10 fast_mu
meta meta_qsort nreverse ops8 poly_10 prover qsort queens_8 query reducer rules sendmore
serialise sieve symbolic tak times10 zebra""".split()
# The SHA-256 of each of the 27 programs at the revision of
# SWI-Prolog/bench that docs/prolog.txt names.
PINNED_REVISION = "c5bc06bbb3957808a6aa7881e4324128af7616e2"
PINNED_PROGRAMS = {
    "boyer.pl": "9b375ec208e4f73839bb9014ee68c10ddd6898a52b6beb2a61941a9a544e47e0",
    "browse.pl": "db2524a41d0e0b92f4fe8ca2b67dab447cfcdeab8a12440b9accd498e10a4976",
    "chat_parser.pl": "b294d508f22748327281a4829c67287ba080ae622f9c1604219008a981af2c83",
    "chrlike.pl": "ec035f188487faf83616dc5a9444e7dd6e146104aa4b4bb75ff420e13bdbd207",
    "crypt.pl": "5ad820a2c7f52b21ed8f161f8dc2dc33c6e029028fef81b30bf6f7bcaef13c24",
    "datastruct.pl": "c438378d044c4f533fd04f7fb3f821d2161edd1eb3b9010940791e697c70c3f5",
    "derive.pl": "fd7cdb07a5400f3d5c14031d71ffc51654774c9f7ea83294871f2f44ced71e3e",
    "divide10.pl": "966c60c2071bc482f056a276f258938f1621eebf0918b9131efed15300837930",
    "fast_mu.pl": "dde4461b9690d2da3af2fed3792d577a86d99b5d2433f17d75f94540e188b715",
    "meta.pl": "c4b1dadcfcfc980dbbd30a383b3aa6bf2ea53e277f8e0a57abfebd39bd859cbc",
    "meta_qsort.pl": "cf0878d97a849455ab98a6588c76dce0caa851cf3dc828ea1316eabbcbbdb9e8",
    "nreverse.pl": "3d749a2042c64a80b9bc3dce5ab03fe0b319e728cac7d4f204a6f3df2efa7760",
    "ops8.pl": "c4de5ac0bc55bba8e8cc223d0e6f753e653255daf2a3868e164af9e00565f4f7",
    "poly_10.pl": "cc17409b2b46c7812b09466b2fc2a15b10a6f8a7b8e46d5ba2b98d13f7b4abee",
    "prover.pl": "32ee384ec6665b89b75826547c1d455ae19c0cce32cec8c19a47513a30697898",
    "qsort.pl": "819b17de0cdfdd326f4f5c96d6ac9d11e2a3963af5f808f6cad317e91e28d8e0",
    "queens_8.pl": "9890bf56e889dbfd9db69c4604dc1cbe71f56c7a0fcd1266934f6d0f72c9943d",
    "query.pl": "58871ded72445402e7a9409ad84c19844505388fac1ef4a8a685ea3953992636",
    "reducer.pl": "826bdb00b82ea0e4ccff09a9a8f2b7c6570a3eca699e1f365eddcb5b6701d808",
    "rules.pl": "09adee2c12b09dbc73157c9eeab1a44af508402930e4d0c28de39a9b5b34c08a",
    "sendmore.pl": "5ccee0fdcf13e3ea1a3e537508015771276802b4f2373a074c1a37f2d097800b",
    "serialise.pl": "2a5d6bcd559bffe5d017c0417c6fdd27b2f0659a12da00a1fc69ef64061a18f4",
    "sieve.pl": "8c9d76a1bdf1ee9d973b3d7b86301e03281b7d1a91230ea12739f74d108683b6",
    "symbolic.pl": "b9a903782856cadebf181d896167572a7fd2f0c7868c6fb08c580e12f4ef65d7",
    "tak.pl": "58174eaa1f42565df487c8a1e84532d709318d792881f801e9f18ebbaee7e24c",
    "times10.pl": "cf010adff9d9684439198debc0924e40ed3d1abcb42194af19640be7966ddbe3",
    "zebra.pl": "2153ea56b162c453bc79170ea66863812cea6911ebc5a28ebe36a38b910a7501",
}

NREV = """app([], L, L).
app([H|T], L, [H|R]) :- app(T, L, R).
nrev([], []).
nrev([H|T], R) :- nrev(T, RT), app(RT, [H], R).
range(I, N, []) :- I >= N, !.
range(I, N, [I|T]) :- J is I + 1, range(J, N, T).
fold([], S, S).
fold([X|Xs], S0, S) :- S1 is (S0 * 31 + X) mod 1000000007, fold(Xs, S1, S).
bench(K, C) :- bench(0, K, 0, C).
bench(K, K, C, C) :- !.
bench(I, K, C0, C) :-
    L is 150 + (I * 7919) mod 250, E is I + L,
    range(I, E, Xs), nrev(Xs, Rs), fold(Rs, C0, C1),
    J is I + 1, bench(J, K, C1, C).
main :- bench(60, C), write(C), nl.
"""
CHECKSUM = "737383119\n"


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def provenance(apps):
    """Where the programs come from: a revision and the hash of each file."""
    programs = apps / "programs"
    files = {f"{name}.pl": sha256(programs / f"{name}.pl")
             if (programs / f"{name}.pl").is_file() else None for name in APPLICATIONS}
    digest = hashlib.sha256("".join(f"{n} {h}\n" for n, h in sorted(files.items()))
                            .encode()).hexdigest()
    missing = [name for name, h in files.items() if h is None]
    # Only a checkout whose top level is APPS has a revision of its own.
    top = subprocess.run(["git", "-C", str(apps), "rev-parse", "--show-toplevel", "HEAD"],
                         capture_output=True, text=True)
    lines = top.stdout.split()
    checkout = top.returncode == 0 and len(lines) == 2 and Path(lines[0]).resolve() == apps
    return {
        "directory": str(apps),
        "git_revision": lines[1] if checkout else None,
        "programs_sha256": files,
        "set_sha256": digest,
        "pinned_revision": PINNED_REVISION,
        "equals_pinned_programs": files == PINNED_PROGRAMS,
        "missing_programs": missing,
    }


def workloads(apps, work):
    """(name, profile, arguments, expected stdout, kind of the measured goal records)."""
    rows = []
    for name in APPLICATIONS:
        rows.append((f"app {name}", "iso",
                     ["--query", "once(verify),write(ok),nl,halt.",
                      str(apps / "programs" / f"{name}.pl")], "ok\n", "query"))
    directives = work / "directives.pl"
    directives.write_text("".join(f":- X = g({i},Y), Y = k, X == g({i},k).\n"
                                  for i in range(20000)))
    initializers = work / "initializers.pl"
    initializers.write_text("p(1). p(2). p(3).\n" +
                            ":- initialization((p(X), X >= 2)).\n" * 2000)
    for profile in ("iso", "swi"):
        rows.append((f"directives {profile}", profile, ["--query", "true.", str(directives)],
                     "true ;\nfalse.\n", "directive"))
        rows.append((f"initializers {profile}", profile, ["--query", "true.", str(initializers)],
                     "true ;\nfalse.\n", "initializer"))
    query = work / "nrev.pl"
    query.write_text(NREV)
    init = work / "nrev_init.pl"
    init.write_text(NREV + ":- initialization(main).\n")
    main = work / "nrev_main.pl"
    main.write_text(NREV + ":- initialization(main, main).\n")
    for profile in ("iso", "swi"):
        rows.append((f"nrev query {profile}", profile, ["--query", "main.", str(query)],
                     CHECKSUM + "true ;\nfalse.\n", "query"))
        rows.append((f"nrev once {profile}", profile, ["--query", "once(main).", str(query)],
                     CHECKSUM + "true ;\nfalse.\n", "query"))
        rows.append((f"nrev initializer {profile}", profile, [str(init)], CHECKSUM,
                     "initializer"))
    rows.append(("nrev main swi", "swi", [str(main)], CHECKSUM, "main"))
    return rows


def instructions(exe, profile, args, expected, work):
    """User instructions of one run, after checking its output."""
    report = work / "perf.csv"
    cmd = ["perf", "stat", "-x,", "-e", "instructions:u", "-o", str(report), "--",
           str(exe), "--lang", "prolog", "--profile", profile, *args]
    run = subprocess.run(cmd, cwd=work, stdin=subprocess.DEVNULL, capture_output=True, text=True,
                         timeout=600, env=dict(os.environ, LC_ALL="C"))
    if run.returncode or run.stdout != expected or run.stderr:
        raise ValueError(f"{exe} {profile} {args} gave {run.returncode} {run.stdout[:200]!r} "
                         f"{run.stderr[:200]!r}")
    for line in report.read_text().splitlines():
        fields = line.split(",")
        if len(fields) >= 3 and fields[2] == "instructions:u" and fields[0].isdigit():
            return int(fields[0])
    raise ValueError(f"no instructions counter for {cmd}")


def representation(observer, profile, args, kind, work):
    """Summarize the observation records of the measured goals."""
    records = work / "observe.jsonl"
    if records.exists():
        records.unlink()
    run = subprocess.run([str(observer), "--lang", "prolog", "--profile", profile, *args],
                         cwd=work, stdin=subprocess.DEVNULL, capture_output=True, text=True,
                         timeout=600, env=dict(os.environ, CETTA_PROLOG_OBSERVE=str(records)))
    if run.returncode:
        raise ValueError(f"{observer} {args} gave {run.returncode} {run.stderr[:200]!r}")
    goals = [json.loads(line) for line in records.read_text().splitlines()]
    goals = [g for g in goals if g["kind"] == kind]
    if kind == "query":
        goals = goals[-1:]
    seen = {key: sum(g["seen"][key] for g in goals)
            for key in ("entered", "cell_begin", "transfer", "shared_step", "cell_step")}
    moved = {}
    for g in goals:
        for key, count in g["moved"].items():
            moved[key] = moved.get(key, 0) + count
    steps = seen["shared_step"] + seen["cell_step"]
    return {
        "goals": len(goals),
        "entered_shared": seen["entered"],
        "started_on_cells": seen["cell_begin"],
        "transfers": moved,
        "cell_step_share": round(seen["cell_step"] / steps, 4) if steps else 0.0,
    }


def describe(r):
    if not r:
        return ""
    where = (f"{r['entered_shared']}/{r['goals']} shared"
             + (f", {r['started_on_cells']} on cells" if r["started_on_cells"] else ""))
    moved = "; ".join(f"{k} x{v}" for k, v in sorted(r["transfers"].items()))
    return f"{where}, cell steps {100 * r['cell_step_share']:.2f}%" + (f", moved: {moved}"
                                                                        if moved else "")


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--reference", type=Path, required=True)
    parser.add_argument("--apps", type=Path, required=True,
                        help="Directory with the programs folder of SWI-Prolog/bench")
    parser.add_argument("--observer", type=Path,
                        help="Observation build with the candidate's sources")
    parser.add_argument("--reference-observer", type=Path,
                        help="Observation build with the reference's sources")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--limit", type=float, default=5.0,
                        help="Largest accepted cost above the reference, in percent")
    parser.add_argument("--only", action="append", default=[],
                        help="Run only workloads whose name starts with this text")
    parser.add_argument("--json", type=Path, help="Write the full report to this file")
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("runs must be positive")
    candidate, reference = args.candidate.resolve(), args.reference.resolve()
    apps = args.apps.resolve()
    report = {
        "candidate": {"path": str(candidate), "sha256": sha256(candidate)},
        "reference": {"path": str(reference), "sha256": sha256(reference)},
        "inputs": provenance(apps),
        "runs": args.runs,
        "limit_percent": args.limit,
        "workloads": [],
    }
    for label, observer in (("observer", args.observer),
                            ("reference_observer", args.reference_observer)):
        if observer:
            report[label] = {"path": str(observer.resolve()), "sha256": sha256(observer)}
    inputs = report["inputs"]
    if inputs["missing_programs"]:
        parser.error("missing programs: " + ", ".join(inputs["missing_programs"]))
    print(f"inputs: {inputs['directory']} revision {inputs['git_revision'] or 'none'}, "
          f"programs {inputs['set_sha256'][:16]}, "
          + ("equal to SWI-Prolog/bench " + PINNED_REVISION[:12] if inputs["equals_pinned_programs"]
             else "NOT the pinned programs"))
    print(f"candidate {report['candidate']['sha256'][:12]}  "
          f"reference {report['reference']['sha256'][:12]}  runs {args.runs}")
    print("workload candidate reference ratio | candidate representation | reference representation")
    over, matched = [], set()
    with tempfile.TemporaryDirectory() as root:
        work = Path(root)
        for name, profile, cmd, expected, kind in workloads(apps, work):
            hits = {o for o in args.only if name.startswith(o)}
            if args.only and not hits:
                continue
            matched |= hits
            samples = {"candidate": [], "reference": []}
            for i in range(args.runs):
                order = (("candidate", candidate), ("reference", reference))
                for which, exe in order[::-1] if i % 2 else order:
                    samples[which].append(instructions(exe, profile, cmd, expected, work))
            c, r = (statistics.median(samples["candidate"]),
                    statistics.median(samples["reference"]))
            row = {"name": name, "profile": profile, "candidate": c, "reference": r,
                   "ratio": c / r, "samples": samples}
            if args.observer:
                row["representation"] = representation(args.observer.resolve(), profile, cmd,
                                                       kind, work)
            if args.reference_observer:
                row["reference_representation"] = representation(
                    args.reference_observer.resolve(), profile, cmd, kind, work)
            report["workloads"].append(row)
            if row["ratio"] > 1 + args.limit / 100:
                over.append(name)
            print(f"{name} {c:.0f} {r:.0f} {row['ratio']:.4f} | "
                  f"{describe(row.get('representation'))} | "
                  f"{describe(row.get('reference_representation'))}", flush=True)
    report["over_limit"] = over
    unmatched = [o for o in args.only if o not in matched]
    if unmatched:
        sys.exit("no workload matches --only " + ", ".join(unmatched))
    if args.json:
        args.json.write_text(json.dumps(report, indent=1) + "\n")
    if over:
        print(f"FAIL: {len(over)} of {len(report['workloads'])} workloads cost more than "
              f"{args.limit:g}% above the reference: {', '.join(over)}")
        sys.exit(1)
    print(f"PASS: {len(report['workloads'])} workloads within {args.limit:g}% of the reference")


if __name__ == "__main__":
    main()
