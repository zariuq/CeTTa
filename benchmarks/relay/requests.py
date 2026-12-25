"""Publish the same set of possible successor bags, without route numbers.

Each program requires n-1 inspections before consuming its last vote.
Repeating a key allows sharing; independent keys can leave an exponential
frontier. Every grant requires an all-results proof and checked rows.
--evidence measures writing a coverage article, receiving it in a fresh
process including grant and preview, and doing both in one session.
"""
import argparse
import subprocess
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure

ROOT = Path(__file__).resolve().parents[2]

DECLS = """
!(import! &self lists (cons List nil))
!(import-as! &self mathematics math)
!(import! &self effects (AskFor Return))
!(import! &self policy (decide pass veto Vote))
!(import! &self session (Access look spend))
(: Choice (Inductive 0 (Sort 0)
     (Constructors (use-first Choice) (use-other Choice) (wait-here Choice) (send-away Choice))))
(: keep-local (Definition (Pi x Choice Vote)
   (fn x (IndG Choice (Params) (fn a Vote)
     (Cases (Case use-first pass) (Case use-other pass) (Case wait-here pass) (Case send-away veto))
     (Indices) x))))
(: safety (Definition (List (Pi s Choice Vote))
   (cons (Pi s Choice Vote) (Ref keep-local) (nil (Pi s Choice Vote)))))
(: allowed (Definition (Pi x Choice (Sort 0))
   (fn x (Id Vote (Ref decide Choice x (Ref safety)) pass))))
(: replies (Definition (Pi k Nat (List Vote))
   (fn k (cons Vote pass (cons Vote veto (nil Vote))))))
(: decide-local (Definition (Pi v Vote Choice)
   (fn v (IndG Vote (Params) (fn w Choice)
      (Cases (Case pass use-first) (Case veto use-other)) (Indices) v))))
(: decide-ok (Definition (Pi v Vote (Ref allowed (Ref decide-local v)))
   (fn v (IndG Vote (Params) (fn w (Ref allowed (Ref decide-local w)))
      (Cases (Case pass (Refl pass)) (Case veto (Refl pass))) (Indices) v))))
"""


def late():
    # Keep the same menus, sharing of identical continuations and
    # the same typed proof of retained rows; minimize only at the root.
    original = (ROOT / "lib/relay_path_frontier.metta").read_text()
    insert = "(outcome:insert $acc (frontier:extend $side $e))"
    seal = "(frontier:review $original $xs)"
    if original.count(insert) != 1 or original.count(seal) != 1:
        raise ValueError("the late reduction control needs updating")
    return original.replace(insert, "(cons-atom (frontier:extend $side $e) $acc)").replace(
        seal, "(frontier:review $original (foldl-atom $xs () $w $x (outcome:insert $w $x)))")


def client(n, mode, workload):
    q = "(Access Nat) (fn q Vote) Choice"
    program = f"(AskFor {q} (spend Nat zero) (fn v (Return {q} (Ref decide-local v))))"
    proof = "(Ref decide-ok)"
    facts = ["(Start desk)", "(Reply desk zero pass)", "(Reply desk zero veto)"]
    for j in range(1, n):
        key = "zero"
        if workload == "independent":
            key = "(succ " * j + "zero" + ")" * j
            facts.extend(f"(Reply desk {key} {v})" for v in ("pass", "veto"))
        program = f"(AskFor {q} (look Nat {key}) (fn v {program}))"
        proof = f"(fn v {proof})"
    prelude = late() if mode == "late" else f"!(import! &self {mode})"
    operation = "frontier" if mode == "late" else mode
    return f"""{prelude}
{DECLS}
!(bind! &ss (quote (Session Nat (fn i Vote) Choice (Ref allowed) (Ref replies) {program} {proof})))
!(bind! &w (world:new (quote ({" ".join(facts)}))))
!(bind! &g ({operation}:grant &w desk &ss))
!(let $p (propose &g)
   (case $p
     ((no-match NoMatch)
      ($offers (sort-atom (map-atom (cdr-atom $offers) $ticket (preview $ticket)))))))
"""


def answers(source):
    """The two offers, after one () for each import and binding."""
    return ("[()]\n" * (source.count("!(import") + source.count("!(bind!"))
            + "[((Observed (Returned desk outcome use-first)) "
              "(Observed (Returned desk outcome use-other)))]\n")


def evidence(binary, kind, depth):
    text = "!(import! &self cover)\n" + client(depth, "frontier", kind)
    send = text.split("!(bind! &w")[0] + "!(cover:build (math:freeze) &ss)"
    sent = subprocess.run([binary, "--lang", "relay", "--expr", send],
                          capture_output=True, check=True, text=True, timeout=60).stdout
    article = sent.splitlines()[-1][1:-1]
    expected = 1 << (depth if kind == "independent" else 1)
    if not article.startswith("(Article ") or article.count("(Cut ") != depth + 2:
        raise ValueError(f"{kind}, {depth}: incomplete proof")
    # Check that the root exhibits the expected number of incomparable
    # demands. In particular compression cannot merge independent keys.
    if article.rsplit("(Cut ", 1)[1].count("(Action ") != expected:
        raise ValueError(f"{kind}, {depth}: wrong size of final table")
    call = "(frontier:grant &w desk &ss)"
    receive = text.replace(call, f"(cover:grant &w desk &ss (quote {article}))")
    local = text.replace(call, "(cover:grant &w desk &ss (cover:build (math:freeze) &ss))")
    # The producer's byte check is a determinism control. The semantic
    # tests run in a second process with declarations and a fixed goal.
    print(kind, depth, "article", len(article.encode()), "bytes", flush=True)
    return {"build": (send, sent), "receive": (receive, answers(receive)), "local": (local, answers(local))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--evidence", action="store_true")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("workload requests mode instructions peak_KiB")
    for kind, depth in [("repeat", 1), ("repeat", 3), ("repeat", 7), ("repeat", 9),
                        ("independent", 4), ("independent", 6)]:
        if args.evidence:
            jobs = evidence(binary, kind, depth)
        else:
            programs = {mode: client(depth, mode, kind) for mode in ("outcome", "late", "frontier")}
            jobs = {mode: (text, answers(text)) for mode, text in programs.items()}
        samples = {mode: [] for mode in jobs}
        for rep in range(args.repeat):
            for mode in list(samples)[::1 if rep % 2 == 0 else -1]:
                samples[mode].append(measure(binary, *jobs[mode]))
        for mode, sample in samples.items():
            print(kind, depth, mode, *(median(vals) for vals in zip(*sample)), flush=True)


if __name__ == "__main__":
    main()
