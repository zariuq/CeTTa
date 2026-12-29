#!/usr/bin/env python3
"""Compare sharing of actual scoped Relay proofs at their public receivers.

Each case uses a named proof tree and three native Q-DAG encodings.
The packed variants retain the authored spelling, give each binder its
own name, or reuse names at equal lexical depths. The same proof must
check at the independently supplied endpoint in every representation.

Measure serialized bytes, instructions, peak RSS and optionally heap
allocation. Include deliberately corrupted scopes, references and goals.
"""
from base64 import b64decode, b64encode
import argparse
import copy
import json
from pathlib import Path
import re
import shutil
from statistics import median
import subprocess
import tempfile
from time import perf_counter

ROOT = Path(__file__).resolve().parents[2]
QTREE_SOURCE = (ROOT / "examples/relay/branch_questions.metta").read_text().split(
    "; --- SUMMARY ---", 1
)[0]

TICKET_SOURCE = """!(import-as! &self mathematics math)
(: ticket (Definition (Pi n Nat (Pi w (Id Nat n n) Nat)) (fn n (fn w n))))
!(bind! &m (math:freeze))
!(bind! &head (quote (Ref ticket)))
!(bind! &args-t0 (quote (zero (Refl zero))))
!(bind! &calls (quote (
    (Ask (Ref ticket) (zero (Refl zero)))
    (Ask (Ref ticket) ((succ zero) (Refl (succ zero))))
    (Ask (Ref ticket) ((succ (succ zero)) (Refl (succ (succ zero))))))))
"""

TINY_ID_SOURCE = """!(import-as! &self mathematics math)
(: id (Definition (Pi x Nat Nat) (fn x x)))
!(bind! &m (math:freeze))
!(bind! &head (quote (Ref id)))
!(bind! &args-id (quote (zero)))
"""

TOKEN_RE = re.compile(r'"(?:\\.|[^"\\])*"|[()]|[^()\s"]+')


def check(condition, detail):
    if not condition:
        raise SystemExit(f"FAIL: {detail}")


def parse_sexp(text):
    """Parse a single MeTTa s-expression string into nested Python lists and atoms."""
    stack = [[]]
    pos = 0
    for m in TOKEN_RE.finditer(text):
        check(not text[pos:m.start()].strip(),
              f"unparsed syntax near offset {pos}: {text[pos:m.start()+20]!r}")
        pos = m.end()
        tok = m.group(0)
        if tok == "(":
            stack.append([])
        elif tok == ")":
            check(len(stack) > 1, "unmatched ')' while parsing receipt s-expression")
            stack[-2].append(stack.pop())
        else:
            stack[-1].append(tok)
    check(not text[pos:].strip(), f"unparsed trailing syntax at offset {pos}: {text[pos:pos+20]!r}")
    check(len(stack) == 1 and len(stack[0]) == 1,
          f"expected 1 top-level s-expression, got {len(stack[0])}")
    return stack[0][0]


def fmt_sexp(node):
    if isinstance(node, list):
        return "(" + " ".join(fmt_sexp(x) for x in node) + ")"
    return node


def rename_binders(receipt, by_depth):
    """Rename only the witness, following lexical shadowing including data fields."""
    source = fmt_sexp(receipt)
    stem = "v"
    while any(re.fullmatch(stem + r"\d+\.?", x) for x in TOKEN_RE.findall(source)):
        stem += "_"
    serial = 0

    def visit(term, names):
        nonlocal serial
        if not isinstance(term, list):
            return next((new for old, new in reversed(names) if term == old), term)
        if len(term) == 2 and isinstance(term[0], str) and term[0].endswith("."):
            serial += 1
            new = stem + str(len(names) if by_depth else serial)
            return [new + ".", visit(term[1], names + [(term[0][:-1], new)])]
        return [visit(x, names) for x in term]

    tree = copy.deepcopy(receipt)
    tree[2][1] = visit(tree[2][1], [])
    return tree


def scopes(receipt, layout):
    """Use the declared proof ports to distinguish premises from data."""
    check(receipt[0] == "ByProof", "expected a named proof")
    nodes, locals_ = [], []

    def visit(term, env, pos):
        nodes.append((pos, env))
        if not isinstance(term, list):
            check(any(key == term and sort == "Hyp" for key, sort, _ in env),
                  ("loose local proof", term))
            locals_.append((pos, env, term))
            return
        op, *fields = term
        skip, premises = layout[op]
        check(len(fields) == skip + len(premises), ("bad proof arity", op))
        for i, telescope in enumerate(premises, skip + 1):
            body, ctx, path = term[i], env, pos + (i,)
            for domain in telescope:
                check(isinstance(body, list) and len(body) == 2 and body[0].endswith("."),
                      ("missing binder", op, path))
                ctx += ((body[0][:-1], domain, path),)
                body, path = body[1], path + (1,)
            visit(body, ctx, path)
    visit(receipt[2][1], (), (2, 1))
    return nodes, locals_


def at(term, path):
    for i in path:
        term = term[i]
    return term


def replaced(term, path, value):
    out = copy.deepcopy(term)
    at(out, path[:-1])[path[-1]] = value
    return out


def value(binary, folder, name, term):
    source = f"!(import! &self theory)\n!{term}\n"
    row = run_relay(binary, folder, name, source)
    return parse_sexp(row[1:-1])


def packed(binary, folder, name, term):
    result = value(binary, folder, name, f"(theory:store-proof Shared (quote {fmt_sexp(term)}))")
    check(result[0] == "QDag", (name, "packing failed"))
    return result


def proof_layout(binary, folder, page):
    shape = value(binary, folder, "layout_" + page, f"(theory:proof-layout {page})")
    check(shape[0] == "ProofLayout", shape[:2])
    return {op: (len(data), children) for op, data, children in shape[2]}


def run_relay(binary, workdir, name, source, timeout=180):
    prog = workdir / f"{name}.metta"
    prog.write_text(source)
    p = subprocess.run(
        [str(binary), "--quiet", "--lang", "relay", str(prog)],
        cwd=ROOT, text=True, capture_output=True, timeout=timeout,
    )
    check(p.returncode == 0 and not p.stderr,
          f"{name} failed (rc={p.returncode}): {p.stderr[:300]} | {p.stdout[:300]}")
    lines = [ln for ln in p.stdout.splitlines() if ln.strip()]
    check(bool(lines), f"{name} produced no output")
    return lines[-1]


def measure_perf(binary, workdir, name, source, expected_tail, timeout=180):
    prog = workdir / f"{name}.metta"
    prog.write_text(source)
    cmd = [
        "perf", "stat", "-x,", "-e", "instructions:u", "--",
        "/usr/bin/time", "-f", "%M,RSS,",
        str(binary), "--quiet", "--lang", "relay", str(prog),
    ]
    t0 = perf_counter()
    p = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, timeout=timeout)
    secs = perf_counter() - t0
    check(p.returncode == 0, f"{name} perf failed (rc={p.returncode}): {p.stderr[:300]}")
    lines = [ln for ln in p.stdout.splitlines() if ln.strip()]
    actual_tail = lines[-1] if lines else ""
    check(actual_tail == expected_tail,
          f"{name} returned {actual_tail!r}, expected {expected_tail!r}")
    ins_rows, rss_rows, extra = [], [], []
    for ln in p.stderr.splitlines():
        if ",instructions:u," in ln:
            ins_rows.append(int(ln.split(",")[0]))
        elif ",RSS," in ln:
            rss_rows.append(int(ln.split(",")[0]))
        elif ln.strip():
            extra.append(ln)
    check(not extra, f"unexpected stderr in {name}: {extra[:3]}")
    check(len(ins_rows) == 1 and len(rss_rows) == 1, f"failed to parse perf/time: {p.stderr[:240]}")
    return ins_rows[0], rss_rows[0], secs


def measure_memcheck(binary, workdir, name, source, expected_tail, timeout=300):
    prog = workdir / f"mc_{name}.metta"
    prog.write_text(source)
    cmd = [
        "valgrind", "--tool=memcheck", "--leak-check=no", "--undef-value-errors=no",
        str(binary), "--quiet", "--lang", "relay", str(prog),
    ]
    p = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, timeout=timeout)
    check(p.returncode == 0, f"{name} memcheck failed (rc={p.returncode}): {p.stderr[:300]}")
    lines = [ln for ln in p.stdout.splitlines() if ln.strip()]
    check(bool(lines) and lines[-1] == expected_tail,
          f"memcheck {name} returned {lines[-1] if lines else ''!r}, expected {expected_tail!r}")
    m = re.search(
        r"total heap usage:\s*([\d,]+)\s*allocs,\s*([\d,]+)\s*frees,\s*([\d,]+)\s*bytes allocated",
        p.stderr,
    )
    check(m is not None, f"could not parse memcheck heap usage: {p.stderr[:300]}")
    return int(m.group(1).replace(",", "")), int(m.group(3).replace(",", ""))


def measure_massif(binary, workdir, name, source, expected_tail, timeout=300):
    prog = workdir / f"ms_{name}.metta"
    prog.write_text(source)
    mf = workdir / f"{name}.massif"
    cmd = [
        "valgrind", "--tool=massif", "--detailed-freq=2", "--max-snapshots=200",
        f"--massif-out-file={mf}",
        str(binary), "--quiet", "--lang", "relay", str(prog),
    ]
    p = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, timeout=timeout)
    check(p.returncode == 0, f"{name} massif failed (rc={p.returncode}): {p.stderr[:300]}")
    lines = [ln for ln in p.stdout.splitlines() if ln.strip()]
    check(bool(lines) and lines[-1] == expected_tail,
          f"massif {name} returned {lines[-1] if lines else ''!r}, expected {expected_tail!r}")
    raw = mf.read_text()
    parts = re.split(r"(?m)^#-----------\nsnapshot=(\d+)\n#-----------\n", raw)
    for idx in range(1, len(parts), 2):
        body = parts[idx + 1]
        if "\nheap_tree=peak\n" in body:
            def field_int(key):
                m = re.search(rf"(?m)^{key}=(\d+)$", body)
                check(m is not None, f"missing {key} in Massif peak")
                return int(m.group(1))
            useful = field_int("mem_heap_B")
            extra = field_int("mem_heap_extra_B")
            stacks = field_int("mem_stacks_B")
            return useful + extra + stacks, useful
    check(False, f"no heap_tree=peak snapshot in {name}")


def build_replay_script(spec, pkt_ast, proof_ast):
    kind = spec["kind"]
    if kind in ("course", "courses"):
        pkt = [
            pkt_ast[0], pkt_ast[1], pkt_ast[2],
            [pkt_ast[3][0], pkt_ast[3][1], pkt_ast[3][2], proof_ast],
        ]
        pkt_s = fmt_sexp(pkt)
        if kind == "course":
            src = (
                spec["source"]
                + "\n!(import! &self interface)\n"
                + f"!(let* (($pkt (quote {pkt_s})) "
                + f"($rep (interface:replay-course &m &head {spec['arg']} $pkt 2000000))) "
                + "(Replay (== $pkt $rep) (car-atom $rep)))\n"
            )
        else:
            src = (
                spec["source"]
                + "\n!(import! &self interface)\n"
                + f"!(let* (($pkt (quote {pkt_s})) "
                + f"((Readings $rep $st) (interface:replay-courses &m {spec['arg']} $pkt 2000000))) "
                + "(Replay (== $pkt $rep) (car-atom $rep)))\n"
            )
        return src, "[(Replay True Reviewed)]"
    claim_s = fmt_sexp(pkt_ast[2])
    pf_s = fmt_sexp(proof_ast)
    src = (
        "!(import! &self theory)\n"
        + f"!(theory:replay ExplicitPaths (quote {claim_s}) (quote {pf_s}) 200000)\n"
    )
    return src, "[(Checked ExplicitPaths)]"


def build_raw_replay_verdict_script(spec, pkt_ast, proof_ast, override_arg=None):
    """Return a script that prints the raw ordinary replay verdict for negative controls."""
    arg = override_arg or spec["arg"]
    if spec["kind"] == "course":
        pkt = [
            pkt_ast[0], pkt_ast[1], pkt_ast[2],
            [pkt_ast[3][0], pkt_ast[3][1], pkt_ast[3][2], proof_ast],
        ]
        src = (
            spec["source"]
            + "\n!(import! &self interface)\n"
            + f"!(let $pkt (quote {fmt_sexp(pkt)}) "
            + f"(interface:replay-course &m &head {arg} $pkt 2000000))\n"
        )
        return src
    claim_s = fmt_sexp(pkt_ast[2])
    return (
        "!(import! &self theory)\n"
        + f"!(theory:replay ExplicitPaths (quote {claim_s}) (quote {fmt_sexp(proof_ast)}) 200000)\n"
    )


def run_controls(binary, workdir, artifacts):
    """Run scope, table integrity and endpoint attacks on real proofs."""
    results = []

    def challenge(name, artifact, proof, expected="[(Rejected article)]"):
        spec, pkt, *_ = artifacts[artifact]
        src = build_raw_replay_verdict_script(spec, pkt, proof)
        actual = run_relay(binary, workdir, name, src)
        check(actual == expected, (name, actual[:160], expected))
        results.append((name, actual))

    _, _, q, q_nodes, q_uses, q_wire = artifacts["qtree_br2"]
    _, _, t, t_nodes, t_uses, _ = artifacts["ticket_0"]

    # A name available to a sister premise has no authority here.
    for name, key, proof, nodes, uses in (
            ("sister", "qtree_br2", q, q_nodes, q_uses),
            ("foreign", "ticket_0", t, t_nodes, t_uses)):
        position, env, _ = uses[0]
        outside = next(x for _, ctx in nodes for x, ty, path in ctx
                       if ty == "Hyp" and (x, ty, path) not in env)
        challenge(name, key, replaced(proof, position, outside))

    challenge("open_root", "ticket_0", replaced(t, (2, 1), ["extra.", t[2][1]]))
    # Swap two simultaneously visible but distinct local proofs.
    pos, env, used = next(x for x in q_uses if sum(k == "Hyp" for _, k, _ in x[1]) > 1)
    other = next(x for x, k, _ in env if k == "Hyp" and x != used)
    challenge("changed_hypothesis", "qtree_br2", replaced(q, pos, other))
    pos, env, _ = t_uses[0]
    _, _, path = env[-1]
    challenge("dropped_binder", "ticket_0", replaced(t, path, at(t, path)[1]))
    wrong = next(name for name, kind, _ in env if kind == "Var")
    challenge("data_as_proof", "ticket_0", replaced(t, pos, wrong))
    # Renaming the inner binder alone captures a use of the outer one.
    pos, env, outer = next(x for x in q_uses if x[2] != x[1][-1][0])
    challenge("shadow_capture", "qtree_br2", replaced(q, env[-1][2] + (0,), outer + "."))

    # Neither a broken payload nor unreachable trailing data can be used
    # to extend an already closed Q-DAG.
    wire = b64decode(json.loads(q_wire[1]), validate=True)
    for name, payload in (("truncated", wire[:-1]), ("trailing", wire + wire)):
        bad = ["QDag", json.dumps(b64encode(payload).decode("ascii"))]
        challenge(name, "qtree_br2", bad)
    loose = replaced(t, t_uses[0][0], "absent")
    challenge("packed_loose", "ticket_0", packed(binary, workdir, "loose", loose))
    spec, _, *_ = artifacts["qtree_br2"]
    wrong_goal = run_relay(binary, workdir, "other_question",
        QTREE_SOURCE + "\n!(import! &self interface)\n!(interface:course &m &head &args-br0 2000000)\n")
    packet = parse_sexp(wrong_goal[1:-1])
    check(packet[0] == "Reviewed", "expected a second reviewed course")
    source = build_raw_replay_verdict_script(spec, packet, q_wire, "&args-br0")
    result = run_relay(binary, workdir, "different_claim", source)
    check(result == "[(Rejected article)]", result[:160])
    results.append(("different_claim", result))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--verify-only", action="store_true", help="check the receipts without profiling")
    parser.add_argument("--no-alloc", action="store_true",
                        help="skip Valgrind Memcheck/Massif memory attribution")
    parser.add_argument("--json-out", type=Path, default=None,
                        help="optional path to write structured JSON results")
    args = parser.parse_args()
    check(args.repeat >= 1, "--repeat must be positive")
    binary = args.binary.resolve(strict=True)
    has_valgrind = (not args.no_alloc) and bool(shutil.which("valgrind"))

    workloads = [
        {"name": "qtree_br2",      "role": "qtree",   "kind": "course",  "source": QTREE_SOURCE,  "arg": "&args-br2"},
        {"name": "qtree_step",     "role": "qtree",   "kind": "course",  "source": QTREE_SOURCE,  "arg": "&args-step"},
        {"name": "qtree_leaf",     "role": "qtree",   "kind": "course",  "source": QTREE_SOURCE,  "arg": "&args-leaf"},
        {"name": "ticket_0",       "role": "ticket",  "kind": "course",  "source": TICKET_SOURCE, "arg": "&args-t0"},
        {"name": "ticket_courses", "role": "ticket",  "kind": "courses", "source": TICKET_SOURCE, "arg": "&calls"},
        {"name": "tiny_id",        "role": "control", "kind": "course",  "source": TINY_ID_SOURCE,"arg": "&args-id"},
        {"name": "has_id_fn",      "role": "loss",    "kind": "theory",  "source": "",            "arg": "(has (fn x Nat x))"},
        {"name": "comp_id0",       "role": "loss",    "kind": "theory",  "source": "",            "arg": "(computes (App (fn x Nat x) zero))"},
        {"name": "has_zero",       "role": "control", "kind": "theory",  "source": "",            "arg": "(has zero)"},
    ]

    with tempfile.TemporaryDirectory() as tmp:
        workdir = Path(tmp)
        artifacts, readings, size_rows, replay_rows = {}, {}, [], []
        layouts = {name: proof_layout(binary, workdir, name)
                   for name in ("ScopedEquations", "ExplicitPaths")}
        for spec in workloads:
            name = spec["name"]
            if spec["kind"] == "course":
                gen_src = (
                    spec["source"]
                    + "\n!(import! &self interface)\n"
                    + f"!(let $pkt (interface:course &m &head {spec['arg']} 2000000) "
                    + "(source:write metta (quote (Source (Record $pkt)))))\n"
                )
            elif spec["kind"] == "courses":
                gen_src = (
                    spec["source"]
                    + "\n!(import! &self interface)\n"
                    + f"!(let (Readings $pkt $st) (interface:courses &m {spec['arg']} 2000000) "
                    + "(source:write metta (quote (Source (Record $pkt)))))\n"
                )
            else:
                gen_src = (
                    "!(import! &self theory)\n"
                    + f"!(let $res (theory:select-shared ExplicitPaths (quote {spec['arg']}) 200000) "
                    + "(source:write metta (quote (Source (Record $res)))))\n"
                )
            raw_json = run_relay(binary, workdir, f"gen_{name}", gen_src)
            pkt_txt, = json.loads(raw_json)
            pkt_ast = parse_sexp(pkt_txt)
            orig_pf = pkt_ast[3][3] if spec["kind"] in ("course", "courses") else pkt_ast[3]
            check(orig_pf[0] == "QDag", (name, "missing shared receipt"))
            plain = value(binary, workdir, "unpack_" + name,
                          f"(theory:open-proof (quote {fmt_sexp(orig_pf)}))")
            unique = rename_binders(plain, False)
            shared = rename_binders(plain, True)
            page = "ExplicitPaths" if spec["kind"] == "theory" else "ScopedEquations"
            nodes, used = scopes(unique, layouts[page])
            contexts = [scope for _, scope in nodes if scope]
            variants = {
                "named": plain,
                "original": orig_pf,
                "unique": packed(binary, workdir, "unique_" + name, unique),
                "shared": packed(binary, workdir, "shared_" + name, shared),
            }
            artifacts[name] = spec, pkt_ast, unique, nodes, used, orig_pf
            readings[name] = {}
            for key, proof in variants.items():
                source, expected = build_replay_script(spec, pkt_ast, proof)
                got = run_relay(binary, workdir, "gate_" + name + "_" + key, source)
                check(got == expected, (name, key, got[:160], expected))
                readings[name][key] = (source, expected)
            lengths = {k: len(fmt_sexp(v).encode()) for k, v in variants.items()}
            row = dict(name=name, role=spec["role"], occurrences=len(nodes),
                       scoped=len(contexts), distinct_scopes=len(set(contexts)),
                       max_depth=max(map(len, contexts), default=0), local_uses=len(used),
                       bytes=lengths)
            size_rows.append(row)
            print("verified", name, "occurrences", len(nodes), "local uses", len(used), lengths, flush=True)

        controls = run_controls(binary, workdir, artifacts)
        print(f"PASS: {len(workloads)} receipts in four encodings and {len(controls)} negative controls")
        direct_rows = []
        if not args.verify_only:
            for spec, sizes in zip(workloads, size_rows, strict=True):
                name = spec["name"]
                row = {"name": name, "variants": {}}
                for variant, (source, expected) in readings[name].items():
                    samples = [measure_perf(binary, workdir, name + variant, source, expected)
                               for _ in range(args.repeat)]
                    info = {"bytes": sizes["bytes"][variant],
                            "ins": int(median(x[0] for x in samples)),
                            "rss_kib": int(median(x[1] for x in samples)),
                            "secs": median(x[2] for x in samples)}
                    if has_valgrind and name in ("qtree_br2", "ticket_0", "ticket_courses", "has_id_fn") and variant in ("named", "original"):
                        info["allocs"], info["cum_bytes"] = measure_memcheck(
                            binary, workdir, name + variant, source, expected)
                        if name in ("qtree_br2", "ticket_0"):
                            info["massif_peak_bytes"], info["massif_useful_bytes"] = measure_massif(
                                binary, workdir, name + variant, source, expected)
                    row["variants"][variant] = info
                    print(name, variant, info, flush=True)
                replay_rows.append(row)
                if name in ("qtree_br2", "ticket_0"):
                    setup = spec["source"] + "\n!(import! &self interface)\n!(Ok)\n"
                    samples = [measure_perf(binary, workdir, "setup_" + name, setup, "[(Ok)]")
                               for _ in range(args.repeat)]
                    ins = int(median(x[0] for x in samples))
                    rss = int(median(x[1] for x in samples))
                    direct_rows.append({"name": name, "setup_ins": ins, "setup_rss_kib": rss,
                        "net": {v: (r["ins"] - ins, r["rss_kib"] - rss)
                                for v, r in row["variants"].items()}})
    if args.json_out is not None:
        payload = dict(sizes=size_rows, replay=replay_rows, net=direct_rows, controls=controls)
        args.json_out.write_text(json.dumps(payload, indent=2) + "\n")


if __name__ == "__main__":
    main()
