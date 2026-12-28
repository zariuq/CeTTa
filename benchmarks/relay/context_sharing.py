#!/usr/bin/env python3
"""Factor shared contexts in real Relay receipts using existing (contexts ...) syntax.

Independently constructs flat and hierarchical parent-delta (contexts ...) tables
for real QTree, small ticket, and minimal control receipts without editing any C
or library files. Verifies every original and factored article through ordinary
unmodified conclusion-pinned native replay (interface:replay-course,
interface:replay-courses, and theory:replay), plus 10 adversarial cross-scope,
binder, context-table, and conclusion-pinning controls.

Reports original vs zero-only vs flat vs tree article bytes and written assumption
counts, ordinary replay instructions, peak RSS, Valgrind Memcheck cumulative heap
and Massif peak heap (unless --no-alloc), plus explicit small-workload loss cases.
"""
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


def is_uint(tok):
    return isinstance(tok, str) and tok.isascii() and tok.isdigit()


def is_int_lit(tok):
    if not isinstance(tok, str) or not tok.isascii() or not tok:
        return False
    return tok.isdigit() or (tok[0] == "-" and len(tok) > 1 and tok[1:].isdigit())


def _walk_receipt_term(node, term_names, top_level=False):
    """Collect mentioned name IDs from a shared-receipt term entry or inline term."""
    if top_level and is_int_lit(node):
        # Top-level bare integer in (terms ...) is a literal integer (tr_code), not a term ref.
        return frozenset()
    if is_uint(node):
        idx = int(node)
        check(idx in term_names, f"forward or invalid term ref {idx} in shared receipt")
        return term_names[idx]
    if isinstance(node, str) or not node:
        return frozenset()
    head = node[0]
    if head == "integer":
        return frozenset()
    if head == "bound":
        return _walk_receipt_term(node[2], term_names) if len(node) == 3 else frozenset()
    if head == "name" and len(node) in (2, 3) and is_uint(node[1]):
        out = {int(node[1])}
        if len(node) == 3:
            out |= _walk_receipt_term(node[2], term_names)
        return frozenset(out)
    if head == "app":
        out = set()
        for child in node[2:]:
            out |= _walk_receipt_term(child, term_names)
        return frozenset(out)
    out = set()
    for child in node[1:]:
        out |= _walk_receipt_term(child, term_names)
    return frozenset(out)


def _walk_object_names(node):
    """Collect @N object-syntax names from a (given ...) assumption (integers are literals)."""
    if isinstance(node, str):
        if node.startswith("@") and is_uint(node[1:]):
            return frozenset({int(node[1:])})
        return frozenset()
    if not isinstance(node, list):
        return frozenset()
    out = set()
    for child in node:
        out |= _walk_object_names(child)
    return frozenset(out)


def compute_term_names(terms_ast):
    """Return {term_idx: frozenset(name_ids)} over a 1-indexed (terms ...) table."""
    check(isinstance(terms_ast, list) and terms_ast and terms_ast[0] == "terms",
          "expected (terms ...) table in shared derivation")
    names_by_idx = {}
    for idx, entry in enumerate(terms_ast[1:], 1):
        names_by_idx[idx] = _walk_receipt_term(entry, names_by_idx, top_level=True)
    return names_by_idx


def assumption_info(a_ast, term_names):
    """Return (bound_name_or_None, mentioned_names_frozenset) for a context assumption."""
    if isinstance(a_ast, list) and len(a_ast) == 3 and a_ast[0] == "binding":
        bns = _walk_receipt_term(a_ast[1], term_names)
        check(len(bns) == 1, f"expected single bound name in {fmt_sexp(a_ast)}, got {bns}")
        bn = next(iter(bns))
        return bn, bns | _walk_receipt_term(a_ast[2], term_names)
    if isinstance(a_ast, list) and a_ast and a_ast[0] == "given":
        return None, _walk_object_names(a_ast[1:])
    if isinstance(a_ast, list) and a_ast and a_ast[0] == "hypothesis" and len(a_ast) in (4, 5, 6):
        has_own_ctx = (
            len(a_ast) >= 5
            and isinstance(a_ast[-1], list)
            and bool(a_ast[-1])
            and a_ast[-1][0] == "context"
        )
        term_end = len(a_ast) - 1 if has_own_ctx else len(a_ast)
        out = set()
        for child in a_ast[3:term_end]:
            out |= _walk_receipt_term(child, term_names)
        if has_own_ctx:
            for sub in a_ast[-1][1:]:
                out |= assumption_info(sub, term_names)[1]
        return None, frozenset(out)
    return None, _walk_receipt_term(a_ast, term_names)


def factor_derivation(ast, mode="tree"):
    """Factor inline step contexts of a shared derivation using (contexts ...).

    Modes:
      - "zero_only": replace empty (context) with 0, keep non-empty contexts inline.
      - "flat":      deduplicate non-empty contexts with outer = 0.
      - "tree":      hierarchical (context outer delta...) choosing the deepest
                     valid strict-subset ancestor satisfying the binder-before-use
                     law (!mentions(outer, bound_name)), remapping 1-based
                     (assumption ... POS) indices to exact flattened positions.
    """
    check(mode in ("zero_only", "flat", "tree"), f"unknown factoring mode: {mode}")
    check(isinstance(ast, list) and len(ast) >= 3 and ast[0] == "derivation",
          "expected (derivation (terms ...) step ...)")
    terms = ast[1]
    check(isinstance(terms, list) and terms and terms[0] == "terms",
          "expected shared derivation starting with (terms ...)")
    check(not (isinstance(ast[2], list) and ast[2] and ast[2][0] == "contexts"),
          "derivation already has a (contexts ...) table")

    steps = ast[2:]
    if mode == "zero_only":
        new_steps = []
        orig_assumps = 0
        for st in steps:
            check(isinstance(st, list) and len(st) >= 2 and isinstance(st[1], list)
                  and st[1] and st[1][0] == "sequent" and len(st[1]) in (4, 5),
                  f"unexpected step sequent shape: {fmt_sexp(st)[:120]}")
            ctx_ast = st[1][-1]
            check(isinstance(ctx_ast, list) and ctx_ast and ctx_ast[0] == "context",
                  f"expected inline (context ...) in step: {fmt_sexp(st)[:120]}")
            if len(ctx_ast) == 1:
                new_steps.append([st[0], [*copy.deepcopy(st[1][:-1]), "0"], *copy.deepcopy(st[2:])])
            else:
                orig_assumps += len(ctx_ast) - 1
                new_steps.append(copy.deepcopy(st))
        return ["derivation", copy.deepcopy(terms), *new_steps], {
            "mode": mode,
            "steps": len(steps),
            "ctx_entries": 0,
            "written_assumps": orig_assumps,
            "max_depth": 0,
            "reindexed_assumptions": 0,
        }

    term_names = compute_term_names(terms)
    orig_ctxs = []
    uniq_list = []
    uniq_idx = {}

    for st in steps:
        check(isinstance(st, list) and len(st) >= 2 and isinstance(st[1], list)
              and st[1] and st[1][0] == "sequent" and len(st[1]) in (4, 5),
              f"unexpected step sequent shape: {fmt_sexp(st)[:120]}")
        ctx_ast = st[1][-1]
        check(isinstance(ctx_ast, list) and ctx_ast and ctx_ast[0] == "context",
              f"expected inline (context ...) in step: {fmt_sexp(st)[:120]}")
        items = tuple(fmt_sexp(a) for a in ctx_ast[1:])
        orig_ctxs.append(items)
        if items:
            can_set = (mode == "tree" and len(items) == len(set(items)))
            key = frozenset(items) if can_set else items
            if key not in uniq_idx:
                uniq_idx[key] = len(uniq_list)
                uniq_list.append((key, items, ctx_ast[1:]))

    if not uniq_list:
        new_steps = [[st[0], [*st[1][:-1], "0"], *copy.deepcopy(st[2:])] for st in steps]
        return ["derivation", copy.deepcopy(terms), *new_steps], {
            "mode": mode,
            "steps": len(steps),
            "ctx_entries": 0,
            "written_assumps": 0,
            "max_depth": 0,
            "reindexed_assumptions": 0,
        }

    # Ascending size order guarantees every strict subset has a strictly smaller index.
    order = sorted(range(len(uniq_list)), key=lambda i: (len(uniq_list[i][1]), i))
    key_to_cid = {}
    table_entries = []
    flat_lists = {0: []}
    mentioned_sets = {0: frozenset()}
    depths = {0: 0}
    written_assumps = 0

    for cid, old_i in enumerate(order, 1):
        key, items, raw_asts = uniq_list[old_i]
        key_to_cid[key] = cid
        item_ast_map = {fmt_sexp(a): copy.deepcopy(a) for a in raw_asts}
        item_infos = {s: assumption_info(item_ast_map[s], term_names) for s in items}
        item_set = frozenset(items)

        best_parent = 0
        best_len = 0
        if mode == "tree" and isinstance(key, frozenset):
            for cand in range(1, cid):
                cand_list = flat_lists[cand]
                cand_set = frozenset(cand_list)
                # Never inherit from a duplicate-assumption parent into a distinct child.
                if len(cand_list) != len(cand_set):
                    continue
                if cand_set < item_set and len(cand_set) > best_len:
                    delta = [s for s in items if s not in cand_set]
                    # Enforce receipt_context_entry binder-before-use and distinctness:
                    # no name bound in delta may be mentioned anywhere in cand.
                    if all(
                        item_infos[s][0] is None or item_infos[s][0] not in mentioned_sets[cand]
                        for s in delta
                    ):
                        best_parent = cand
                        best_len = len(cand_set)

        if best_parent:
            parent_set = frozenset(flat_lists[best_parent])
            delta_strs = [s for s in items if s not in parent_set]
            delta_asts = [item_ast_map[s] for s in delta_strs]
        else:
            delta_strs = list(items)
            delta_asts = [copy.deepcopy(a) for a in raw_asts]

        check(len(delta_asts) >= 1, f"empty context delta for entry {cid}")
        written_assumps += len(delta_asts)
        table_entries.append(["context", str(best_parent), *delta_asts])
        flat_lists[cid] = flat_lists[best_parent] + delta_strs
        depths[cid] = depths[best_parent] + 1
        mset = set(mentioned_sets[best_parent])
        for s in delta_strs:
            mset |= item_infos[s][1]
        mentioned_sets[cid] = frozenset(mset)

    # Verify exact reconstructed context equivalence and remap (assumption ... POS).
    new_steps = []
    reindexed = 0
    cited = set()
    for st, items in zip(steps, orig_ctxs):
        if not items:
            st2 = [st[0], [*copy.deepcopy(st[1][:-1]), "0"], *copy.deepcopy(st[2:])]
        else:
            can_set = (mode == "tree" and len(items) == len(set(items)))
            key = frozenset(items) if can_set else items
            cid = key_to_cid[key]
            cited.add(cid)
            check(set(flat_lists[cid]) == set(items) and len(flat_lists[cid]) == len(items),
                  f"reconstructed context mismatch at entry {cid}")
            st2 = [st[0], [*copy.deepcopy(st[1][:-1]), str(cid)], *copy.deepcopy(st[2:])]
            if st[0] == "assumption":
                old_pos = int(st[2])
                check(1 <= old_pos <= len(items), f"assumption index {old_pos} out of range")
                target = items[old_pos - 1]
                if old_pos <= len(flat_lists[cid]) and flat_lists[cid][old_pos - 1] == target:
                    new_pos = old_pos
                else:
                    new_pos = flat_lists[cid].index(target) + 1
                check(flat_lists[cid][new_pos - 1] == target, "assumption remap mismatch")
                if new_pos != old_pos:
                    reindexed += 1
                st2[2] = str(new_pos)
            elif (st[0] == "inference" and len(st2) >= 3 and isinstance(st2[2], list)
                  and len(st2[2]) >= 2 and st2[2][0] == "hypothesis" and is_uint(st2[2][1])):
                old_pos = int(st2[2][1])
                check(1 <= old_pos <= len(items), f"hypothesis index {old_pos} out of range")
                target = items[old_pos - 1]
                if old_pos <= len(flat_lists[cid]) and flat_lists[cid][old_pos - 1] == target:
                    new_pos = old_pos
                else:
                    new_pos = flat_lists[cid].index(target) + 1
                check(flat_lists[cid][new_pos - 1] == target, "hypothesis remap mismatch")
                if new_pos != old_pos:
                    reindexed += 1
                st2[2][1] = str(new_pos)
        new_steps.append(st2)

    check(cited == set(range(1, len(table_entries) + 1)),
          "every generated (contexts ...) entry must be cited by at least one step")
    out_ast = ["derivation", copy.deepcopy(terms), ["contexts", *table_entries], *new_steps]
    return out_ast, {
        "mode": mode,
        "steps": len(steps),
        "ctx_entries": len(table_entries),
        "written_assumps": written_assumps,
        "max_depth": max(depths.values(), default=0),
        "reindexed_assumptions": reindexed,
    }


def orig_context_stats(ast):
    steps = ast[2:]
    ne = [tuple(fmt_sexp(a) for a in st[1][-1][1:]) for st in steps if len(st[1][-1]) > 1]
    n_assump_steps = sum(1 for st in steps if st[0] == "assumption")
    return {
        "steps": len(steps),
        "empty_steps": len(steps) - len(ne),
        "non_empty_steps": len(ne),
        "unique_non_empty": len(set(ne)),
        "orig_assumps": sum(len(x) for x in ne),
        "assumption_steps": n_assump_steps,
    }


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
    """Execute 10 wrong cross-scope, binder, context-table and conclusion controls."""
    results = []
    q_spec, q_pkt, q_orig, q_tree = artifacts["qtree_br2"]
    t_spec, t_pkt, t_orig, t_tree = artifacts["ticket_0"]

    def verify_control(cid, spec, pkt_ast, bad_proof, expected_verdict, detail, override_arg=None):
        src = build_raw_replay_verdict_script(spec, pkt_ast, bad_proof, override_arg=override_arg)
        out = run_relay(binary, workdir, f"ctrl_{cid}", src)
        check(out == expected_verdict, f"control {cid} got {out!r}, expected {expected_verdict!r}")
        results.append((cid, "PASS", out, detail))

    # X1: Wrong sister scope on real QTree factored proof (swap a step's ctx to a non-ancestor sister).
    bad_x1 = copy.deepcopy(q_tree)
    q_ctxs = bad_x1[2][1:]
    # Find two entries with the same parent (distinct sister contexts) where the first is cited >= 2 times
    # (so swapping one step tests semantic cross-scope rejection rather than unused-entry refusal).
    ctx_counts = {}
    for st in bad_x1[3:]:
        c = st[1][-1]
        ctx_counts[c] = ctx_counts.get(c, 0) + 1
    sister_pair = None
    for i, ci in enumerate(q_ctxs, 1):
        if ctx_counts.get(str(i), 0) < 2:
            continue
        for j, cj in enumerate(q_ctxs, 1):
            if i != j and ci[1] == cj[1]:
                sister_pair = (str(i), str(j))
                break
        if sister_pair:
            break
    check(sister_pair is not None, "could not find sister contexts in qtree_br2")
    swapped = False
    for st in bad_x1[3:]:
        if st[1][-1] == sister_pair[0]:
            st[1][-1] = sister_pair[1]
            swapped = True
            break
    check(swapped, "could not locate step citing sister context in qtree_br2")
    verify_control(
        "X1_qtree_sister_scope", q_spec, q_pkt, bad_x1, "[(Rejected article)]",
        f"swapped qtree_br2 step from ctx {sister_pair[0]} to sister ctx {sister_pair[1]}",
    )

    # X2: Wrong cross-scope on real ticket_0 factored proof (swap ctx 2 step to ctx 1, wrong bound name & hyp).
    bad_x2 = copy.deepcopy(t_tree)
    swapped = False
    for st in bad_x2[3:]:
        if st[0] == "inference" and st[1][-1] == "2":
            st[1][-1] = "1"
            swapped = True
            break
    check(swapped, "could not find ticket_0 step with ctx 2")
    verify_control(
        "X2_ticket_cross_scope", t_spec, t_pkt, bad_x2, "[(Rejected article)]",
        "reassigned ticket_0 step from ctx 2 (name 0) to unrelated ctx 1 (name 1)",
    )

    # X3: Non-empty context attached to the closed root step of ticket_0.
    bad_x3 = copy.deepcopy(t_tree)
    check(bad_x3[-1][1][-1] == "0", "expected root step of ticket_0 to have ctx 0")
    bad_x3[-1][1][-1] = "1"
    verify_control(
        "X3_nonempty_root_ctx", t_spec, t_pkt, bad_x3, "[(Rejected article)]",
        "changed closed root step context of ticket_0 from 0 to non-empty ctx 1",
    )

    # X4: Stale un-remapped (assumption ... POS) after hierarchical reordering in qtree_br2.
    bad_x4 = copy.deepcopy(q_tree)
    orig_steps = q_orig[2:]
    reverted = 0
    for st_o, st_f in zip(orig_steps, bad_x4[3:]):
        if st_o[0] == "assumption" and st_f[0] == "assumption" and st_o[2] != st_f[2]:
            st_f[2] = st_o[2]
            reverted += 1
    check(reverted > 0, "expected at least one reindexed assumption step in qtree_br2")
    verify_control(
        "X4_unremapped_assump_pos", q_spec, q_pkt, bad_x4, "[(Rejected article)]",
        f"reverted {reverted} hierarchically reordered (assumption ... pos) indices to inline positions",
    )

    # B1: Missing binder in ticket_0 ctx 1 (drop (binding ...) while keeping hypothesis using that name).
    bad_b1 = copy.deepcopy(t_tree)
    c1 = bad_b1[2][1]
    bindings = [a for a in c1[2:] if isinstance(a, list) and a and a[0] == "binding"]
    hyps = [a for a in c1[2:] if not (isinstance(a, list) and a and a[0] == "binding")]
    check(bool(bindings) and bool(hyps), f"unexpected ticket_0 ctx 1 shape: {fmt_sexp(c1)}")
    bad_b1[2][1] = ["context", c1[1], *hyps]
    verify_control(
        "B1_drop_binding", t_spec, t_pkt, bad_b1, "[(Rejected article)]",
        "dropped (binding ...) from ticket_0 ctx 1 while leaving hypothesis mentioning that name",
    )

    # B2: Binder placed inside a child context after an outer context already mentions that name.
    bad_b2 = copy.deepcopy(t_tree)
    old_entries = bad_b2[2][1:]
    c1 = old_entries[0]
    c1_hyps = [a for a in c1[2:] if not (isinstance(a, list) and a and a[0] == "binding")]
    c1_binds = [a for a in c1[2:] if isinstance(a, list) and a and a[0] == "binding"]
    # Entry 1: outer mentions name via hypothesis; Entry 2: child binds that already-mentioned name.
    new_entries = [["context", "0", *c1_hyps], ["context", "1", *c1_binds]]
    for entry in old_entries[1:]:
        outer_id = int(entry[1])
        new_outer = str(outer_id + 1 if outer_id >= 1 else 0)
        new_entries.append(["context", new_outer, *entry[2:]])
    bad_b2[2] = ["contexts", *new_entries]
    for st in bad_b2[3:]:
        cid = int(st[1][-1])
        if cid >= 1:
            st[1][-1] = str(cid + 1)
    verify_control(
        "B2_bind_after_use", t_spec, t_pkt, bad_b2, "[(Outside response)]",
        "split ticket_0 ctx 1 so outer ctx mentions name before child ctx binds it (violates !tc_context_mentions)",
    )

    # B3: Rebinding an already-bound outer name inside child context entry in ticket_0.
    bad_b3 = copy.deepcopy(t_tree)
    child_idx = None
    for idx, entry in enumerate(bad_b3[2][1:], 1):
        if entry[1] == "1":
            child_idx = idx
            break
    check(child_idx is not None, "expected a child context extending ctx 1 in ticket_0")
    outer_bind = [a for a in bad_b3[2][1][2:] if isinstance(a, list) and a and a[0] == "binding"][0]
    bad_b3[2][child_idx].append(copy.deepcopy(outer_bind))
    verify_control(
        "B3_rebind_outer_name", t_spec, t_pkt, bad_b3, "[(Outside response)]",
        f"rebound outer ctx 1 name inside child ctx {child_idx} (violates distinctness & !tc_context_mentions)",
    )

    # B4: Forward reference in (contexts ...) table (swap ctx 1 and its child AND remap all step/outer refs
    # so the forward reference in (contexts ...) is strictly the only defect).
    bad_b4 = copy.deepcopy(t_tree)
    swap_map = {"1": str(child_idx), str(child_idx): "1"}
    bad_b4[2][1], bad_b4[2][child_idx] = bad_b4[2][child_idx], bad_b4[2][1]
    for entry in bad_b4[2][1:]:
        if entry[1] in swap_map:
            entry[1] = swap_map[entry[1]]
    for st in bad_b4[3:]:
        if st[1][-1] in swap_map:
            st[1][-1] = swap_map[st[1][-1]]
    check(bad_b4[2][1][1] == str(child_idx), "expected entry 1 to reference later outer entry")
    verify_control(
        "B4_forward_ctx_ref", t_spec, t_pkt, bad_b4, "[(Outside response)]",
        f"swapped ticket_0 ctx 1 <-> ctx {child_idx} (with step refs remapped) so entry 1 references later outer {child_idx}",
    )

    # B5: Unused entry in (contexts ...) table (append an extra valid context cited by no step).
    bad_b5 = copy.deepcopy(t_tree)
    bad_b5[2].append(copy.deepcopy(bad_b5[2][1]))
    verify_control(
        "B5_unused_ctx_entry", t_spec, t_pkt, bad_b5, "[(Outside response)]",
        "appended an unreferenced entry to ticket_0 (contexts ...) table (refused by used-entry check)",
    )

    # B6: Wrong conclusion pinning on valid factored qtree_br2 proof (splice into args-br0 header).
    br0_gen = (
        QTREE_SOURCE
        + "\n!(import! &self interface)\n"
        + "!(let $pkt (interface:course &m &head &args-br0 2000000) "
        + "(source:write metta (quote (Source (Record $pkt)))))\n"
    )
    br0_txt, = json.loads(run_relay(binary, workdir, "gen_br0_ctrl", br0_gen))
    br0_pkt = parse_sexp(br0_txt)
    verify_control(
        "B6_wrong_conclusion_pin", q_spec, br0_pkt, copy.deepcopy(q_tree), "[(Rejected article)]",
        "spliced valid factored qtree_br2 proof into args-br0 packet (pinned native replay rejects article)",
        override_arg="&args-br0",
    )

    # Regression unit checks for edge-case receipt factoring invariants.
    # 1) Duplicate-assumption context must not become parent of a distinct superset;
    #    duplicate assumption index 2 stays 2 in flat mode without spurious reindexing.
    dup_ast = parse_sexp(
        '(derivation (terms "z" (app "arguments" 1)) '
        '(assumption (sequent 0 2 2 (context (hypothesis 0 0 2 2) (hypothesis 0 0 2 2))) 2) '
        '(inference (sequent 0 2 2 (context (hypothesis 0 0 2 2) (hypothesis 1 1 2 2))) 0))'
    )
    dup_tree, _ = factor_derivation(dup_ast, "tree")
    check(dup_tree[2][1][1] == "0" and dup_tree[2][2][1] == "0",
          f"duplicate-assumption context must not parent distinct superset: {fmt_sexp(dup_tree[2])}")
    dup_flat, dup_flat_meta = factor_derivation(dup_ast, "flat")
    check(dup_flat[3][2] == "2" and dup_flat_meta["reindexed_assumptions"] == 0,
          f"duplicate assumption pos 2 should stay 2 in flat mode: {fmt_sexp(dup_flat[3])}")

    # 2) (given ...) object-syntax @0 must block binding name 0 in child, and bare int literals must not crash.
    given_ast = parse_sexp(
        '(derivation (terms (name 0) "T" (app "arguments" 1)) '
        '(inference (sequent 0 3 (context (given (F @0 0)))) 0) '
        '(inference (sequent 0 3 (context (given (F @0 0)) (binding 1 2))) 0))'
    )
    given_tree, _ = factor_derivation(given_ast, "tree")
    check(given_tree[2][2][1] == "0",
          f"(given (F @0 0)) must block child binding name 0: {fmt_sexp(given_tree[2])}")

    # 3) Top-level bare integer literals in (terms ...) and (integer 0) must be treated as literals, not refs.
    int_ast = parse_sexp(
        '(derivation (terms 0 (name 0) 1 (app "arguments" (integer 0)) (app "arguments" 1)) '
        '(inference (sequent 0 4 5 (context)) 0))'
    )
    tn = compute_term_names(int_ast[1])
    check(tn[1] == frozenset() and tn[2] == frozenset({0}) and tn[3] == frozenset() and tn[4] == frozenset(),
          f"integer literal leaked into compute_term_names: {tn}")
    int_tree, _ = factor_derivation(int_ast, "tree")
    check(int_tree[2][1][-1] == "0", "expected empty context 0 for literal-int derivation")

    results.append((
        "R1_edge_receipt_invariants", "PASS", "[OK]",
        "verified duplicate-parent guard, (given @0 0) binder-before-use + int literal, and (terms 0 ...)/(integer 0)",
    ))

    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--repeat", type=int, default=3)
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
        artifacts = {}
        size_rows = []
        replay_rows = []

        # Step 1: Generate real articles, factor them (zero_only / flat / tree),
        # and verify ordinary conclusion-pinned native replay on EVERY variant.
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
            stats = orig_context_stats(orig_pf)

            zero_pf, zero_meta = factor_derivation(orig_pf, "zero_only")
            flat_pf, flat_meta = factor_derivation(orig_pf, "flat")
            t_tree0 = perf_counter()
            tree_pf, tree_meta = factor_derivation(orig_pf, "tree")
            tree_factor_ms = (perf_counter() - t_tree0) * 1000.0

            orig_bytes = len(fmt_sexp(orig_pf).encode())
            zero_bytes = len(fmt_sexp(zero_pf).encode())
            flat_bytes = len(fmt_sexp(flat_pf).encode())
            tree_bytes = len(fmt_sexp(tree_pf).encode())

            # Mandatory ordinary conclusion-pinned native replay gate on orig, zero_only, flat, and tree.
            for variant_name, pf in (("orig", orig_pf), ("zero_only", zero_pf), ("flat", flat_pf), ("tree", tree_pf)):
                r_src, r_exp = build_replay_script(spec, pkt_ast, pf)
                out = run_relay(binary, workdir, f"gate_{name}_{variant_name}", r_src)
                check(out == r_exp, f"replay gate failed for {name}/{variant_name}: {out!r} != {r_exp!r}")

            artifacts[name] = (spec, pkt_ast, orig_pf, tree_pf)
            size_rows.append({
                "name": name,
                "role": spec["role"],
                "steps": stats["steps"],
                "empty_steps": stats["empty_steps"],
                "ne_steps": stats["non_empty_steps"],
                "uniq_ne": stats["unique_non_empty"],
                "assump_steps": stats["assumption_steps"],
                "reindexed": tree_meta["reindexed_assumptions"],
                "orig_assumps": stats["orig_assumps"],
                "flat_assumps": flat_meta["written_assumps"],
                "tree_assumps": tree_meta["written_assumps"],
                "tree_depth": tree_meta["max_depth"],
                "orig_bytes": orig_bytes,
                "zero_bytes": zero_bytes,
                "flat_bytes": flat_bytes,
                "tree_bytes": tree_bytes,
                "table_delta_vs_zero": tree_bytes - zero_bytes,
                "factor_ms": tree_factor_ms,
            })

            # Step 2: Measure ordinary unmodified conclusion-pinned replay (alternating order).
            variants_to_time = ("orig", "flat", "tree") if name in ("qtree_br2", "ticket_0") else ("orig", "tree")
            pfs = {"orig": orig_pf, "flat": flat_pf, "tree": tree_pf}
            scripts = {v: build_replay_script(spec, pkt_ast, pfs[v]) for v in variants_to_time}
            samples = {v: [] for v in variants_to_time}
            for rep in range(args.repeat):
                order = tuple(reversed(variants_to_time)) if rep % 2 else variants_to_time
                for v in order:
                    s_src, s_exp = scripts[v]
                    ins, rss, secs = measure_perf(binary, workdir, f"perf_{name}_{v}", s_src, s_exp)
                    samples[v].append((ins, rss, secs))

            row = {"name": name, "role": spec["role"], "variants": {}}
            for v in variants_to_time:
                v_info = {
                    "bytes": len(fmt_sexp(pfs[v]).encode()),
                    "ins": int(median(x[0] for x in samples[v])),
                    "rss_kib": int(median(x[1] for x in samples[v])),
                    "secs": median(x[2] for x in samples[v]),
                }
                if has_valgrind and name in ("qtree_br2", "ticket_0", "ticket_courses", "has_id_fn") and v in ("orig", "tree"):
                    s_src, s_exp = scripts[v]
                    allocs, cum = measure_memcheck(binary, workdir, f"{name}_{v}", s_src, s_exp)
                    v_info["allocs"] = allocs
                    v_info["cum_bytes"] = cum
                    if name in ("qtree_br2", "ticket_0"):
                        peak_tot, peak_use = measure_massif(binary, workdir, f"{name}_{v}", s_src, s_exp)
                        v_info["massif_peak_bytes"] = peak_tot
                        v_info["massif_useful_bytes"] = peak_use
                row["variants"][v] = v_info
            replay_rows.append(row)

        # Step 3: Measure ordinary interface 1-import setup (median of args.repeat) for net replay attribution.
        direct_rows = []
        for name in ("qtree_br2", "ticket_0"):
            spec, pkt_ast, orig_pf, tree_pf = artifacts[name]
            setup_src = spec["source"] + "\n!(import! &self interface)\n!(Ok)\n"
            setup_samples = [
                measure_perf(binary, workdir, f"setup_{name}", setup_src, "[(Ok)]")
                for _ in range(args.repeat)
            ]
            s_ins = int(median(x[0] for x in setup_samples))
            s_rss = int(median(x[1] for x in setup_samples))
            r_row = next(r for r in replay_rows if r["name"] == name)
            o_ins = r_row["variants"]["orig"]["ins"]
            t_ins = r_row["variants"]["tree"]["ins"]
            o_rss = r_row["variants"]["orig"]["rss_kib"]
            t_rss = r_row["variants"]["tree"]["rss_kib"]
            direct_rows.append({
                "name": name,
                "setup_ins": s_ins,
                "setup_rss_kib": s_rss,
                "orig_net_ins": o_ins - s_ins,
                "tree_net_ins": t_ins - s_ins,
                "orig_net_rss_kib": o_rss - s_rss,
                "tree_net_rss_kib": t_rss - s_rss,
            })

        # Step 4: Execute all 10 adversarial cross-scope, binder, table and conclusion controls.
        controls = run_controls(binary, workdir, artifacts)

    # Print structured tables.
    print("=== 1. ORDINARY CONCLUSION-PINNED NATIVE REPLAY GATE ===")
    print(f"PASS: all {len(workloads)} workloads verified via unmodified native replay (orig, zero_only, flat, tree)")

    print("\n=== 2. WRONG CROSS-SCOPE, BINDER & CONTEXT-TABLE CONTROLS ===")
    for cid, status, verdict, detail in controls:
        print(f"  {cid:26s} {status}  {verdict:22s} {detail}")

    print("\n=== 3. ARTICLE BYTES & WRITTEN CONTEXT ASSUMPTIONS ===")
    print(f"  {'workload':14s} {'role':7s} {'steps':>5s} {'ne':>3s} {'uniq':>4s} {'reidx':>5s} "
          f"{'a_orig':>6s} {'a_flat':>6s} {'a_tree':>6s} {'orig_B':>7s} {'zero_B':>7s} {'flat_B':>7s} {'tree_B':>7s} {'o/tree':>6s} {'t-z_B':>8s}")
    for r in size_rows:
        ratio = r["orig_bytes"] / max(1, r["tree_bytes"])
        print(f"  {r['name']:14s} {r['role']:7s} {r['steps']:5d} {r['ne_steps']:3d} {r['uniq_ne']:4d} {r['reindexed']:5d} "
              f"{r['orig_assumps']:6d} {r['flat_assumps']:6d} {r['tree_assumps']:6d} "
              f"{r['orig_bytes']:7d} {r['zero_bytes']:7d} {r['flat_bytes']:7d} {r['tree_bytes']:7d} "
              f"{ratio:5.2f}x {r['table_delta_vs_zero']:+8d}")

    print(f"\n=== 4. ORDINARY NATIVE REPLAY PERFORMANCE & MEMORY (median of {args.repeat}) ===")
    print(f"  {'workload':14s} {'role':7s} {'orig_M':>7s} {'tree_M':>7s} {'ins_x':>6s} "
          f"{'o_rss':>6s} {'t_rss':>6s} {'o_cum':>7s} {'t_cum':>7s} {'o_peak':>7s} {'t_peak':>7s} {'fac_ms':>6s}")
    size_by_name = {r["name"]: r for r in size_rows}
    for row in replay_rows:
        o = row["variants"]["orig"]
        t = row["variants"]["tree"]
        ins_x = o["ins"] / max(1, t["ins"])
        o_cum = f"{o['cum_bytes']/1e6:7.1f}" if "cum_bytes" in o else "      -"
        t_cum = f"{t['cum_bytes']/1e6:7.1f}" if "cum_bytes" in t else "      -"
        o_pk = f"{o['massif_peak_bytes']/1e6:7.1f}" if "massif_peak_bytes" in o else "      -"
        t_pk = f"{t['massif_peak_bytes']/1e6:7.1f}" if "massif_peak_bytes" in t else "      -"
        print(f"  {row['name']:14s} {row['role']:7s} {o['ins']/1e6:7.1f} {t['ins']/1e6:7.1f} {ins_x:5.2f}x "
              f"{o['rss_kib']/1024:6.1f} {t['rss_kib']/1024:6.1f} {o_cum} {t_cum} {o_pk} {t_pk} "
              f"{size_by_name[row['name']]['factor_ms']:6.2f}")
        if "flat" in row["variants"]:
            fl = row["variants"]["flat"]
            print(f"    flat variant: bytes={fl['bytes']}B, ins={fl['ins']/1e6:.1f}M "
                  f"(orig/flat={o['ins']/max(1, fl['ins']):.2f}x), rss={fl['rss_kib']/1024:.1f}MB")

    print("\n=== 5. NET ABOVE SETUP & LOSS SUMMARY ===")
    for d in direct_rows:
        ni_x = d["orig_net_ins"] / max(1, d["tree_net_ins"])
        nr_x = d["orig_net_rss_kib"] / max(1, d["tree_net_rss_kib"])
        print(f"  {d['name']:10s} net above {d['setup_ins']/1e6:.1f}M setup: "
              f"ins {d['orig_net_ins']/1e6:.1f}M -> {d['tree_net_ins']/1e6:.1f}M ({ni_x:.2f}x), "
              f"rss {d['orig_net_rss_kib']/1024:.1f}MB -> {d['tree_net_rss_kib']/1024:.1f}MB ({nr_x:.2f}x)")
    for loss_name in ("has_id_fn", "comp_id0"):
        sr = size_by_name[loss_name]
        rr = next(r for r in replay_rows if r["name"] == loss_name)
        o_ins, t_ins = rr["variants"]["orig"]["ins"], rr["variants"]["tree"]["ins"]
        print(f"  loss case {loss_name:10s}: single-use non-empty context (ne={sr['ne_steps']}, uniq={sr['uniq_ne']}) "
              f"adds {sr['table_delta_vs_zero']:+d}B vs zero_only ({sr['zero_bytes']}B -> {sr['tree_bytes']}B); "
              f"replay ins {o_ins/1e6:.1f}M -> {t_ins/1e6:.1f}M ({o_ins/max(1, t_ins):.2f}x)")

    if args.json_out is not None:
        payload = {
            "sizes": size_rows,
            "replay": replay_rows,
            "net": direct_rows,
            "controls": controls,
        }
        args.json_out.write_text(json.dumps(payload, indent=2) + "\n")


if __name__ == "__main__":
    main()
