#!/usr/bin/env python3
"""Qualify optional in-process native (library chroma) across dialects, PeTTa restarts, and CPython parity."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import sqlite3
import struct
import subprocess
import tempfile
from pathlib import Path
from typing import Any

from engine_features import languages, prime_built


def mstr(s: str) -> str:
    return json.dumps(s, ensure_ascii=False)


def let_chain(bindings: list[tuple[str, str]], body: str) -> str:
    out = body
    for var, expr in reversed(bindings):
        out = f"(let {var} {expr} {out})"
    return out


def run_cetta(
    binary: Path,
    lang_args: list[str],
    code: str,
    work: Path,
    tag: str,
    strace_out: Path | None = None,
) -> str:
    script = work / f"{tag}.metta"
    script.write_text(code, encoding="utf-8")
    cmd = [str(binary), *lang_args, str(script)]
    if strace_out is not None:
        cmd = [
            "strace",
            "-f",
            "-e",
            "trace=execve,openat,bind,listen,socket",
            "-o",
            str(strace_out),
            *cmd,
        ]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    assert proc.returncode == 0, (tag, lang_args, proc.returncode, proc.stdout, proc.stderr)
    return proc.stdout


def parse_tagged_json_lines(stdout: str, prefix: str = "CHROMA_JSON:") -> dict[str, Any]:
    results: dict[str, Any] = {}
    for raw in stdout.splitlines():
        line = raw.strip()
        if line.startswith('"') and line.endswith('"') and prefix in line:
            try:
                line = json.loads(line)
            except Exception:
                pass
        if line.startswith(prefix):
            rest = line[len(prefix) :]
            tag, payload = rest.split(":", 1)
            results[tag] = json.loads(payload)
    return results


def assert_strace_clean(strace_path: Path, binary: Path) -> dict[str, int]:
    text = strace_path.read_text(encoding="utf-8", errors="replace")
    execs = re.findall(r'execve\("([^"]+)"', text)
    binds = [ln for ln in text.splitlines() if "bind(" in ln]
    listens = [ln for ln in text.splitlines() if "listen(" in ln]
    sockets = [ln for ln in text.splitlines() if "socket(" in ln]
    py_hits = [ln for ln in text.splitlines() if any(tok in ln.lower() for tok in ("python", "chromadb", ".pyc"))]
    assert len(execs) == 1 and Path(execs[0]).name == binary.name, execs
    assert not binds and not listens and not sockets, (binds, listens, sockets)
    assert not py_hits, py_hits[:5]
    return {
        "exec_count": len(execs),
        "bind_syscalls": len(binds),
        "listen_syscalls": len(listens),
        "socket_syscalls": len(sockets),
        "python_references": len(py_hits),
    }


def check_elf(binary: Path) -> dict[str, Any]:
    out = subprocess.run(["readelf", "-d", str(binary)], capture_output=True, text=True, check=True).stdout
    needed = re.findall(r"Shared library: \[([^\]]+)\]", out)
    return {
        "path": str(binary),
        "sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
        "needed_libraries": needed,
        "python_libraries": [x for x in needed if "python" in x.lower()],
        "libstdcpp_libraries": [x for x in needed if "stdc++" in x.lower()],
    }


def f32_bits(x: float) -> bytes:
    return struct.pack("<f", float(x))


def assert_f32_vectors_bit_exact(a: list[list[float]], b: list[list[float]]) -> dict[str, Any]:
    assert len(a) == len(b), (len(a), len(b))
    max_diff = 0.0
    scalars = 0
    for i, (va, vb) in enumerate(zip(a, b)):
        assert len(va) == len(vb), (i, len(va), len(vb))
        for j, (xa, xb) in enumerate(zip(va, vb)):
            assert f32_bits(xa) == f32_bits(xb), (i, j, xa, xb)
            d = abs(float(xa) - float(xb))
            if d > max_diff:
                max_diff = d
            scalars += 1
    return {"vector_count": len(a), "scalar_count": scalars, "f32_bit_exact": True, "max_f64_json_diff": max_diff}


CPYTHON_ORACLE = r"""
import json, shutil, sqlite3, sys
from pathlib import Path
import chromadb

req = json.loads(sys.stdin.read())
action = req["action"]

def clean(v):
    if v is None or isinstance(v, (bool, int, float, str)):
        return v
    if isinstance(v, dict):
        return {str(k): clean(val) for k, val in v.items()}
    if hasattr(v, "tolist"):
        return clean(v.tolist())
    if isinstance(v, (list, tuple)):
        return [clean(x) for x in v]
    return str(v)

def inspect_db(db_dir: Path):
    client = chromadb.PersistentClient(path=str(db_dir))
    col = client.get_collection("memories")
    total = col.count()
    got = col.get(include=["documents", "metadatas", "embeddings"])
    pages5 = []
    for off in range(0, total + 5, 5):
        pages5.append(col.get(limit=5, offset=off, include=[])["ids"])
    q_dup2 = col.query(query_embeddings=[[1.0, 0.0, 0.0, 0.0]], n_results=2, where={"group": "dup"}, include=["distances"])
    q_ortho3 = col.query(query_embeddings=[[1.0, 0.0, 0.0, 0.0]], n_results=3, where={"group": "ortho"}, include=["distances"])
    q_ortho6 = col.query(query_embeddings=[[1.0, 0.0, 0.0, 0.0]], n_results=6, where={"group": "ortho"}, include=["distances"])
    q_distinct = col.query(query_embeddings=[[0.9, 0.1, 0.0, 0.0]], n_results=3, where={"group": "distinct"}, include=["distances"])
    cfg = clean(col.configuration_json)
    hnsw = (cfg or {}).get("hnsw") or {}
    conn = sqlite3.connect(db_dir / "chroma.sqlite3")
    sqlite_emb = conn.execute("SELECT COUNT(*) FROM embeddings").fetchone()[0]
    sqlite_q = conn.execute("SELECT COUNT(*) FROM embeddings_queue").fetchone()[0]
    conn.close()
    return {
        "collection_id": str(col.id),
        "count": total,
        "sqlite_embeddings_count": sqlite_emb,
        "sqlite_queue_count": sqlite_q,
        "space": hnsw.get("space"),
        "sync_threshold": hnsw.get("sync_threshold"),
        "collection_metadata": clean(col.metadata),
        "ids": list(got["ids"]),
        "documents": clean(got["documents"]),
        "metadatas": clean(got["metadatas"]),
        "embeddings": clean(got["embeddings"]),
        "pages5": pages5,
        "q_dup2": {"ids": list(q_dup2["ids"][0]), "distances": clean(q_dup2["distances"][0])},
        "q_ortho3": {"ids": list(q_ortho3["ids"][0]), "distances": clean(q_ortho3["distances"][0])},
        "q_ortho6": {"ids": list(q_ortho6["ids"][0]), "distances": clean(q_ortho6["distances"][0])},
        "q_distinct": {"ids": list(q_distinct["ids"][0]), "distances": clean(q_distinct["distances"][0])},
    }

db_dir = Path(req["db_dir"])
if action == "seed":
    if db_dir.exists():
        shutil.rmtree(db_dir)
    if req.get("ref_dir"):
        shutil.copytree(req["ref_dir"], db_dir)
    else:
        db_dir.mkdir(parents=True)
    client = chromadb.PersistentClient(path=str(db_dir))
    col = client.get_or_create_collection(
        "memories",
        metadata={
            "embedding_backend": "sentence-transformers",
            "embedding_model": "unspecified",
            "embedding_normalized": True,
            "embedding_output_dim": 1024,
            "embedding_protocol": "qwen3-embedding-8b-1024-v1",
            "embedding_query_prompt_name": "query",
            "hnsw:sync_threshold": 20,
        },
        configuration={"hnsw": {"space": "cosine", "sync_threshold": 20}},
    )
    ids, embs, docs, metas = [], [], [], []
    for i in range(4):
        ids.append(f"dup_{i}"); embs.append([1.0, 0.0, 0.0, 0.0]); docs.append(f"dup doc {i}"); metas.append({"group": "dup", "idx": i})
    orthos = [[0,1,0,0],[0,0,1,0],[0,0,0,1],[0,-1,0,0],[0,0,-1,0],[0,0,0,-1]]
    for i, v in enumerate(orthos):
        ids.append(f"ortho_{i}"); embs.append([float(x) for x in v]); docs.append(f"ortho doc {i}"); metas.append({"group": "ortho", "idx": i})
    for i, v in enumerate([[0.9, 0.1, 0.0, 0.0], [0.7, 0.3, 0.0, 0.0], [0.5, 0.5, 0.0, 0.0], [0.2, 0.8, 0.0, 0.0]]):
        ids.append(f"dist_{i}"); embs.append(v); docs.append(f"distinct {i}"); metas.append({"group": "distinct", "idx": i})
    for i in range(10):
        ids.append(f"guide.md_chunk_{i}"); embs.append([0.1 * (i % 5 + 1), 0.2 * (i % 4 + 1), 0.3, 0.4]); docs.append(f"guide chunk {i}"); metas.append({"type": "file", "source": "guide.md", "chunk": i})
    ids.extend(["spec_nonunit", "spec_f64", "spec_none_doc", "spec_none_meta", "hash_guide.md"])
    embs.extend([[3.0, 4.0, 0.0, 0.0], [0.1, 0.2, 0.3, 0.4], [0.6, 0.4, 0.2, 0.1], [0.4, 0.6, 0.1, 0.2], [0.0, 0.0, 0.0, 0.0]])
    docs.extend(["nonunit", "f64", None, "doc without meta", "hash sentinel"])
    metas.extend([{"flag": True, "rev": 1}, {"drop_me": "bye", "linkedEpisodes": ["ep-0"]}, {"time": "t0"}, None, {"type": "hash", "hash": "abcd", "source": "guide.md"}])
    col.add(ids=ids, embeddings=embs, documents=docs, metadatas=metas)
    print(json.dumps(inspect_db(db_dir)))
elif action == "inspect":
    print(json.dumps(inspect_db(db_dir)))
elif action == "write_back":
    client = chromadb.PersistentClient(path=str(db_dir))
    col = client.get_collection("memories")
    col.add(ids=["cpython_return_row"], embeddings=[[0.8, 0.2, 0.1, 0.0]], documents=["written back by CPython"], metadatas=[{"origin": "cpython_return"}])
    print(json.dumps(inspect_db(db_dir)))
"""


def run_cpython(py_bin: Path, payload: dict[str, Any]) -> dict[str, Any]:
    proc = subprocess.run([str(py_bin), "-c", CPYTHON_ORACLE], input=json.dumps(payload), capture_output=True, text=True, check=True)
    return json.loads(proc.stdout.strip().splitlines()[-1])


def petta_snapshot_script(db_dir: Path, cid: str, total_hint: int, mutations: list[tuple[str, dict[str, Any]]] | None = None) -> str:
    """Build a pure-PeTTa script that opens db_dir via (chroma:open), snapshots state, optionally mutates, and closes."""
    lines = [
        "!(import! &self chroma)",
        "!(import! &self str)",
        '(= (emit $tag $rep) (case $rep (((ChromaReplyV1 $js) (println! (str:concat "CHROMA_JSON:" (str:concat $tag (str:concat ":" $js))))) ($other (println! (CHROMA_ERR $tag $other))))))',
    ]
    bindings: list[tuple[str, str]] = [
        ("$opened", f"(chroma:open {mstr(json.dumps({'persist_path': str(db_dir)}))})"),
        ("(ChromaOpenedV1 $h)", "$opened"),
    ]
    reqs: list[tuple[str, dict[str, Any]]] = [
        ("col", {"op": "get_collection", "name": "memories"}),
        ("count", {"op": "count", "collection_id": cid}),
        ("all", {"op": "get", "collection_id": cid, "include": ["documents", "metadatas", "embeddings"]}),
        ("q_dup2", {"op": "query", "collection_id": cid, "query_embeddings": [[1.0, 0.0, 0.0, 0.0]], "n_results": 2, "where": {"group": "dup"}, "include": ["distances"]}),
        ("q_ortho3", {"op": "query", "collection_id": cid, "query_embeddings": [[1.0, 0.0, 0.0, 0.0]], "n_results": 3, "where": {"group": "ortho"}, "include": ["distances"]}),
        ("q_ortho6", {"op": "query", "collection_id": cid, "query_embeddings": [[1.0, 0.0, 0.0, 0.0]], "n_results": 6, "where": {"group": "ortho"}, "include": ["distances"]}),
        ("q_distinct", {"op": "query", "collection_id": cid, "query_embeddings": [[0.9, 0.1, 0.0, 0.0]], "n_results": 3, "where": {"group": "distinct"}, "include": ["distances"]}),
    ]
    for off in range(0, total_hint + 5, 5):
        reqs.append((f"page_{off}", {"op": "get", "collection_id": cid, "limit": 5, "offset": off, "include": []}))
    if mutations:
        reqs.extend(mutations)
    for idx, (tag, payload) in enumerate(reqs):
        bindings.append((f"$r{idx}", f"(chroma:request $h {mstr(json.dumps(payload))})"))
        bindings.append((f"$e{idx}", f"(emit {mstr(tag)} $r{idx})"))
    bindings.append(("$closed", "(chroma:close $h)"))
    lines.append("!" + let_chain(bindings, "(println! (CLOSE_RES $closed))"))
    return "\n".join(lines) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", type=Path, required=True)
    parser.add_argument("--expect-disabled", action="store_true")
    parser.add_argument("--oracle-python", type=Path, default=None)
    parser.add_argument("--reference-chroma-db", type=Path, default=None)
    parser.add_argument("--output", type=Path, default=None)
    args = parser.parse_args()
    args.cetta = args.cetta.resolve()

    elf = check_elf(args.cetta)
    assert not elf["python_libraries"], elf
    assert not elf["libstdcpp_libraries"], elf

    with tempfile.TemporaryDirectory(prefix="cetta-chroma-v1-") as td:
        work = Path(td)

        if args.expect_disabled:
            tested = languages(args.cetta, ("he", "petta", "prime"))
            for pname in tested:
                flags = ["--lang", pname]
                code = '!(import! &self chroma)\n!(let $i (chroma:info) (let $o (chroma:open "{}") (println! (DISABLED $i $o))))\n'
                out = run_cetta(args.cetta, flags, code, work, f"disabled_{pname}")
                assert '(ChromaInfoV1 False "disabled" "chroma-c-abi-v1")' in out, (pname, out)
                assert "(ChromaErrorV1 chroma:unavailable 0" in out, (pname, out)
            print(f"(ChromaNativeDisabledSummary {len(tested)} 0)")
            return

        # 1. Cross-dialect & profile checks: inert data, owner aliases, space retention, refusals, close lifecycle
        profiles = [
            ("he", ["--lang", "he"]),
            ("he-compat", ["--lang", "he", "--profile", "he-compat"]),
            ("extended", ["--lang", "he", "--profile", "extended"]),
            ("he-prime", ["--lang", "he", "--profile", "he-prime"]),
            ("petta", ["--lang", "petta"]),
        ]
        if prime_built(args.cetta):
            profiles.append(("prime", ["--lang", "prime"]))
        profile_status = {}
        for pname, flags in profiles:
            pdir = work / f"db_{pname}"
            pdir.mkdir()
            ro_dir = work / f"ro_{pname}"
            ro_dir.mkdir(mode=0o500)
            try:
                open_cfg = json.dumps({"persist_path": str(pdir)})
                ro_cfg = json.dumps({"persist_path": str(ro_dir)})
                # 1a. Every versioned constructor (including ChromaOpenedV1) stays inert when shadowed.
                inert_open_code = "\n".join([
                    "!(import! &self chroma)",
                    "(= (ChromaInfoV1 $a $b $c) (println! forbidden-info))",
                    "(= (ChromaOpenedV1 $h) (println! forbidden-open))",
                    "(= (ChromaErrorV1 $r $c $s) (println! forbidden-error))",
                    "!" + let_chain([
                        ("$info", "(chroma:info)"),
                        ("$opened", f"(chroma:open {mstr(open_cfg)})"),
                        ("$bad", "(chroma:open 123)"),
                    ], "(function (return (INERT_OPEN $info $opened $bad)))"),
                ]) + "\n"
                inert_out = run_cetta(args.cetta, flags, inert_open_code, work, f"inert_{pname}")
                assert "forbidden-" not in inert_out, (pname, inert_out)
                assert '(ChromaInfoV1 True "1.5.9" "chroma-c-abi-v1")' in inert_out, (pname, inert_out)
                assert '(ChromaOpenedV1 (NativeHandle "chroma-store"' in inert_out, (pname, inert_out)
                assert "(ChromaErrorV1 chroma:invalid-argument 1" in inert_out, (pname, inert_out)

                # 1b. Full owner lifecycle, aliases, space retention, forged-handle refusal,
                #     and inert reply/close/error constructors under shadowed equations.
                code = "\n".join([
                    "!(import! &self chroma)",
                    "(= (ChromaInfoV1 $a $b $c) (println! forbidden-info))",
                    "(= (ChromaReplyV1 $s) (println! forbidden-reply))",
                    "(= (ChromaClosedV1) (println! forbidden-close))",
                    "(= (ChromaErrorV1 $r $c $s) (println! forbidden-error))",
                    "!" + let_chain([
                        ("$info", "(chroma:info)"),
                        ("$bad_arg", "(chroma:open 123)"),
                        ("$bad_cfg", '(chroma:open "{}")'),
                        ("$ro_err", f"(chroma:open {mstr(ro_cfg)})"),
                        ("(ChromaOpenedV1 $h)", f"(chroma:open {mstr(open_cfg)})"),
                        ("$alias", "$h"),
                        ("$_", "(add-atom &self (saved-chroma $h))"),
                        ("$hb1", '(chroma:request $alias "{\\"op\\":\\"heartbeat\\"}")'),
                        ("$hb2", '(match &self (saved-chroma $s) (chroma:request $s "{\\"op\\":\\"heartbeat\\"}"))'),
                        ("$forged_req", '(chroma:request (NativeHandle "chroma-store" 1) "{\\"op\\":\\"heartbeat\\"}")'),
                        ("$forged_close", '(chroma:close (NativeHandle "chroma-store" 1))'),
                        ("$bad_req", '(chroma:request $h "{bad-json")'),
                        ("$bad_op", '(chroma:request $h "{\\"op\\":\\"nope\\"}")'),
                        ("$c1", "(chroma:close $h)"),
                        ("$c2", "(chroma:close $alias)"),
                        ("$after", '(chroma:request $alias "{\\"op\\":\\"heartbeat\\"}")'),
                    ], "(function (return (PROF $info $bad_arg $bad_cfg $ro_err $hb1 $hb2 $forged_req $forged_close $bad_req $bad_op $c1 $c2 $after)))"),
                ]) + "\n"
                out = run_cetta(args.cetta, flags, code, work, f"prof_{pname}")
                assert "forbidden-" not in out, (pname, out)
                assert '(ChromaInfoV1 True "1.5.9" "chroma-c-abi-v1")' in out, (pname, out)
                assert "(ChromaErrorV1 chroma:invalid-argument 1" in out, (pname, out)
                assert "(ChromaErrorV1 chroma:open-failed 3" in out, (pname, out)
                assert out.count("nanosecond_heartbeat") >= 2, (pname, out)
                assert out.count("(ChromaErrorV1 chroma:invalid-handle 2") >= 4, (pname, out)
                assert "(ChromaClosedV1) (ChromaErrorV1 chroma:invalid-handle 2" in out, (pname, out)
                profile_status[pname] = "passed"
            finally:
                ro_dir.chmod(0o700)

        # 2. Pure-PeTTa restart under strace (zero Python, zero sockets/listeners)
        petta_db = work / "petta_restart_db"
        petta_db.mkdir()
        st_p1 = work / "petta_p1.strace"
        st_p2 = work / "petta_p2.strace"
        cfg_s = json.dumps({"persist_path": str(petta_db)})
        p1_code = "\n".join([
            "!(import! &self chroma)",
            "!(import! &self str)",
            '(= (emit $tag $rep) (case $rep (((ChromaReplyV1 $js) (println! (str:concat "CHROMA_JSON:" (str:concat $tag (str:concat ":" $js))))) ($other (println! (CHROMA_ERR $tag $other))))))',
            "!" + let_chain([
                ("(ChromaOpenedV1 $h)", f"(chroma:open {mstr(cfg_s)})"),
                ("$r0", f"(chroma:request $h {mstr(json.dumps({'op': 'create_collection', 'name': 'restart_col', 'configuration': {'hnsw': {'space': 'cosine', 'sync_threshold': 10}}, 'get_or_create': True}))})"),
                ("$_0", '(emit "col" $r0)'),
                ("$c", "(chroma:close $h)"),
            ], "(println! (P1_CLOSE $c))"),
        ]) + "\n"
        p1_out = run_cetta(args.cetta, ["--lang", "petta"], p1_code, work, "petta_restart_p1", strace_out=st_p1)
        assert "(P1_CLOSE (ChromaClosedV1))" in p1_out, p1_out
        p1_data = parse_tagged_json_lines(p1_out)
        rcid = p1_data["col"]["result"]["id"]
        strace_p1 = assert_strace_clean(st_p1, args.cetta)

        p2_code = "\n".join([
            "!(import! &self chroma)",
            "!(import! &self str)",
            '(= (emit $tag $rep) (case $rep (((ChromaReplyV1 $js) (println! (str:concat "CHROMA_JSON:" (str:concat $tag (str:concat ":" $js))))) ($other (println! (CHROMA_ERR $tag $other))))))',
            "!" + let_chain([
                ("(ChromaOpenedV1 $h1)", f"(chroma:open {mstr(cfg_s)})"),
                ("$ra", f"(chroma:request $h1 {mstr(json.dumps({'op': 'add', 'collection_id': rcid, 'ids': ['k1', 'k2'], 'embeddings': [[1.0, 0.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0]], 'documents': ['hello', 'world'], 'metadatas': [{'v': 1}, {'v': 2}]}))})"),
                ("$_a", '(emit "add" $ra)'),
                ("$ru", f"(chroma:request $h1 {mstr(json.dumps({'op': 'update', 'collection_id': rcid, 'ids': ['k1'], 'documents': ['hello-v2'], 'metadatas': [{'v': 22}]}))})"),
                ("$_u", '(emit "upd" $ru)'),
                ("$c1", "(chroma:close $h1)"),
                ("(ChromaOpenedV1 $h2)", f"(chroma:open {mstr(cfg_s)})"),
                ("$rg", f"(chroma:request $h2 {mstr(json.dumps({'op': 'get', 'collection_id': rcid, 'ids': ['k1'], 'include': ['documents', 'metadatas']}))})"),
                ("$_g", '(emit "get" $rg)'),
                ("$rq", f"(chroma:request $h2 {mstr(json.dumps({'op': 'query', 'collection_id': rcid, 'query_embeddings': [[1.0, 0.0, 0.0, 0.0]], 'n_results': 1, 'include': ['distances']}))})"),
                ("$_q", '(emit "qry" $rq)'),
                ("$c2", "(chroma:close $h2)"),
            ], "(println! (P2_CLOSE $c1 $c2))"),
        ]) + "\n"
        p2_out = run_cetta(args.cetta, ["--lang", "petta"], p2_code, work, "petta_restart_p2", strace_out=st_p2)
        assert "(P2_CLOSE (ChromaClosedV1) (ChromaClosedV1))" in p2_out, p2_out
        p2_data = parse_tagged_json_lines(p2_out)
        assert p2_data["get"]["result"]["documents"] == ["hello-v2"]
        assert p2_data["get"]["result"]["metadatas"] == [{"v": 22}]
        assert p2_data["qry"]["result"]["ids"] == [["k1"]]
        strace_p2 = assert_strace_clean(st_p2, args.cetta)

        receipt: dict[str, Any] = {
            "status": "passed",
            "cetta_elf": elf,
            "profiles_verified": profile_status,
            "petta_restart_strace_p1": strace_p1,
            "petta_restart_strace_p2": strace_p2,
        }

        # 3. Full copied-state bidirectional qualification vs CPython chromadb 1.5.9
        if args.oracle_python is not None:
            shared_db = work / "shared_copied_state_db"
            cp_seed = run_cpython(
                args.oracle_python,
                {
                    "action": "seed",
                    "db_dir": str(shared_db),
                    "ref_dir": str(args.reference_chroma_db) if args.reference_chroma_db else None,
                },
            )
            assert cp_seed["count"] == 29
            cid = cp_seed["collection_id"]

            fwd_muts = [
                ("m_cfg", {"op": "update_collection", "collection_id": cid, "new_configuration": {"hnsw": {"sync_threshold": 24}}}),
                ("m_ups", {"op": "upsert", "collection_id": cid, "ids": ["spec_nonunit"], "embeddings": [[6.0, 8.0, 0.0, 0.0]], "documents": ["nonunit updated via CeTTa PeTTa"], "metadatas": [{"flag": None, "rev": 2}]}),
                ("m_upd", {"op": "update", "collection_id": cid, "ids": ["spec_f64"], "metadatas": [{"drop_me": None, "linkedEpisodes": ["fwd-ep-1"]}]}),
                ("m_del", {"op": "delete", "collection_id": cid, "ids": ["guide.md_chunk_3", "dup_2"]}),
                ("m_readd", {"op": "add", "collection_id": cid, "ids": ["dup_2"], "embeddings": [[1.0, 0.0, 0.0, 0.0]], "documents": ["dup_2 reinserted via CeTTa PeTTa"], "metadatas": [{"time": "2026-12-02 04:00:00", "group": "dup", "rank": 99}]}),
                ("m_add", {
                    "op": "add",
                    "collection_id": cid,
                    "ids": ["fwd_user_1", "fwd_null_doc", "fwd_null_meta", "hash_fwd.md"],
                    "embeddings": [[0.25, 0.5, 0.75, 0.125], [0.3, 0.7, 0.1, 0.2], [0.4, 0.6, 0.2, 0.1], [0.0, 0.0, 0.0, 0.0]],
                    "documents": ["fwd user doc", None, "fwd doc no meta", "hash sentinel for fwd.md"],
                    "metadatas": [{"time": "2026-12-02 04:01:00", "linkedEpisodes": ["e-fwd-1", "e-fwd-2"]}, {"time": "t_fnd"}, None, {"type": "hash", "hash": "ff00", "source": "fwd.md"}],
                }),
            ]
            st_cp1 = work / "copied_petta_p1.strace"
            out_cp1 = run_cetta(args.cetta, ["--lang", "petta"], petta_snapshot_script(shared_db, cid, 29, fwd_muts), work, "copied_petta_p1", strace_out=st_cp1)
            assert "(CLOSE_RES (ChromaClosedV1))" in out_cp1 and "CHROMA_ERR" not in out_cp1, out_cp1
            strace_cp1 = assert_strace_clean(st_cp1, args.cetta)
            d1 = parse_tagged_json_lines(out_cp1)

            assert d1["col"]["result"]["id"] == cp_seed["collection_id"]
            assert d1["count"]["result"]["count"] == 29
            assert d1["all"]["result"]["ids"] == cp_seed["ids"]
            assert d1["all"]["result"]["documents"] == cp_seed["documents"]
            assert d1["all"]["result"]["metadatas"] == cp_seed["metadatas"]
            emb_p1 = assert_f32_vectors_bit_exact(d1["all"]["result"]["embeddings"], cp_seed["embeddings"])
            pages_p1 = [d1[f"page_{off}"]["result"]["ids"] for off in range(0, 29 + 5, 5)]
            assert pages_p1 == cp_seed["pages5"]
            assert d1["q_distinct"]["result"]["ids"][0] == cp_seed["q_distinct"]["ids"]
            assert set(d1["q_ortho6"]["result"]["ids"][0]) == set(cp_seed["q_ortho6"]["ids"])
            assert d1["q_dup2"]["result"]["ids"][0] == cp_seed["q_dup2"]["ids"], (d1["q_dup2"], cp_seed["q_dup2"])
            assert d1["q_ortho3"]["result"]["ids"][0] == cp_seed["q_ortho3"]["ids"], (d1["q_ortho3"], cp_seed["q_ortho3"])

            # Separate PeTTa process restart reading exact same directory
            st_cp2 = work / "copied_petta_p2.strace"
            out_cp2 = run_cetta(args.cetta, ["--lang", "petta"], petta_snapshot_script(shared_db, cid, 32), work, "copied_petta_p2", strace_out=st_cp2)
            assert "(CLOSE_RES (ChromaClosedV1))" in out_cp2 and "CHROMA_ERR" not in out_cp2, out_cp2
            strace_cp2 = assert_strace_clean(st_cp2, args.cetta)
            d2 = parse_tagged_json_lines(out_cp2)

            # Reopen exact same directory directly in CPython chromadb 1.5.9
            cp_back = run_cpython(args.oracle_python, {"action": "inspect", "db_dir": str(shared_db)})
            assert cp_back["count"] == d2["count"]["result"]["count"] == 32
            assert cp_back["sqlite_embeddings_count"] == 32
            assert cp_back["sync_threshold"] == 24
            assert cp_back["ids"] == d2["all"]["result"]["ids"]
            assert cp_back["documents"] == d2["all"]["result"]["documents"]
            assert cp_back["metadatas"] == d2["all"]["result"]["metadatas"]
            emb_back = assert_f32_vectors_bit_exact(cp_back["embeddings"], d2["all"]["result"]["embeddings"])
            pages_p2 = [d2[f"page_{off}"]["result"]["ids"] for off in range(0, 32 + 5, 5)]
            assert pages_p2 == cp_back["pages5"]
            assert cp_back["q_distinct"]["ids"] == d2["q_distinct"]["result"]["ids"][0]
            meta_by_id = dict(zip(cp_back["ids"], cp_back["metadatas"]))
            assert "flag" not in meta_by_id["spec_nonunit"] and meta_by_id["spec_nonunit"]["rev"] == 2
            assert "drop_me" not in meta_by_id["spec_f64"] and meta_by_id["spec_f64"]["linkedEpisodes"] == ["fwd-ep-1"]
            assert meta_by_id["fwd_null_meta"] is None
            assert dict(zip(cp_back["ids"], cp_back["documents"]))["fwd_null_doc"] is None
            assert dict(zip(cp_back["ids"], cp_back["embeddings"]))["hash_fwd.md"] == [0.0, 0.0, 0.0, 0.0]

            # CPython write-back -> 3rd PeTTa process restart
            cp_wb = run_cpython(args.oracle_python, {"action": "write_back", "db_dir": str(shared_db)})
            st_cp3 = work / "copied_petta_p3.strace"
            out_cp3 = run_cetta(args.cetta, ["--lang", "petta"], petta_snapshot_script(shared_db, cid, 33), work, "copied_petta_p3", strace_out=st_cp3)
            assert "(CLOSE_RES (ChromaClosedV1))" in out_cp3 and "CHROMA_ERR" not in out_cp3, out_cp3
            strace_cp3 = assert_strace_clean(st_cp3, args.cetta)
            d3 = parse_tagged_json_lines(out_cp3)
            assert d3["count"]["result"]["count"] == cp_wb["count"] == 33
            assert d3["all"]["result"]["ids"] == cp_wb["ids"]
            assert d3["all"]["result"]["ids"][-1] == "cpython_return_row"
            emb_wb = assert_f32_vectors_bit_exact(d3["all"]["result"]["embeddings"], cp_wb["embeddings"])

            receipt["copied_state_bidirectional_petta_vs_cpython"] = {
                "strace_p1": strace_cp1,
                "strace_p2_restart": strace_cp2,
                "strace_p3_after_cpython_writeback": strace_cp3,
                "phase1_count": 29,
                "phase1_dup2_exact_order_match": True,
                "phase1_ortho3_exact_order_match": True,
                "phase1_embeddings_f32_bit_exact": emb_p1,
                "phase2_3_count_after_petta_writes": 32,
                "phase2_3_sync_threshold": 24,
                "phase2_3_embeddings_f32_bit_exact": emb_back,
                "phase4_cpython_write_back_count": 33,
                "phase4_embeddings_f32_bit_exact": emb_wb,
            }

        if args.output is not None:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            args.output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
