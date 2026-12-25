#!/usr/bin/env python3
"""Read-only store opens, bulk loads, complete verification, packed number
lists and ranked search over them."""
import argparse
import fcntl
import math
from pathlib import Path
import random
import re
import struct
import subprocess
import sys
import tempfile

from engine_features import languages


def write_kv01(path: Path, pairs):
    with path.open("wb") as fp:
        fp.write(b"KV01")
        for k, v in pairs:
            kb = k if isinstance(k, bytes) else k.encode("utf-8")
            vb = v if isinstance(v, bytes) else v.encode("utf-8")
            fp.write(struct.pack("<II", len(kb), len(vb)))
            fp.write(kb)
            fp.write(vb)


def pack_varint(v: int) -> bytes:
    out = bytearray()
    while v >= 0x80:
        out.append((v & 0x7F) | 0x80)
        v >>= 7
    out.append(v)
    return bytes(out)


def pack_pv01(flags: int, items) -> bytes:
    out = bytearray([flags])
    out.extend(pack_varint(len(items)))
    prev = 0
    for idx, item in enumerate(items):
        if flags == 0:
            doc_id = item
            delta = doc_id if idx == 0 else doc_id - prev
            prev = doc_id
            out.extend(pack_varint(delta))
        elif flags == 1:
            doc_id, tag = item
            delta = doc_id if idx == 0 else doc_id - prev
            prev = doc_id
            out.extend(pack_varint((delta << 1) | (tag & 1)))
        elif flags == 3:
            doc_id, mask = item
            delta = doc_id if idx == 0 else doc_id - prev
            prev = doc_id
            out.extend(pack_varint((delta << 2) | (mask & 3)))
        else:
            doc_id, pay = item
            delta = doc_id if idx == 0 else doc_id - prev
            prev = doc_id
            out.extend(pack_varint(delta))
            out.extend(pack_varint(pay))
    return bytes(out)


def bm25_payload(tf0=0, tf1=0, tf2=0, tf3=0, dl_q=16) -> int:
    return (
        (min(tf0, 3) & 3)
        | ((min(tf1, 3) & 3) << 2)
        | ((min(tf2, 3) & 3) << 4)
        | ((min(tf3, 3) & 3) << 6)
        | ((max(1, min(dl_q, 255)) & 0xFF) << 8)
    )


def run_metta(binary: Path, dialect: str, source: str, timeout=60):
    with tempfile.NamedTemporaryFile("w", suffix=".metta", encoding="utf-8", delete=False) as fp:
        fp.write(source)
        path = Path(fp.name)
    try:
        return subprocess.run(
            [str(binary), "--lang", dialect, "--quiet", str(path)],
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )
    finally:
        path.unlink(missing_ok=True)


def loads(binary, root, check):
    """A load never loses another writer's commit, and waits out a busy store."""
    store = root / "loads"
    program = f"""
!(import! &self (library store))
(= (load $store $value)
   (let* (((StoreBulkOpened $bulk) (store:bulk-open $store 0)) ($_ (store:bulk-put $bulk "k" $value))) $bulk))
(= (publish $bulk) (let* (($r (store:bulk-publish $bulk true)) ($_ (store:close $bulk))) $r))
!(let* (((StoreOpened $st) (store:open "{store}" "create-act-directory"))
        ($overtaken (load $st "load"))
        ((StoreSnapshot $empty $_ $_) (store:snapshot $st))
        ((StoreSnapshot $written $_ $_) (store:commit $st $empty (ops (put "k" "commit"))))
        ($refused (publish $overtaken))
        ((StoreSnapshot $kept $_ $_) (store:snapshot $st))
        ($value (store:get $kept "k" 100))
        ($load (load $st "load"))
        ($collected (store:collect $st))
        ((StoreSnapshot $loaded $_ $_) (publish $load))
        ($replaced (store:get $loaded "k" 100))
        ((StoreSnapshot $later $_ $_) (store:commit $st $loaded (ops (put "later" "delta record")))))
   (println! (RESULT $refused $value $replaced (store:verify $st))))
"""
    result = run_metta(binary, "petta", program)
    expected = '(RESULT (StoreRefused conflict) (StoreValue "commit") (StoreValue "load") StoreVerified)'
    check("load-conflict", expected in result.stdout, result.stdout + result.stderr)

    # A reader's lock makes the store busy: the same load publishes afterwards.
    program = f"""
!(import! &self (library store))
!(let* (((StoreOpened $st) (store:open "{store}" "existing"))
        ((StoreBulkOpened $bulk) (store:bulk-open $st 0))
        ($_ (store:bulk-put $bulk "k" "patient"))
        ($busy (store:bulk-publish $bulk false))
        ($_ (println! (BUSY $busy)))
        ($_ (readln!))
        ((StoreSnapshot $view $_ $_) (store:bulk-publish $bulk false)))
   (println! (RESULT (store:get $view "k" 100))))
"""
    path = root / "busy.metta"
    path.write_text(program, encoding="utf-8")
    with (store / "writer.lock").open() as lock:
        fcntl.flock(lock, fcntl.LOCK_SH)
        child = subprocess.Popen([str(binary), "--lang", "petta", "--quiet", str(path)], text=True,
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        first = child.stdout.readline()
        fcntl.flock(lock, fcntl.LOCK_UN)
        rest, _ = child.communicate("released\n", timeout=60)
    check("load-busy", "(BUSY (StoreRefused busy))" in first and '(RESULT (StoreValue "patient"))' in rest, first + rest)

    # Records written after a load are read by verification too.
    program = f"""
!(import! &self (library store))
!(let* (((StoreOpened $st) (store:open "{store}" "existing"))
        ((StoreSnapshot $view $_ $_) (store:snapshot $st)))
   (println! (RESULT (store:commit $st $view (ops (put "later" "delta record"))))))
"""
    result = run_metta(binary, "petta", program)
    check("delta-commit", "(RESULT (StoreSnapshot " in result.stdout, result.stdout + result.stderr)
    segment = max(store.glob("segment-*.csi"), key=lambda f: f.stat().st_mtime_ns)
    data = bytearray(segment.read_bytes())
    data[data.index(b"delta record")] ^= 1
    segment.write_bytes(bytes(data))
    result = run_metta(binary, "petta", f"""
!(import! &self (library store))
!(let* (((StoreOpened $st) (store:open "{store}" "readonly"))) (println! (RESULT (store:verify $st))))
""")
    check("verify-delta", "(RESULT (StoreRefused corrupt))" in result.stdout, result.stdout + result.stderr)


def search(binary, root, check):
    """Every match and score agrees with a direct computation, for terms that
    begin many words, one word, or none."""
    rng = random.Random(20261205)
    documents, weights = 400, (10.0, 5.0, 1.0, 0.5)
    words = {}
    for n in range(1500):
        word = rng.choice(["map", "mapping", "mat", "m", "zeta"]) + f"{n:04d}"
        chosen = sorted(rng.sample(range(documents), rng.choice([1, 1, 2, 9])))
        words[word] = [(d, bm25_payload(*(rng.randrange(4) for _ in range(4)), dl_q=rng.randrange(1, 256))) for d in chosen]
    write_kv01(root / "words.kv01", sorted((f"t:{w}".encode(), pack_pv01(2, items)) for w, items in words.items()))

    def score(idf, payload):
        tf = sum(w * ((payload >> shift) & 3) for w, shift in zip(weights, (0, 2, 4, 6)))
        return idf * tf * 2.2 / (tf + 1.2 * (0.25 + 0.75 * (payload >> 8) / 16)) if tf else 0.0

    queries = [["map"], ["m"], ["mapp", "zeta"], ["m", "mat", "zeta"], ["mat00"], ["absent", "m"]]
    expected = []
    for query in queries:
        matches = None
        for term in query:
            lists = [items for w, items in words.items() if w.startswith(term)]
            df = min(documents, sum(map(len, lists)))
            idf = math.log(1 + max(0.0, documents - df + 0.5) / (df + 0.5))
            found = {}
            for d, payload in (item for items in lists for item in items):
                found[d] = max(found.get(d, 0.0), score(idf, payload))
            matches = found if matches is None else {d: s + found[d] for d, s in matches.items() if d in found}
        expected.append(matches)

    ask = "\n".join(f'(println! (ANSWER {i} (store:postings-bm25 $v "t:" ({" ".join(chr(34) + t + chr(34) for t in q)}) '
                    f'{str(weights).replace(",", "")} {documents} $limit)))' for i, q in enumerate(queries))
    program = f"""
!(import! &self (library store))
!(let* (((StoreOpened $st) (store:open "{root / 'words'}" "create-act-directory"))
        ((StoreBulkOpened $bulk) (store:bulk-open $st 0))
        ((StoreBulkImported $n) (store:bulk-import-kv-file $bulk "{root / 'words.kv01'}")))
   (store:bulk-publish $bulk true))
(= (ask $v $limit) (progn {ask}))
!(let* (((StoreOpened $ro) (store:open "{root / 'words'}" "readonly")) ((StoreSnapshot $v $_ $_) (store:snapshot $ro)))
   (progn (ask $v 1000) (println! LIMITED) (ask $v 7)))
"""
    output = run_metta(binary, "petta", program).stdout
    answers = re.findall(r"\(ANSWER (\d+) \(StoreBm25Hits (\d+) \((.*?)\)\)\)$", output, re.M)
    check("search-answers", len(answers) == 2 * len(queries), output[:400])
    for position, (index, total, listed) in enumerate(answers):
        want = expected[int(index)]
        got = [(int(d), float(s)) for d, s in re.findall(r"\((\d+) ([-\d.e+]+)\)", listed)]
        limited = position >= len(queries)
        ranked = sorted(want.values(), reverse=True)[:7 if limited else None]
        check(f"search-{position}", int(total) == len(want) and len(got) == len(ranked) and
              all(math.isclose(s, want[d], rel_tol=1e-9, abs_tol=1e-12) for d, s in got) and
              all(math.isclose(s, r, rel_tol=1e-9, abs_tol=1e-12) for (_, s), r in zip(got, ranked)),
              f"{queries[int(index)]}: {total} of {len(want)}, {got[:3]}")


def run_suite(binary: Path):
    failures = []
    checks = 0

    def check(name, cond, detail=""):
        nonlocal checks
        checks += 1
        if not cond:
            failures.append(f"{name}: {detail}")

    with tempfile.TemporaryDirectory(prefix="cetta-store-act-postings-") as td:
        root = Path(td)
        store_dir = root / "store1"
        kv_path = root / "corpus.kv01"

        # Build a sorted KV01 corpus with metadata, packed adjacency lists,
        # and BM25 token postings (including prefix-expandable tokens).
        adj_flags1 = pack_pv01(1, [(10, 0), (10, 1), (42, 0), (1000, 1)])
        adj_flags2 = pack_pv01(2, [(5, 120), (5, 340), (99, 77)])
        adj_flags3 = pack_pv01(3, [(0, 1), (10, 3), (42, 2), (1000, 3)])
        # Corrupt PV01 flags=3 blob with illegal delta == 0 on second item.
        adj_flags3_corrupt = bytes([3, 2, (10 << 2) | 1, (0 << 2) | 2])
        # Docs:
        #   doc 1: name="substAt", tokens="subst at encdb", dl_q=16
        #   doc 2: name="substT", tokens="subst t", dl_q=16
        #   doc 3: name="encDB_helper", tokens="encdb helper subst", dl_q=32
        #   doc 4: name="other", tokens="subst at enc", dl_q=16
        #   doc 5: name="match", tokens="match" (high exact name tf=3, df=5)
        #   doc 6: name="matchtrickery", tokens="matchtrickery" (rare compound df=1, lower tf=1)
        tok_enc = pack_pv01(2, [
            (4, bm25_payload(tf1=1, dl_q=16)),
        ])
        tok_encdb = pack_pv01(2, [
            (1, bm25_payload(tf0=1, tf1=2, dl_q=16)),
            (3, bm25_payload(tf0=2, tf1=1, dl_q=32)),
        ])
        tok_match = pack_pv01(2, [
            (1, bm25_payload(tf3=1, dl_q=16)),
            (2, bm25_payload(tf3=1, dl_q=16)),
            (3, bm25_payload(tf3=1, dl_q=16)),
            (4, bm25_payload(tf3=1, dl_q=16)),
            (5, bm25_payload(tf0=3, tf1=2, dl_q=16)),
        ])
        tok_matchtrickery = pack_pv01(2, [
            (6, bm25_payload(tf0=1, dl_q=16)),
        ])
        tok_subst = pack_pv01(2, [
            (1, bm25_payload(tf1=1, dl_q=16)),
            (2, bm25_payload(tf1=1, dl_q=16)),
            (3, bm25_payload(tf3=1, dl_q=32)),
            (4, bm25_payload(tf1=1, dl_q=16)),
        ])
        tok_substat = pack_pv01(2, [
            (1, bm25_payload(tf0=2, tf1=1, dl_q=16)),
        ])
        tok_substt = pack_pv01(2, [
            (2, bm25_payload(tf0=2, tf1=1, dl_q=16)),
        ])

        kv_pairs = sorted([
            (b"a:c:1", adj_flags2),
            (b"a:lean:1", adj_flags1),
            (b"a:lean3:1", adj_flags3),
            (b"a:lean3:bad", adj_flags3_corrupt),
            (b"d:1", b"doc-one"),
            (b"d:2", b"doc-two"),
            (b"d:3", b"doc-three"),
            (b"d:4", b"doc-four"),
            (b"d:5", b"doc-five"),
            (b"d:6", b"doc-six"),
            (b"t:enc", tok_enc),
            (b"t:encdb", tok_encdb),
            (b"t:match", tok_match),
            (b"t:matchtrickery", tok_matchtrickery),
            (b"t:subst", tok_subst),
            (b"t:substat", tok_substat),
            (b"t:substt", tok_substt),
        ], key=lambda p: p[0])
        write_kv01(kv_path, kv_pairs)

        # 1. Bulk import KV01 -> publish CDS3 ACT store -> verify -> inspect storage info.
        build_prog = f"""
!(import! &self (library store))
!(let* (((StoreOpened $st) (store:open "{store_dir}" "create-act-directory"))
        ((StoreBulkOpened $bulk) (store:bulk-open $st 4194304))
        ((StoreBulkImported $cnt) (store:bulk-import-kv-file $bulk "{kv_path}"))
        ($pub (store:bulk-publish $bulk true))
        ($ver (store:verify $st))
        ($_ (store:close $bulk))
        ($_ (store:close $st)))
   (progn
     (println! (IMPORTED $cnt))
     (println! (VERIFY $ver))
     (case $pub
       (((StoreSnapshot $v $e $r)
          (progn
            (println! (REV $r))
            (println! (INFO (store:storage-info $v)))
            (println! (GET-D1 (store:get $v "d:1" 1024)))
            (store:close $v)))
        ($other (println! (PUB-ERR $other)))))))
"""
        res = run_metta(binary, "petta", build_prog)
        check("bulk-build-rc", res.returncode == 0, f"rc={res.returncode} stderr={res.stderr}")
        check("bulk-imported-17", "(IMPORTED 17)" in res.stdout, res.stdout)
        check("bulk-verify-ok", "(VERIFY StoreVerified)" in res.stdout, res.stdout)
        check("bulk-format-3", "(INFO (StoreStorageInfo 3 " in res.stdout, res.stdout)
        check("bulk-get-d1", '(GET-D1 (StoreValue "doc-one"))' in res.stdout, res.stdout)

        # 2. Direct MeTTa bulk-put + out-of-order key refusal + readonly open + mutation refusal.
        store2 = root / "store2"
        put_prog = f"""
!(import! &self (library store))
!(let* (((StoreOpened $st) (store:open "{store2}" "create-act-directory"))
        ((StoreBulkOpened $b) (store:bulk-open $st 4194304))
        ($p1 (store:bulk-put $b "k:a" "va"))
        ($p2 (store:bulk-put $b "k:b" "vb"))
        ($bad (store:bulk-put $b "k:a" "dup"))
        ($_ (store:close $b))
        ((StoreBulkOpened $b2) (store:bulk-open $st 4194304))
        ($_ (store:bulk-put $b2 "k:a" "va"))
        ($_ (store:bulk-put $b2 "k:b" "vb"))
        ((StoreSnapshot $v $_ $_) (store:bulk-publish $b2 false))
        ($_ (store:close $b2))
        ($_ (store:close $v))
        ($_ (store:close $st))
        ((StoreOpened $ro) (store:open "{store2}" "readonly"))
        ((StoreSnapshot $rv $_ $_) (store:snapshot $ro))
        ($g (store:get $rv "k:b" 1024))
        ($ro-mut (store:bulk-open $ro 4194304))
        ($ro-comp (store:compact $ro))
        ($ro-ver (store:verify $ro))
        ($_ (store:close $rv))
        ($_ (store:close $ro)))
   (progn
     (println! (PUTS $p1 $p2))
     (println! (OUT-OF-ORDER $bad))
     (println! (RO-GET $g))
     (println! (RO-MUT $ro-mut))
     (println! (RO-COMP $ro-comp))
     (println! (RO-VER $ro-ver))))
"""
        res = run_metta(binary, "petta", put_prog)
        check("bulk-put-rc", res.returncode == 0, f"rc={res.returncode} stderr={res.stderr}")
        check("bulk-put-ok", "(PUTS StoreBulkPut StoreBulkPut)" in res.stdout, res.stdout)
        check("bulk-out-of-order-refused", "(OUT-OF-ORDER (StoreRefused " in res.stdout, res.stdout)
        check("ro-get-ok", '(RO-GET (StoreValue "vb"))' in res.stdout, res.stdout)
        check("ro-mut-refused", "(RO-MUT (StoreRefused ownership))" in res.stdout, res.stdout)
        check("ro-comp-refused", "(RO-COMP (StoreRefused ownership))" in res.stdout, res.stdout)
        check("ro-ver-ok", "(RO-VER StoreVerified)" in res.stdout, res.stdout)

        # 3. Delta-varint pack/count/unpack + BM25 search across petta, he, and prime on readonly store1.
        for dialect in languages(binary):
            imp = "!(import! &self (library store))\n" if dialect == "petta" else "!(import! &self store)\n"
            qprog = imp + f"""
!(let* (((StoreOpened $ro) (store:open "{store_dir}" "readonly"))
        ((StoreSnapshot $v $e $r) (store:snapshot $ro))
        ((StoreValue $a1) (store:get $v "a:lean:1" 4096))
        ((StoreValue $a2) (store:get $v "a:c:1" 4096))
        ((StoreValue $a3) (store:get $v "a:lean3:1" 4096))
        ((StoreValue $a3-bad) (store:get $v "a:lean3:bad" 4096))
        ($cnt1 (store:delta-count $a1))
        ($unp1 (store:delta-unpack $a1 10))
        ($unp1-lim (store:delta-unpack $a1 2))
        ($unp2 (store:delta-unpack $a2 10))
        ($cnt3 (store:delta-count $a3))
        ($unp3 (store:delta-unpack $a3 10))
        ($unp3-lim (store:delta-unpack $a3 2))
        ($unp3-bad (store:delta-unpack $a3-bad 10))
        ((StoreDeltaPacked $pk0) (store:delta-pack 0 (3 10 10 500)))
        ($unp0 (store:delta-unpack $pk0 10))
        ((StoreDeltaPacked $pk3) (store:delta-pack 3 ((0 1) (10 3) (42 2))))
        ($unp3-rt (store:delta-unpack $pk3 10))
        ($pk3-dup (store:delta-pack 3 ((10 1) (10 2))))
        ($pk3-mask (store:delta-pack 3 ((10 4))))
        ($pk4-bad (store:delta-pack 4 ((10 1))))
        ($bm1 (store:postings-bm25 $v "t:" ("substat" "encdb") (10.0 5.0 1.0 0.5) 6 10))
        ($bm2 (store:postings-bm25 $v "t:" ("subst" "enc") (10.0 5.0 1.0 0.5) 6 10))
        ($bm3 (store:postings-bm25 $v "t:" ("subst") (10.0 5.0 1.0 0.5) 6 2))
        ($bm-prefix-idf (store:postings-bm25 $v "t:" ("match") (10.0 5.0 1.0 0.5) 6 10))
        ($bm-miss (store:postings-bm25 $v "t:" ("subst" "nomatch") (10.0 5.0 1.0 0.5) 6 10))
        ($c1 (store:close $v))
        ($c2 (store:close $ro))
        ($p1 (println! (CNT1 $cnt1)))
        ($p2 (println! (UNP1 $unp1)))
        ($p3 (println! (UNP1-LIM $unp1-lim)))
        ($p4 (println! (UNP2 $unp2)))
        ($p4b (println! (CNT3 $cnt3)))
        ($p4c (println! (UNP3 $unp3)))
        ($p4d (println! (UNP3-LIM $unp3-lim)))
        ($p4e (println! (UNP3-BAD $unp3-bad)))
        ($p5 (println! (UNP0 $unp0)))
        ($p5b (println! (UNP3-RT $unp3-rt)))
        ($p5c (println! (PK3-DUP $pk3-dup)))
        ($p5d (println! (PK3-MASK $pk3-mask)))
        ($p5e (println! (PK4-BAD $pk4-bad)))
        ($p6 (println! (BM1 $bm1)))
        ($p7 (println! (BM2 $bm2)))
        ($p8 (println! (BM3 $bm3)))
        ($p8b (println! (BM-PREFIX-IDF $bm-prefix-idf)))
        ($p9 (println! (BM-MISS $bm-miss))))
   Done)
"""
            res = run_metta(binary, dialect, qprog)
            check(f"{dialect}-rc", res.returncode == 0, f"rc={res.returncode} stderr={res.stderr}")
            check(f"{dialect}-cnt1", "(CNT1 (StoreDeltaCount 4))" in res.stdout, res.stdout)
            check(f"{dialect}-unp1", "(UNP1 (StoreDeltaList 4 ((10 0) (10 1) (42 0) (1000 1))))" in res.stdout, res.stdout)
            check(f"{dialect}-unp1-lim", "(UNP1-LIM (StoreDeltaList 4 ((10 0) (10 1))))" in res.stdout, res.stdout)
            check(f"{dialect}-unp2", "(UNP2 (StoreDeltaList 3 ((5 120) (5 340) (99 77))))" in res.stdout, res.stdout)
            check(f"{dialect}-cnt3", "(CNT3 (StoreDeltaCount 4))" in res.stdout, res.stdout)
            check(f"{dialect}-unp3", "(UNP3 (StoreDeltaList 4 ((0 1) (10 3) (42 2) (1000 3))))" in res.stdout, res.stdout)
            check(f"{dialect}-unp3-lim", "(UNP3-LIM (StoreDeltaList 4 ((0 1) (10 3))))" in res.stdout, res.stdout)
            check(f"{dialect}-unp3-bad", "(UNP3-BAD (StoreRefused invalid-delta-list))" in res.stdout, res.stdout)
            check(f"{dialect}-unp0", "(UNP0 (StoreDeltaList 4 ((3 0) (10 0) (10 0) (500 0))))" in res.stdout, res.stdout)
            check(f"{dialect}-unp3-rt", "(UNP3-RT (StoreDeltaList 3 ((0 1) (10 3) (42 2))))" in res.stdout, res.stdout)
            check(f"{dialect}-pk3-dup", "(PK3-DUP (StoreRefused invalid-delta-pack))" in res.stdout, res.stdout)
            check(f"{dialect}-pk3-mask", "(PK3-MASK (StoreRefused invalid-delta-pack))" in res.stdout, res.stdout)
            check(f"{dialect}-pk4-bad", "(PK4-BAD (StoreRefused invalid-delta-pack))" in res.stdout, res.stdout)
            # BM1: only doc 1 has both substat* and encdb*
            check(f"{dialect}-bm1", "(BM1 (StoreBm25Hits 1 ((1 " in res.stdout, res.stdout)
            # BM2: prefix "subst" + prefix "enc" matches docs 1, 3, 4; doc 1 must rank #1 (name match on both!)
            check(f"{dialect}-bm2", "(BM2 (StoreBm25Hits 3 ((1 " in res.stdout, res.stdout)
            # BM3: single term "subst" matches all 4 docs, limit=2 returns 2 hits
            check(f"{dialect}-bm3", "(BM3 (StoreBm25Hits 4 ((" in res.stdout, res.stdout)
            # BM-PREFIX-IDF: unified prefix IDF ensures high-TF exact "match" (doc 5) outranks rare df=1 "matchtrickery" (doc 6)
            check(f"{dialect}-bm-prefix-idf", "(BM-PREFIX-IDF (StoreBm25Hits 6 ((5 " in res.stdout, res.stdout)
            # BM-MISS: short-circuits to 0 hits
            check(f"{dialect}-bm-miss", "(BM-MISS (StoreBm25Hits 0 ()))" in res.stdout, res.stdout)

        loads(binary, root, check)
        search(binary, root, check)

        # 4. Corruption detection: flip 1 byte inside payload of .cbase; verify() MUST catch it!
        cbases = list(store_dir.glob("base-*.cbase"))
        check("cbase-exists", len(cbases) == 1, str(cbases))
        if cbases:
            cbase = cbases[0]
            data = bytearray(cbase.read_bytes())
            # Flip a byte inside the payload (before the 32-byte trailing SHA-256).
            data[len(data) - 36] ^= 0xFF
            cbase.write_bytes(bytes(data))
            corrupt_prog = f"""
!(import! &self (library store))
!(let* (((StoreOpened $ro) (store:open "{store_dir}" "readonly"))
        ($ver (store:verify $ro))
        ($_ (store:close $ro)))
   (println! (CORRUPT-VER $ver)))
"""
            res = run_metta(binary, "petta", corrupt_prog)
            check("corrupt-verify-caught", "(CORRUPT-VER (StoreRefused corrupt))" in res.stdout, res.stdout)

    return checks, failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--expect-fail", action="store_true",
                        help="exit 0 only when the suite catches a mutant binary")
    args = parser.parse_args()
    checks, failures = run_suite(args.binary.resolve())
    if args.expect_fail:
        if not failures:
            print(f"store-lazy-act-postings-mutant: FAIL, suite passed ({checks} checks) on mutant binary")
            return 1
        print(f"store-lazy-act-postings-mutant: KILLED ({len(failures)}/{checks} checks caught mutant)")
        return 0
    for f in failures[:20]:
        print("FAIL " + f)
    print(f"store-lazy-act-postings: {checks} checks, {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
