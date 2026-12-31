"""Verify and benchmark examples/space_file_showcase.metta across SF1, MORK ACT, and RAM."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile


SHOWCASE_ROWS_UNIQUE = [
    ("edge", "a", "b"),
    ("edge", "a", "c"),
    ("edge", "b", "b"),
    ("edge", "b", "c"),
    ("tag", "1"),
    ("tag", "(a)"),
]

SHOWCASE_ROWS_MULTI = SHOWCASE_ROWS_UNIQUE + [("edge", "a", "b")]


def run(args, *, data=None, ok=True):
    p = subprocess.run(args, input=data, capture_output=True, timeout=90)
    if (p.returncode == 0) != ok or p.returncode < 0:
        raise AssertionError((p.args, p.returncode, p.stdout[-500:], p.stderr[-500:]))
    return p.stdout.decode()


def normalize_bags(text):
    """Order-insensitive normalization for multi-answer list outputs."""
    def sort_items(m):
        tag = m.group(1)
        items = sorted(m.group(2).split())
        return f"({tag} ({' '.join(items)}))"
    return re.sub(r"\((edges-from-a|after-take-a|self-loops|self-loops-after-remove) \(([^()]*)\)\)",
                  sort_items, text)


def verify_showcase(binary, packer, showcase, work):
    showcase_text = showcase.read_text()

    def build_resident(rows, path):
        prefix = "!(bind! &facts (new-space))\n" + "".join(
            f"!(add-atom &facts ({' '.join(r)}))\n" for r in rows
        )
        path.write_text(prefix + showcase_text)

    for mode, rows in (("sf1-multiset", SHOWCASE_ROWS_MULTI), ("mork-act-set", SHOWCASE_ROWS_UNIQUE)):
        raw = "".join("\t".join(r) + "\n" for r in rows).encode()
        img = work / (f"{mode}.sf" if mode.startswith("sf1") else f"{mode}.act")
        pack_cmd = [packer, img, "0,1", "2,1"] if mode.startswith("sf1") else [packer, "--mork-set", img]
        run(pack_cmd, data=raw)
        before_bytes = img.read_bytes()

        resident = work / f"resident_{mode}.metta"
        build_resident(rows, resident)

        for lang in ("petta", "he"):
            ref = run([binary, "--quiet", "--lang", lang, resident])
            got = run([binary, "--quiet", "--lang", lang, "--space-file", "facts", img, showcase])
            ref_tail = ref[ref.index("(edges-from-a "):]
            got_tail = got[got.index("(edges-from-a "):]
            # The separating pair between parsed resident MeTTa and symbol-field files:
            # resident parses 1 and (a) as number/expr; file-backed keeps them as raw symbols.
            assert "(typed-miss (num) () (nested))" in ref_tail, (mode, lang, ref_tail)
            assert "(typed-miss () () ())" in got_tail, (mode, lang, got_tail)
            ref_graph = ref_tail.replace("(typed-miss (num) () (nested))", "(typed-miss () () ())")
            assert normalize_bags(ref_graph) == normalize_bags(got_tail), (
                mode, lang, ref_graph, got_tail
            )
            assert "(self-loops (b))" in got_tail, (mode, lang, got_tail)
            assert "(self-loops-after-remove ())" in got_tail, (mode, lang, got_tail)
            if mode == "sf1-multiset":
                # Two copies of (edge a b): 2*(b->b, b->c) + 1*(b->b, b->c) = 6 two-hop paths;
                # linear take removes one copy, leaving (edge a b) and (edge a c).
                assert "(after-take-a (b c))" in normalize_bags(got_tail), (mode, lang, got_tail)
                assert "(two-hop-count 6)" in got_tail, (mode, lang, got_tail)
            else:
                assert "(after-take-a (c))" in normalize_bags(got_tail), (mode, lang, got_tail)
                assert "(two-hop-count 4)" in got_tail, (mode, lang, got_tail)

        # Backing file must remain byte-identical after local mutations.
        assert img.read_bytes() == before_bytes, f"{mode} backing file modified"

    # Negative controls: duplicate keys in --mork-set, equation/type heads refused.
    dup_raw = b"edge\ta\tb\nedge\ta\tb\n"
    run([packer, "--mork-set", work / "dup.act"], data=dup_raw, ok=False)
    for bad_name, bad_data in (("eq.sf", b"=\tf\tx\n"), ("ty.sf", b":\tf\tNat\n")):
        bad_path = work / bad_name
        run([packer, bad_path], data=bad_data)
        run([binary, "--quiet", "--lang", "petta", "--space-file", "facts", bad_path,
             "-e", "!(unreachable)"], ok=False)

    print("PASS: space_file_showcase verified across PeTTa/HE x SF1/MORK-ACT/resident + negative controls")


def bench_scaling(binary, packer, work, n_facts=50000):
    rows = [f"edge\tn{i}\tn{i + 1}\n" for i in range(n_facts)]
    rows.append("edge\thot\ttarget1\n")
    rows.append("edge\thot\ttarget2\n")
    rows.append("edge\ttarget1\tend\n")
    raw = "".join(rows).encode()

    sf_path = work / "bench.sf"
    act_path = work / "bench.act"
    run([packer, sf_path, "0,1"], data=raw)
    run([packer, "--mork-set", act_path], data=raw)

    query_body = (
        "!(lookup (collapse (match &facts (edge hot $y) $y)))\n"
        "!(hops (let $r (collapse (match &facts (, (edge hot $y) (edge $y $z)) yes)) (size-atom $r)))\n"
    )
    query_file = work / "bench_query.metta"
    query_file.write_text(query_body)

    res_file = work / "bench_resident.metta"
    res_lines = ["!(bind! &facts (new-space))\n"]
    res_lines.extend(f"!(add-atom &facts ({line.strip().replace(chr(9), ' ')}))\n" for line in rows)
    res_lines.append(query_body)
    res_file.write_text("".join(res_lines))

    def measure(cmd):
        p = subprocess.run(
            ["perf", "stat", "-e", "instructions:u,cycles:u", *cmd],
            capture_output=True, text=True, timeout=120
        )
        assert p.returncode == 0, (cmd, p.stderr[-400:])
        assert "(hops 1)" in p.stdout, (cmd, p.stdout[-200:])
        m_inst = re.search(r"([0-9,]+)\s+instructions:u", p.stderr)
        m_cyc = re.search(r"([0-9,]+)\s+cycles:u", p.stderr)
        inst = int(m_inst.group(1).replace(",", "")) if m_inst else 0
        cyc = int(m_cyc.group(1).replace(",", "")) if m_cyc else 0
        return inst, cyc

    print(f"Scaling A/B ({n_facts + 3} facts, point lookup + 2-hop join count):")
    for lang in ("petta", "he"):
        i_res, c_res = measure([binary, "--quiet", "--lang", lang, res_file])
        i_sf, c_sf = measure([binary, "--quiet", "--lang", lang, "--space-file", "facts", sf_path, query_file])
        i_act, c_act = measure([binary, "--quiet", "--lang", lang, "--space-file", "facts", act_path, query_file])
        print(f"  {lang:5s} resident: {i_res/1e6:7.2f}M inst  | SF1: {i_sf/1e6:6.2f}M inst ({i_res/max(i_sf,1):6.1f}x)  | MORK .act: {i_act/1e6:6.2f}M inst ({i_res/max(i_act,1):6.1f}x)")


if __name__ == "__main__":
    binary = Path(sys.argv[1]).resolve()
    packer = Path(sys.argv[2]).resolve()
    showcase = Path(sys.argv[3]).resolve()
    do_bench = "--bench" in sys.argv[4:]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        verify_showcase(binary, packer, showcase, work)
        if do_bench:
            bench_scaling(binary, packer, work)
