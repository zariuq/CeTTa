"""Cross the file/space boundary using actual PathMap ACTree03 images."""
from pathlib import Path
import subprocess
import sys
import tempfile


def run(cmd, data=b"", success=True):
    p = subprocess.run(cmd, input=data, capture_output=True, timeout=90)
    if p.returncode < 0 or (p.returncode == 0) != success:
        raise AssertionError((cmd, p.stdout[-400:], p.stderr[-400:], p.returncode))
    return p.stdout


def mork(row):
    # MORK Expr tags for a flat, variable-free relation.
    return bytes([len(row)]) + b"".join(bytes([192 + len(s)]) + s.encode() for s in row)


def tsv(rows):
    return "".join("\t".join(row) + "\n" for row in rows).encode()


def check(work, binary, packer, oracle=None):
    image = work / "set.act"
    script = work / "reader.metta"
    memory = work / "memory.metta"
    source = work / "bag.sf"
    key_file = work / "keys.txt"
    rows = [("edge", f"k{i:04}", f"r{i%7}") for i in range(515)]
    rows += [("shade", f"r{i}", f"s{i}") for i in range(7)]
    rows += [("edge", "other"), ("edge", "long", "wide", "extra"), ("alone",)]
    rows += [("wide", *[f"field{i}" for i in range(62)])]
    ordered = sorted(rows, key=mork)
    run([packer, "--mork-set", image], tsv(rows[::-1]))
    run([packer, source, "0,1", "2"], tsv(ordered))
    expected = "".join(f"{mork(row).hex()} 0\n" for row in ordered).encode()
    images = [image, source]
    if oracle:
        assert run([oracle, "read", image]) == expected
        key_file.write_bytes(expected)
        rust = work / "rust.act"
        run([oracle, "write", key_file, rust])
        images.append(rust)
        for key, value in [(b"", 0), (mork(("p","x")), 1), (b"\x01\xc0", 0),
                           (b"\x02\xc1p\x00", 0), (b"\x01\xd1\xff" + bytes(16), 0),
                           (b"\x01\xc1px", 0), (b"\x01\xc2q", 0)]:
            key_file.write_text(f"{key.hex()} {value}\n")
            invalid = work / "unsupported.act"
            run([oracle, "write", key_file, invalid])
            assert not run([binary, "--lang", "petta", "--space-file", "facts", invalid,
                            "-e", "!(unreachable)"], success=False)

    for bad in [b"tag\tvalue\ntag\tvalue\n", b"key\t\n", b"x\t" + b"q" * 64 + b"\n",
                b"\t".join([b"a"] * 64) + b"\n"]:
        run([packer, "--mork-set", work / "bad.act"], bad, success=False)
    blocked = work / "blocked.act"
    run([packer, "--mork-set", blocked], b"=\tf\tx\n")
    assert not run([binary, "--lang", "he", "--space-file", "facts", blocked,
                    "-e", "!(unreachable)"], success=False)
    header = "!(import! &self (library lib_transform))\n!(bind! &dst (new-space))\n"
    body = """!(hit (collapse (match &facts (edge k0064 $v) $v)))
!(miss (collapse (match &facts (edge k0999 $v) $v)))
!(joined (collapse (match &facts (, (edge k0514 $v) (shade $v $s)) $s)))
!(let $xs (collapse (match &facts (edge $k $r) yes)) (counted (size-atom $xs)))
!(tail-match (collapse (match &facts (edge $u r3) $u)))
!(take-one (collapse (transform &facts (once (take (edge k0064 $x))) (report $x) &dst)))
!(gone (collapse (match &facts (edge k0064 $x) $x)))
!(transfer (collapse (get-atoms &dst)))
!(add-atom &facts (edge k0064 again))
!(add-atom &facts (edge k0064 again))
!(twice (collapse (match &facts (edge k0064 $x) $x)))
!(let $xs (collapse (match &facts (edge $k $r) yes)) (after (size-atom $xs)))
!(removed (collapse (transform &facts (once (take (edge k0064 again))) (report again) &dst)))
!(survivor (collapse (match &facts (edge k0064 $x) $x)))
!(all-rows (collapse (get-atoms &facts)))
"""
    script.write_text(header + body)
    memory.write_text(header + "!(bind! &facts (new-space queue))\n" +
                      "".join(f"!(add-atom &facts ({' '.join(row)}))\n" for row in ordered) + body)
    snapshots = [p.read_bytes() for p in images]
    for lang in ("petta", "he"):
        cmd = [binary, "--lang", lang, "--profile", "extended"]
        answer = run([*cmd, memory])
        answer = answer[answer.index(b"(hit "):]
        for line in (b"(hit (r1))", b"(miss ())", b"(joined (s3))", b"(counted 515)",
                     b"(gone ())", b"(transfer ((report r1)))", b"(twice (again again))",
                     b"(after 516)", b"(survivor (again))"):
            assert line in answer, (lang, line, answer[:600])
        for path in images:
            out = run([*cmd, "--space-file", "facts", path, script])
            observed = out[out.index(b"(hit "):]
            assert observed == answer, (lang, path.name, observed[:600], answer[:600])
    assert snapshots == [p.read_bytes() for p in images]
    print(f"PASS: {len(images)} mapped inputs agree with the resident sequence in both dialects")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        check(Path(work), *(Path(p).resolve() for p in sys.argv[1:]))
