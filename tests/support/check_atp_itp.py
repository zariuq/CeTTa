#!/usr/bin/env python3
"""Check Nil-style search, direct HOL Light replay and optional upstream proof exports."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
TEST = ROOT / "tests/atp/itp"
HOL = ROOT / "examples/atp/itp/hol_light"
sys.path.insert(0, str(ROOT / "tests/tcalc"))
sys.path.insert(0, str(TEST))
from guest_derivations import forms
from upstream import (CASES, checked, cross_inputs, mm_build, problem_source, upstream_megalodon)


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def run(binary, file):
    text = checked([binary, "--quiet", "--lang", "petta", "--profile", "extended", file], ROOT)
    out = forms(text)
    require(out and out[0] == "true", text[:240])
    return [x for x in out if x != "true"]


def local(binary):
    results = run(binary, TEST / "laws.metta")
    rows = {k: v for tag, k, v in results if tag == "Result"}
    require(len(rows) == len(results) == 17, results)
    for k in ("size", "quota", "linear", "twin", "occurs", "no-alias", "cyclic", "shared"):
        require(rows[k][0] == "NoProofWithin", k)
    require(rows["bad-root"] == "InvalidPolicy" and not rows["permits"], rows["permits"])
    for k, s, q in [("tree", 5, 1), ("self", 6, 1), ("congruent", 6, 2), ("empty", 1, 0)]:
        check_price(rows[k], s, q)
    for k, expected in (("productC", 13), ("productF", 13), ("repeated", 8)):
        require(rows[k][:2] == ("Checked", str(expected)), rows[k])
    require(rows["productC"][2] == rows["productF"][2], "different MM0 claims")
    print("PASS 17 search, charge, sharing and MM0 controls")


def check_price(result, size, rewrites):
    tag, d, q, (proof, _, _, last, steps) = result
    require((tag, proof) == ("Found", "Proof"), result)
    prices = {}
    seen = set()
    for step, i, n, action in steps:
        require(step == "Step" and i not in prices, i)
        op, *args = action
        seen.add(op)
        inputs = [x for x in args if isinstance(x, tuple) and x and x[0] == "Parent"]
        require(len(inputs) == {"Input": 0, "Delete": 1, "Factor": 1,
                                "EqFactor": 1, "Resolve": 2, "Super": 2}[op], action)
        costs = [prices[x[1]] for x in inputs]
        prices[i] = 1 + sum(a for a, _ in costs), int(op == "Super") + sum(b for _, b in costs)
    require(prices[last] == (int(d), int(q)) == (size, rewrites), result)
    if size == 6 and rewrites == 1:
        require("EqFactor" in seen, "missing equality factoring")


def ocaml(work, hol, archive):
    flags = checked(["make", "-s", "--no-print-directory", "BUILD=core", "ENABLE_LIB_PROLOG=0",
                     "--eval", "print-itp: ; @echo $(abspath $(EMBED_STATIC_LIB)) "
                     "$(abspath $(filter %libtcalc_guests.a,$(LDFLAGS)))", "print-itp"], ROOT)
    static, guests = flags.splitlines()[-1].split()
    if archive:
        static = str(archive)
    if not Path(static).is_file() or not Path(guests).is_file():
        raise FileNotFoundError("build the core embedding archive first")
    require(checked([hol, "-use-module"], work).strip() == "1", "HOL Light module build required")
    print(checked([hol, "-version"], work).strip())
    for name in ("bridge_stubs.c", "bridge.ml", "atp.ml", "super.ml", "interpret.ml"):
        shutil.copyfile(HOL / name, work / name)
    for name in ("direct.ml", "hosts.ml"):
        shutil.copyfile(TEST / name, work / name)
    inc = checked(["ocamlc", "-where"], work).strip()
    checked(["cc", "-O2", "-Wall", "-Wextra", "-Werror", "-fPIC",
             "-I", ROOT/"include", "-I", inc, "-c", "bridge_stubs.c"], work)
    checked(["ocamlopt", "-c", "bridge.ml"], work)
    checked([hol, "compile", "atp.ml", "super.ml", "interpret.ml", "direct.ml", "hosts.ml"], work)

    def exe(name, inputs):
        args = [hol, "link", "bridge.cmx", *(x+".cmx" for x in inputs), "bridge_stubs.o",
                static, guests]
        for lib in ("dl", "pthread", "m", "gmp"):
            args.extend(["-cclib", "-l"+lib])
        checked([*args, "-o", name], work)

    exe("direct", ["atp", "super", "direct"])
    exe("hosts", ["atp", "interpret", "hosts"])
    text = checked([work/"direct", ROOT, HOL/"search.metta"], work)
    for line in text.splitlines():
        if line.startswith(("SEARCH ", "BASELINE ", "PASS HOL")):
            print(line)
    require("PASS HOL" in text.splitlines(), "incomplete HOL Light tests")


def transfer(binary, work, mg, mm, compiler, host):
    requests, tools = cross_inputs(mg, mm, compiler, work)
    driver = work/"transfer.metta"
    imports = f'!(import! &self {json.dumps(str(TEST/"cross.metta"))})\n'
    if host:
        driver.write_text(imports + "".join(f"(= (cross:host {k}) (cross:query {v}))\n"
                                           for k, v in requests.items()))
        log = checked([work/"hosts", ROOT, driver], work)
        bundles = {}
        for line in log.splitlines():
            if line.startswith("BUNDLE "):
                _, name, elapsed, replay, article = line.split(" ", 4)
                (bundle,) = forms(article)
                require(name not in bundles, name)
                bundles[name] = bundle
                print(f"HOL {name} 3 interpretations in {replay}s after {elapsed}s for the source checks and search")
    else:
        driver.write_text(imports + "".join(f"!(cross:query {v})\n" for v in requests.values()))
        bundles = dict(zip(requests, run(binary, driver), strict=True))
    require(bundles.keys() == CASES.keys(), "missing cross-interpretation result")
    for name, result in bundles.items():
        tag, count, size, q, depth, admitted, dag, mg_proof = result
        require(tag == "Transfer" and int(size) <= CASES[name][2] and int(q) <= CASES[name][3], name)
        mm_build(mm, tools, work, name, dag)
        upstream_megalodon(mg, work, name, mg_proof)
        print(f"PASS {name} {count} MM0 declarations, {size} proof nodes, {q} rewrites, "
              f"{len(dag[1])} MM0 rows, {admitted} clauses")


HISTORY = [
    "binunion_idr", "add_nat_1_1_2", "mul_nat_1R", "exp_nat_1",
    "mul_SNo_oneL", "add_SNo_minus_R2", "add_SNo_minus_L2", "mul_SNo_zeroL",
    "add_SNo_minus_SNo_rinv", "mul_SNo_rotate_3_1", "add_SNo_0R",
]


def historical(binary, mg, work):
    text = (mg / "examples/form100/100thms_12.mg").read_text()
    name = "binintersect_com"
    first = work/(name+".mg")
    first.write_text(problem_source(text, name, before=name+"_Subq"))
    driver = work/"history-test.metta"
    program = [f'!(import! &self {json.dumps(str(TEST/"history.metta"))})',
               f'!(research:withhold {json.dumps(str(first))})']
    for label in HISTORY:
        path = work/(label+".mg")
        path.write_text(problem_source(text, label))
        program.append(f'!(research:run {json.dumps(str(path))} "{label}" '
                       '(congruence kbo negative 120 18) 3)')
    driver.write_text("\n".join(program)+"\n")
    first_result, *results = run(binary, driver)
    require(first_result[:2] == ("Withdrawn", "false"), "withdrawal did not invalidate the theorem")
    upstream_megalodon(mg, work, name, first_result[2])
    print("PASS intersection by both controllers, withdrawal and upstream replay")
    for label, row in zip(HISTORY, results, strict=True):
        tag, key, proposals, kept, answer = row
        require(tag == "Solved" and json.loads(key) == label and answer[0] == "Checked", label)
        _, size, q, _, _, nodes, article = answer
        require(int(size) <= 120 and int(q) <= 18, label)
        upstream_megalodon(mg, work, label, article)
        print(f"PASS {label} {kept}/{proposals} instances, {size} unfolded, {q} rewrites, {nodes} stored")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--hol", type=Path, help="module-enabled hol.sh")
    parser.add_argument("--archive", type=Path, help="core embedding library")
    parser.add_argument("--megalodon", type=Path, help="Megalodon root with bin/megalodon")
    parser.add_argument("--mm0", type=Path, help="MM0 root with examples/peano.mm1 and mm0-c/")
    parser.add_argument("--mm0-rs", type=Path, help="mm0-rs executable")
    args = parser.parse_args()
    if (args.mm0 or args.mm0_rs) and not (args.mm0 and args.mm0_rs and args.megalodon):
        parser.error("cross-checking needs --mm0, --mm0-rs and --megalodon")
    for key, path in vars(args).items():
        if isinstance(path, Path):
            setattr(args, key, path.resolve())
    local(args.binary)
    with tempfile.TemporaryDirectory(prefix="itp-") as directory:
        work = Path(directory)
        if args.hol:
            ocaml(work, args.hol, args.archive)
        if args.megalodon:
            historical(args.binary, args.megalodon, work)
        if args.mm0:
            transfer(args.binary, work, args.megalodon, args.mm0, args.mm0_rs, args.hol)


if __name__ == "__main__":
    main()
