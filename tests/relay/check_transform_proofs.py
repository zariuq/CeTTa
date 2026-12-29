"""Replay across processes with just the generated Transform programs.

Strip the source-site metadata from a disposable library. Change
the checker's conclusion in that copy to show which program has authority.
"""
from argparse import ArgumentParser
import json
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]


def isolated_library(work, binary):
    lib = ROOT / "lib"
    out = work / "lib"
    (out / "relay").mkdir(parents=True)
    shutil.copy2(binary, work / "cetta")
    catalogue = lib / "relay/modules.metta"
    files = {k: v.split() for k, v in re.findall(
        r"^\(module (\S+) ([^()]*)", catalogue.read_text(), re.M)}
    pending, seen = ["article"], set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        for stem in files.get(name, [name]):
            source = lib / (stem + ".metta")
            shutil.copyfile(source, out / source.name)
            pending.extend(re.findall(r"^!\(import(?:-as)?! &self ([a-z0-9_-]+)[ )]",
                                      source.read_text(), re.M))
    # Install only the transitive module declarations used above.
    rows = [r for r in catalogue.read_text().splitlines()
            if r.startswith("(module ") and r.split()[1] in seen]
    assert len(rows) == len(seen) and all(r.endswith(")") for r in rows), rows
    (out / "relay/modules.metta").write_text("\n".join(rows) + "\n")
    return out / "relay_theories.metta"


def restrict(source, change):
    omitted = mutations = 0

    def block(match):
        nonlocal omitted, mutations
        keep = []
        for line in json.loads(match[2]).splitlines(keepends=True):
            assert not line.startswith(("(infer ", "(rewrite ", "(context ", "(family ", "(mode ", "(equation "))
            if line.startswith(("(rule-site ", "(law-site ", "(step-site ", "(focus-port ")):
                omitted += 1
                continue
            if (change and line.startswith('(transform "Initial" ') and
                    '("proof:Initial"' in line.split("(make ")[0]):
                assert '("Zero") ("Nat")' in line
                line = line.replace('("Zero") ("Nat")', '("Zero") ("Bool")')
                mutations += 1
            keep.append(line)
        return match[1] + json.dumps("".join(keep), ensure_ascii=False) + ")"

    text = re.sub(r'^(\(= \(theory:block [0-9]+\) )(".*")\)$', block, source, flags=re.M)
    assert omitted and bool(mutations) == change
    # "infer" is also an ordinary object judgment inside several goals.
    # Inspect top-level declarations only.
    for block in re.findall(r'(?m)^\(= \(theory:block [0-9]+\) (".*")\)$', text):
        assert not any(line.startswith(("(rule-site ", "(law-site ", "(step-site ", "(focus-port "))
                       for line in json.loads(block).splitlines())
    return text


def run(work, src):
    header = "!(import! &self theory)\n!(import! &self article)\n"
    result = subprocess.run([work / "cetta", "--quiet", "--lang", "relay", "-e", header + src],
                            cwd=work, text=True, capture_output=True, timeout=60)
    if result.returncode or result.stderr:
        raise AssertionError((result.returncode, result.stderr[:400]))
    return result.stdout.splitlines()


Q = "(has (proof:AtHome (proof:Initial Here)) zero Nat)"
BAD = Q.replace("zero Nat", "zero Bool")


def formation_choices(binary):
    source = """!(import! &self "lib/tcalc_gslt_proofs.metta")
!(collapse (gslt:choose-formation LNil))
!(collapse (gslt:choose-formation (LCons A LNil)))
!(collapse (gslt:choose-formation (LCons A (LCons B (LCons B LNil)))))"""
    for host in ("petta", "he"):
        proc = subprocess.run([binary, "--lang", host, "--profile", "extended", "-e", source],
                              cwd=ROOT, timeout=30, check=True, capture_output=True, text=True)
        replies = ["()", "(A)", "(A B B)"]
        want = ["true", *replies] if host == "petta" else ["[()]", *[f"[{r}]" for r in replies]]
        assert not proc.stderr and proc.stdout.splitlines() == want, (host, proc.stderr, proc.stdout)


def source_sites(binary, work):
    """The three readers identify the same source sites with no executable rows."""
    source = '''Module Sites { Theory Core() {
 Types { T; }
 Terms {
   A . |- "a" : T;
   B . |- "b" : T;
   C . |- "c" : T;
   Bind . ^x.p:[T -> T] |- "bind" p : T;
 }
 Equations { Eq . |- "B" = "C"; }
 Rewrites {
   Under : if P ~> Q then "Bind"(^x.P) ~> "Bind"(^x.Q);
   R . |- "A" ~> "B"; }
 Judgments { holds(T); }
 Inferences {
   Done . |- holds("A");
   Next . f:T -> T | fresh x:T in {with holds(x) in {holds(?f[x])}} |- holds("Bind"(^x.?f[x]));
 }
} }
'''
    path = work / "Sites.module"
    path.write_text(source)
    driver = f"""!(import! &self "lib/tcalc_gslt_proofs.metta")
!(import! &self "lib/gslt/interpretation/checker_signatures.metta")
!(import! &self "lib/gslt/interpretation/articles.metta")
!(article:load article:page {json.dumps(str(path))} "Core" LNil)"""
    tables = []
    for host in ("petta", "he", "relay"):
        if host == "relay":
            changed = [source, source.replace('= "C"', '= "A"'),
                       source.replace('~> "B"', '~> "C"'), source.replace('with holds(x)', 'with holds("A")')]
            code = '!(import! &self guest)\n' + '\n'.join(
                f'!(guest:declarations {json.dumps(s)} "Core")' for s in changed)
            profile = []
        else:
            code, profile = driver, ["--profile", "extended"]
        proc = subprocess.run([binary, "--lang", host, *profile, "-e", code],
                              cwd=ROOT, timeout=30, check=True, capture_output=True, text=True)
        assert not proc.stderr, (host, proc.stderr)
        rows = [json.JSONDecoder(strict=False).raw_decode(proc.stdout, m.end())[0]
                for m in re.finditer(r"\(Declarations 3 1 ", proc.stdout)]
        assert len(rows) == (4 if host == "relay" else 1), (host, proc.stdout[:300])
        tables.append(rows[0])
    assert len(set(tables)) == 1
    original = tables[0].splitlines()
    assert [r.strip("()").split()[0] for r in original] == [
        "native-binder", "result-sort", "result-sort", "result-sort", "result-sort",
        "congruence", "object-signature", "ports", "law-site", "focus-port", "step-site",
        "rule-site", "rule-site"]
    for field, update in zip(('(law-site "Eq" ', '(step-site "R" ', '(rule-site Next '), rows[1:], strict=True):
        changes = [(x, y) for x, y in zip(original, update.splitlines(), strict=True) if x != y]
        assert len(changes) == 1 and all(r.startswith(field) for r in changes[0]), changes


def check(binary, work):
    formation_choices(binary)
    source_sites(binary, work)
    target = isolated_library(work, binary)
    source = target.read_text()
    target.write_text(restrict(source, False))
    # A two-element expression alone does not introduce a binder.
    assert run(work, """
!(theory:field-at Dependent () (Arrow "Term" "Term") (quote (Bogus ("Zero"))))
!(theory:field-at Dependent () (Arrow "Term" "Term") (quote (x. x)))
!(theory:field-at Dependent () (Arrow "Term" "Term") (quote (x. y)))
""") == ["[Invalid]", "[(lam ^0)]", "[Invalid]"]
    [first, second, third, packet] = run(work, f"""
!(theory:check Dependent (quote (has zero Nat)) 5000)
!(article:certify Dependent (quote (has zero Nat)) 5000)
!(theory:check DependentProofs (quote {BAD}) 5000)
!(let (Evidence $n $q $p $t) (theory:shared DependentProofs (quote {Q}) 5000) $p)
""")
    assert [first, second, third] == [
        "[(Checked Dependent)]", f"[(Certified DependentProofs {Q})]", "[(NotDerived DependentProofs)]"]
    assert packet.startswith('[(QDag "') and packet.endswith('")]'), packet
    read = f"""!(bind! &wire (quote {packet[1:-1]}))
!(theory:replay DependentProofs (quote {Q}) &wire 5000)
!(theory:replay DependentProofs (quote {BAD}) &wire 5000)
!(theory:replay ExplicitPathsProofs (quote {Q}) &wire 5000)
!(theory:replay DependentProofs (quote {Q}) &wire 1)
!(theory:replay DependentProofs (quote {Q}) (QDag "invalid") 5000)
!(article:usage DependentProofs (quote {Q}) &wire 5000)
"""
    assert run(work, read) == [
        "[(Checked DependentProofs)]", "[(Rejected article)]", "[(Rejected article)]",
        "[(Pending replay)]", "[(Rejected article)]", "[(Rules (AtHome Initial))]"]
    # Send a receipt for a source judgment to an independent reader.
    # The inner annotation deliberately differs from the outer one.
    scoped = "(has (fn x Nat (fn y Bool x)) (Pi x Nat (Pi y Bool Nat)))"
    swapped = scoped.replace("Bool x)", "Bool y)")
    [packet2] = run(work, f"""
!(let (Derived $n $q $p)
  (theory:request Dependent (quote {scoped}) 60000 (Shared Discover)) $p)
""")
    assert packet2.startswith('[(QDag "') and packet2.endswith('")]'), packet2
    checks = run(work, f"""
!(bind! &wire (quote {packet2[1:-1]}))
!(theory:replay Dependent (quote {scoped}) &wire 60000)
!(theory:replay Dependent (quote {swapped}) &wire 60000)
!(theory:replay ExplicitPaths (quote {scoped}) &wire 60000)
!(let (Certified $page $full) (article:export Dependent (quote {scoped}) &wire 60000)
   (theory:check $page $full 60000))
""")
    # Both profiles import these typing rules. They independently check
    # the same witness, even though neither contains the other page.
    assert checks == ["[(Checked Dependent)]", "[(Rejected article)]",
                      "[(Checked ExplicitPaths)]", "[(Checked DependentProofs)]"], checks
    assert run(work, """
!(let* (($q (quote (checks (fn p (Id (Sort 0) Nat Nat) p)
          (Pi p (Id (Sort 0) Nat Nat) (Id (Sort 1) Nat Nat)))))
        ((Derived $name $claim $p) (theory:derive Dependent $q 150000)))
   (Local (theory:replay Dependent $q $p 150000)
          (theory:replay ExplicitPaths $q $p 150000)))
""") == ["[(Local (Checked Dependent) (Rejected article))]"]
    # A perfectly well-formed payload for a different conclusion is not a proof.
    forged = run(work, f"""
!(let $p (transform:pack (quote (ByProof DependentProofs (has ("proof:AtHome" ("proof:Initial" ("Here")))) (("Zero") ("Bool")))))
    (theory:replay DependentProofs (quote {BAD}) (QDag $p) 5000))
""")
    assert forged == ["[(Rejected article)]"]
    target.write_text(restrict(source, True))
    assert run(work, f"""
!(theory:check DependentProofs (quote {Q}) 5000)
!(theory:check DependentProofs (quote {BAD}) 5000)
!(theory:replay DependentProofs (quote {Q}) (quote {packet[1:-1]}) 5000)
!(article:certify Dependent (quote (has zero Nat)) 5000)
""") == ["[(NotDerived DependentProofs)]", "[(Checked DependentProofs)]",
        "[(Rejected article)]", "[(Rejected proof-term)]"]
    print("PASS: isolated Transform recording and replay, Q-DAG, receiver and conclusion mutations")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=ROOT / "cetta")
    with TemporaryDirectory() as work:
        check(cli.parse_args().binary.resolve(strict=True), Path(work))
