"""Test tiers: check within test within qualify, and no earlier gate dropped."""

from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent

# Every gate that `make check` or `make test` required before the tiers.
PREVIOUS = (ROOT / "tests/fixtures/previous_gates.txt").read_text().split()

# Gates that read external corpora or build Lean belong only to qualify.
QUALIFICATION_ONLY = (ROOT / "tests/fixtures/qualification_only.txt").read_text().split()


def main():
    database = subprocess.run(["make", "-rpn", "-f", "Makefile", "test-wire"], cwd=ROOT,
                              capture_output=True, text=True).stdout
    tiers = {}
    for name in ("check", "test", "qualify"):
        lines = [line for line in database.splitlines() if line.startswith(name + ":")]
        assert len(lines) == 1, f"{name}: expected one consolidated rule, found {len(lines)}"
        tiers[name] = lines[0].split(":", 1)[1].split()
    targets = set(re.findall(r"^(test-[a-z0-9-]+):", database, re.M))
    check, test, qualify = (set(tiers[n]) for n in ("check", "test", "qualify"))
    assert check <= test <= qualify, "tiers must nest: check within test within qualify"
    missing = sorted(set(PREVIOUS) - qualify)
    assert not missing, f"qualify lost previous gates: {missing}"
    orphans = sorted(targets - qualify)
    assert not orphans, f"gates outside every tier: {orphans}"
    heavy = sorted(check & set(QUALIFICATION_ONLY)) + sorted(test & set(QUALIFICATION_ONLY))
    assert not heavy, f"corpus or Lean gates outside qualify: {heavy}"
    dependencies = {}
    for line in database.splitlines():
        found = re.match(r'^([^\s:#=]+):(?:\s+(.*))?$', line)
        if found:
            dependencies.setdefault(found[1], set()).update((found[2] or '').split())
    for root in ('all', 'check', 'test'):
        pending, reached = [root], set()
        while pending:
            target = pending.pop()
            if target in reached:
                continue
            reached.add(target)
            pending.extend(dependencies.get(target, ()))
        forbidden = sorted(reached & set(QUALIFICATION_ONLY))
        assert not forbidden, f'{root} transitively requires developer qualification: {forbidden}'
    undefined = sorted(qualify - targets)
    assert not undefined, f"tiers name undefined gates: {undefined}"
    print(f"test tiers: check {len(check)}, test {len(test)}, qualify {len(qualify)} gates; "
          f"{len(PREVIOUS)} previous gates retained", flush=True)


if __name__ == "__main__":
    main()
