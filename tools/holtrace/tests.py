from pathlib import Path
import subprocess as sp
import itertools
from collections import Counter


def call(*args, expect=0):
    p = sp.run([str(x) for x in args], capture_output=True, text=True)
    assert p.returncode == expect, (args, expect, p.returncode, p.stdout, p.stderr)
    return p.stdout, p.stderr


def fields(line):
    return dict(word.split("=", 1) for word in line.split() if "=" in word)


cases = sorted(Path("cases").glob("*.50"))
malformed = {
    "underflow",
    "future",
    "incomplete-pair",
    "odd",
    "not-a-claim",
    "bad-annotation",
    "duplicate",
    "malformed-final",
    "definition-name",
    "parameters",
    "previous-absolute",
    "previous-negative",
    "tie-absolute",
    "longer-absolute",
    "longer-relative",
    "padded-arity",
    "padded-id",
    "padded-minus",
    "spurious-space",
    "trailing-space",
    "prooftrace-comma",
    "prooftrace-semicolon",
}
task = {
    "rename": "missing or duplicate target label",
    "changed": "wrong definition",
    "other-goal": "different final statement",
    "hypothesis": "extra hypothesis",
    "axiom": "unexpected axiom count",
}
valid = {"canonical", "canonical-large", "good", "dead-alias", "box", "many", "rich"}
separate = {"false-first", "false-predicate"}
assert {path.stem for path in cases} == malformed | task.keys() | valid | separate
count = Counter()
records = []
for src, mode, keep in itertools.product(cases, ["all", "final"], ["keep", "drop"]):
    case = src.stem
    out = Path("tmp/") / (case + "." + mode + "." + keep + ".holr")
    typ = "box" if case in ("box", "false-predicate", "parameters") else "pick"
    policy = "open" if case == "axiom" else "sealed"
    info, why = call(
        "bin/convert", src, out, mode, keep, policy, expect=3 if case in malformed else 0
    )
    if case in malformed:
        assert "conversion refused:" in why
        if case.startswith("prooftrace-"):
            assert "ProofTrace reconstruction metadata is unsupported" in why
        if case.startswith("previous-"):
            assert "expected single-character relative id" in why, why
        if case.startswith("longer-") or case == "tie-absolute":
            assert "noncanonical base32 reference" in why, why
        if case.startswith("padded-"):
            assert "leading zero" in why
        if case in {"spurious-space", "trailing-space"}:
            assert "unnecessary integer separator" in why
        count["conversion_refused"] += 1
        continue
    meta = fields(info)
    assert (int(meta["drops"]) > 0) == (keep == "drop"), (case, info)
    failed = (case == "false-first" and mode == "all") or case == "false-predicate"
    expected = 3 if failed else 4 if case in task else 0
    for chunk, budget in [(1, 1), (57, 11), (65536, 0)]:
        result, details = call(
            "bin/judge", "cases/" + typ + ".task", out, policy, chunk, budget, expect=expected
        )
        f = fields(result)
        if expected == 4:
            assert task[case] in details, (case, details)
        if expected == 3:
            assert f["replay"] == "failed" and f["state"] == "3"
        else:
            assert f["native"] == "1" and f["replay"] == "accepted" and f["emitted"] == "1"
            assert int(f["expectations"]) == int(meta["checked"]) + int(meta["witnesses"])
            assert int(meta["checked"]) == (int(meta["claims"]) if mode == "all" else 1)
            assert int(f["records"]) == int(meta["records"])
        if case == "axiom":
            v, _ = call("bin/judge", "cases/pick.task", out, "standard", chunk, budget, expect=3)
            assert fields(v)["state"] == "3"
            count["standard_rejects_axiom"] += 1
        if chunk == 1 and expected == 0:
            swapped = "box" if typ == "pick" else "pick"
            call("bin/judge", "cases/" + swapped + ".task", out, policy, chunk, budget, expect=4)
            count["swapped_refused"] += 1
        count[{0: "accepted", 3: "refused_replay", 4: "refused_task"}[expected]] += 1
        records.append(
            [
                case,
                mode,
                keep,
                chunk,
                budget,
                expected,
                out.stat().st_size,
                meta["records"],
                meta["checked"],
                meta["witnesses"],
                f["cpu"],
                f["wall"],
            ]
        )
Path("logs/small.tsv").write_text(
    "case\tmode\tlastUse\tchunk\tbudget\tcode\tbytes\trecords\tclaims\twitnesses\tcpu\twall\n"
    + "".join("\t".join(map(str, row)) + "\n" for row in records)
)
assert dict(count) == {
    "standard_rejects_axiom": 12,
    "refused_task": 60,
    "conversion_refused": 88,
    "swapped_refused": 30,
    "accepted": 90,
    "refused_replay": 18,
}
bad_task = Path("tmp/malformed.task")
box = Path("cases/box.task").read_bytes()
for changed in [
    box.replace(b"box\t0\t", b"box\tbad\t"),
    box + box,
    b"",
    box[:-1],
    box.replace(b"BOX", b"BOX\x00"),
]:
    assert changed != box
    bad_task.write_bytes(changed)
    _, why = call("bin/judge", bad_task, "tmp/box.all.keep.holr", "sealed", 16, 1, expect=2)
    assert "malformed task" in why
print("files", len(cases), dict(count), "malformed tasks refused", 5)
