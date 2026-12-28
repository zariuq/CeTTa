"""An inductive block has an order of issuance independent of the order of its records.

Every declared name below is fresh. Repeating a reference must not install
the referenced row twice or discard the prefix preceding the block.
"""

import json
import sys

import inductive_blocks as b
from check_kernel import declared_records, encode
from test_parallel_waves import assert_normal_check_parity, assert_parity


def document(earlier, change):
    """Both the family vector and each list of constructors consist of references."""
    doc = b.Library().need("True", "False")
    for i in range(5):
        ty = b.FALSE if earlier and i == 1 else b.const("True")
        doc.theorem("use" + str(i), ty, b.const("True.intro"))
    if change.startswith("one"):
        doc.family("Choice", b.TYPE, [("left", []), ("right", [])])
        rows = [json.loads(row) for row in declared_records(doc).splitlines()]
    else:
        doc.inductive([(f, b.TYPE, [(f + ".left", b.const(f)), (f + ".right", b.const(f))])
                       for f in ("Choice", "Alternative")])
        rows = list(map(json.loads, doc.lines))
        rows[0]["meta"]["format"]["version"] = "3.2.0"
        for row in rows:
            if "inductive" not in row:
                continue
            block = row["inductive"]
            for t, rec in zip(block["types"], block["recs"], strict=True):
                del t["isReflexive"]
                t.update(isImpredicative=False, isK=rec["k"], hasProjections=False, hasEta=False,
                         hasLargeElim=True)
    block = rows[-1]["inductive"]
    left, *others = block["types"]
    if change in ("one-duplicate", "pair-duplicate"):
        left["ctors"][1] = left["ctors"][0]
    elif change == "cross":
        others[0]["ctors"][0] = left["ctors"][1]
    elif change == "members":
        for t in block["types"]:
            t["all"][1] = t["all"][0]
    elif change == "reorder":
        for group in ("types", "ctors", "recs"):
            block[group].reverse()
    elif change == "swap":
        left["ctors"].reverse()
    elif change not in ("one", "pair"):
        raise ValueError(change)
    return encode(rows)


def main(cetta):
    valid = ("one", "pair", "reorder")
    cases = valid + ("one-duplicate", "pair-duplicate", "cross", "members", "swap")
    for earlier in (False, True):
        for case in cases:
            label = f"{case} with earlier error" if earlier else case
            data = document(earlier, case)
            accepted = not earlier and case in valid
            code = 0 if accepted else 1
            r = assert_parity(cetta, label, data, code, check_bucket10=True)
            assert_normal_check_parity(cetta, label, data, code)
            # True and False each issue one block. The prefix contains five
            # independent theorems. Only the first one precedes the early error.
            expected = 3 if earlier else 8 if accepted else 7
            attempted = "use1" if earlier else None if accepted else "Choice"
            if r.get("checked") != expected or r.get("attempted") != attempted:
                raise AssertionError((label, "wrong prefix", expected, attempted, r))
    print(f"PASS: {2 * len(cases)} inductive order and first-error comparisons")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(f"usage: {sys.argv[0]} CETTA")
    main(sys.argv[1])
