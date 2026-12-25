"""On random worlds, is every verdict also accepted as a proof?

Random programs in the class that relay_observed_evidence.metta covers: one
recursive program, type tests only at the top of a clause. Each verdict is
turned into declarations and given to Relay's type checker. It must accept,
and the verdict itself is compared with the values by check_library.py.

usage: python3 -B check_evidence.py [WORLDS] [SEED]
"""
import random
import re
import sys

import check_library as lib



class Single(lib.World):
    """One recursive program; at most one type test, at the top of a clause."""
    def __init__(self, k, rng):
        super().__init__(k, rng)
        f = f"f{k}"
        self.progs = {f: {}}
        for c, n in self.cons.items():
            def plain(depth):
                pick = rng.random()
                if n and pick < .25:
                    return ("part", rng.randrange(n))
                if n and pick < .7:
                    return ("call", f, rng.randrange(n))
                d = rng.choice([x for x, m in self.cons.items() if m == 0 or depth])
                return ("make", d, [plain(depth - 1) for _ in range(self.cons[d])])
            if n and rng.random() < .4:
                self.progs[f][c] = ("test", rng.choice(list(self.tests)), rng.randrange(n),
                                    plain(2), plain(2))
            else:
                self.progs[f][c] = plain(2)


if __name__ == "__main__":
    worlds = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 5)
    lib.random_source = rng
    counts = {}
    for k in range(worlds):
        w = Single(k, rng)
        text = ["""!(import! &self observed-types (is?))
!(import! &self observed-evidence (prove-subtype prove-typed))""", w.source()]
        asked = []
        for _ in range(3):
            s, t = w.random_type(2, False), w.random_type(2, False)
            f = f"f{k}" if rng.random() < .75 else None
            text.append(f"!(prove-typed (w{k}) {f} {lib.type_text(s)} {lib.type_text(t)})" if f
                        else f"!(prove-subtype (w{k}) {lib.type_text(s)} {lib.type_text(t)})")
            asked.append((f, s, t))
        lines = lib.run("\n".join(text) + "\n", len(asked), 60,
                        label=f"world {k}", incomplete=True)
        for line, (f, s, t) in zip(lines, asked):
            m = re.match(r"\[\(Checked (Proved|\(Refuted (.*)\)) \(Declarations \d+\)\)\]$", line)
            if not m:
                sys.exit(f"world {k}: not accepted: {line[:300]}")
            plain = "[(Always 0)]" if m.group(1) == "Proved" else f"[(Except {m.group(2)})]"
            kind = ("proof accepted; " if m.group(1) == "Proved" else "refutation accepted; ") + \
                lib.verdict_ok(plain, w, f, s, t)
            counts[kind] = counts.get(kind, 0) + 1
        if len(lines) < len(asked):
            counts["not answered in time"] = counts.get("not answered in time", 0) + len(asked) - len(lines)
    print(f"{worlds} random worlds, no verdict refused by the type checker:")
    for kind, n in sorted(counts.items(), key=lambda x: -x[1]):
        print(f"{n:5} {kind}")
