"""Create original small HOLTrace examples and separate requested tasks."""

from pathlib import Path
from term import A, B, Sort, arr, c, eq, lam, selfid, var, write_task
import string

alphabet = string.digits + string.ascii_uppercase[:22]


def fmt(x):
    assert x >= 0
    return (fmt(x // 32) if x >= 32 else "") + alphabet[x % 32]


def ref(x, n):
    assert 0 <= x < n
    if n - x <= 10:
        return "!@#$%^&*()"[n - x - 1]
    absolute = fmt(x)
    relative = "-" + fmt(n - x)
    return absolute if len(absolute) < len(relative) else relative


def join(tag, *parts):
    s = ""
    for arg in parts:
        if s and s[-1] in alphabet and arg and arg[0] in alphabet + " ":
            s += " "
        s += arg
    return tag + s


class Trace:
    def __init__(self):
        self.lines = ["HOLTrace 1"]
        self.y = {}
        self.t = {}
        self.h = 0
        self.a = 0

    def line(self, tag, *parts):
        self.lines.append(join(tag, *parts))

    def ty(self, T):
        if T not in self.y:
            if T.variable:
                self.line("a", T.name)
            else:
                ids = [self.ty(y) for y in T.params]
                self.line("b", fmt(len(ids)), *[ref(i, len(self.y)) for i in ids], T.name)
            self.y[T] = len(self.y)
        return self.y[T]

    def tm(self, e):
        if e not in self.t:
            if e.form in ("v", "c"):
                self.line("d" if e.form == "v" else "c", ref(self.ty(e.typ), len(self.y)), e.left)
            else:
                left, right = self.tm(e.left), self.tm(e.right)
                self.line(
                    "e" if e.form == "A" else "f",
                    ref(self.ty(e.typ), len(self.y)),
                    ref(left, len(self.t)),
                    ref(right, len(self.t)),
                )
            self.t[e] = len(self.t)
        return self.t[e]

    def trefs(self, *terms):
        ts = [self.tm(t) for t in terms]
        return [ref(i, len(self.t)) for i in ts]

    def inference(self, tag, e):
        self.line(tag, *self.trefs(e))

    def claim(self, goal, *assumptions):
        self.line("t", *self.trefs(*assumptions, goal))
        self.h += 1
        return self.h - 1

    def save(self, name, label="KEEP"):
        self.line("/", "!", label)
        Path("cases/" + name + ".50").write_text("\n".join(self.lines) + "\n")


def requested():
    t = arr(B, B, B)
    u, v = var("left", B), var("right", B)
    pick = c("pick", t)
    return [("GOAL", "KEEP", eq(pick, pick)), ("DEF", "pick", t, lam(u, v, u))]


def positive(case):
    doc = Trace()
    x, y = var("x", B), var("y", B)
    rhs = lam(x, y, y if case == "changed" else x)
    pick = c("pick", rhs.typ)
    defn = eq(var("pick", rhs.typ), rhs)
    doc.line("C", *doc.trefs(defn), "other" if case == "definition-name" else "pick")
    # A true statement in a different vocabulary, still labelled KEEP.
    value = rhs if case == "other-goal" else pick
    claim = eq(value, value)
    if case == "hypothesis":
        doc.inference("U", claim)
        doc.claim(claim, claim)
    elif case == "axiom":
        doc.inference("X", claim)
        doc.claim(claim)
    else:
        doc.inference("R", value)
        a = doc.claim(eq(rhs, rhs) if case == "false-first" else claim)
        b = doc.claim(claim)
        if case == "future":
            doc.line("V", fmt(doc.h), "!")
        else:
            doc.line("V", ref(b, doc.h), ref(b, doc.h))
        d = doc.claim(claim)
        doc.line("V", ref(a, doc.h), ref(d, doc.h))
        doc.claim(claim)
    doc.save(case, "ALT" if case == "rename" else "KEEP")


def typedef(case):
    trace = Trace()
    idfn = selfid("u")
    statement = eq(idfn, idfn)
    trace.inference("R", idfn)
    h = trace.claim(statement)
    pred = statement.left
    if case == "false-predicate":
        # Predicate at the same type with a different closed body.
        f = var("f", idfn.typ)
        pred = lam(f, eq(f, f))
    predid = trace.tm(pred)
    trace.line(
        "A",
        ref(trace.ty(idfn.typ), len(trace.y)),
        ref(predid, len(trace.t)),
        ref(h, trace.h),
        "]box]pack]unpack]" + ("A]" if case == "parameters" else ""),
    )
    trace.a += 1
    box = Sort("box")
    pack = c("pack", arr(idfn.typ, box))
    unpack = c("unpack", arr(box, idfn.typ))
    a = var("a", box)
    right = var("r", idfn.typ)
    trace.claim(eq(pack(unpack(a)), a))
    for _ in range(2):
        trace.line("D", ref(0, trace.a))
        trace.claim(eq(statement.left(right), eq(unpack(pack(right)), right)))
    ident = selfid("arg", box)
    trace.inference("R", ident)
    trace.claim(eq(ident, ident))
    trace.save(case, "BOX")


def box_task():
    ident = selfid("b", Sort("box"))
    rep = arr(B, B)
    ab = Sort("box")
    v = selfid("q")
    return [
        ("GOAL", "BOX", eq(ident, ident)),
        (
            "TYPE",
            "box",
            0,
            "pack",
            "unpack",
            arr(rep, ab),
            arr(ab, rep),
            c("=", arr(rep, rep, B))(v),
        ),
    ]


write_task("cases/pick.task", requested())
write_task("cases/box.task", box_task())
for (
    name
) in "good other-goal rename changed hypothesis axiom false-first future definition-name".split():
    positive(name)
for name in "box false-predicate parameters".split():
    typedef(name)
orig = Path("cases/good.50").read_text()
Path("cases/underflow.50").write_text(orig.replace("HOLTrace 1\n", "HOLTrace 1\nR!\n"))
Path("cases/odd.50").write_text(orig.replace("/!KEEP", "S!!\n/!KEEP"))
Path("cases/duplicate.50").write_text(orig + "/!KEEP\n")
Path("cases/bad-annotation.50").write_text(orig.replace("f$!@", "f%!@", 1))

Path("cases/dead-alias.50").write_text(orig.replace("V#!", "V!!", 1))
Path("cases/not-a-claim.50").write_text(orig.replace("R!\n", "", 1).replace("C!pick\n", "", 1))
Path("cases/malformed-final.50").write_text(orig.replace("/!KEEP", "/4KEEP", 1))
Path("cases/incomplete-pair.50").write_text(orig[:-1])


def rich(count):
    d = Trace()
    x = var("x", A)
    xb = var("x", B)
    yb = var("y", B)
    d.inference("R", x)
    a = d.claim(eq(x, x))
    a1, a2 = d.ty(A), d.ty(B)
    d.line("T", ref(a, d.h), ref(a1, len(d.y)), ref(a2, len(d.y)))
    b = d.claim(eq(xb, xb))
    d.line("S", ref(b, d.h), *d.trefs(xb, yb))
    e = d.claim(eq(yb, yb))
    d.line("F", *d.trefs(yb), ref(e, d.h))
    ident = lam(yb, yb)
    f = d.claim(eq(ident, ident))
    d.line("E", ref(f, d.h), ref(b, d.h))
    app = ident(xb)
    d.claim(eq(app, app))
    app = ident(yb)
    d.inference("B", app)
    bh = d.claim(eq(app, yb))
    d.inference("U", app)
    ua = d.claim(app, app)
    d.line("P", ref(bh, d.h), ref(ua, d.h))
    d.claim(yb, app)
    d.line("Z", ref(ua, d.h), ref(ua, d.h))
    d.claim(eq(app, app))
    name = c("pick", arr(B, B, B))
    defn = eq(var("pick", name.typ), lam(xb, yb, xb))
    d.line("C", *d.trefs(defn), "pick")
    d.inference("R", name)
    goal = eq(name, name)
    d.claim(goal)
    for i in range(count):
        d.line("V", "!", "!")
        d.claim(goal)
    d.save("rich" if count < 100 else "many")


rich(2)
rich(2048)


# The variable line is legal here but unused by the proof. Reference 32
# at count 43 is "10" or "-B" in length, so "-B" is required.
def spellings():
    def before_label(row, count=43):
        previous = sum(1 for line in orig.splitlines() if line.startswith(("a", "b")))
        assert count >= previous
        return orig.replace("/!KEEP", "b0bool\n" * (count - previous) + row + "\n/!KEEP")

    alternatives = {
        "canonical": before_label("d-B Q\nd-B  kept\nd0lower\nd!plain"),
        "canonical-large": before_label("d-B V", count=1035),
        "previous-absolute": orig.replace("R!", "R7", 1),
        "previous-negative": orig.replace("R!", "R-1", 1),
        "tie-absolute": before_label("d10 Q"),
        "longer-absolute": before_label("d100 V", count=1035),
        "longer-relative": before_label("d-1Babc"),
        "padded-arity": orig.replace("b0bool", "b00bool"),
        "padded-id": before_label("d00lower"),
        "padded-minus": before_label("d-0B Q"),
        "spurious-space": before_label("d0 lower"),
        "trailing-space": before_label("d-B "),
        "prooftrace-comma": orig + ",!!\n",
        "prooftrace-semicolon": orig + ";\n",
    }
    for case, source in alternatives.items():
        Path("cases", case + ".50").write_text(source)


spellings()
