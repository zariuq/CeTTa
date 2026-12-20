"""Write a fresh OpenTheory article from independently checked command occurrences."""

from pathlib import Path
import subprocess


class Article:
    def __init__(self, path, syntax):
        self.g = syntax
        self.stream = path.open("w")
        self.memo = {}
        self.next = 0
        self.pending_type = None
        self.write(6, "version")

    def write(self, *commands):
        for command in commands:
            self.stream.write(str(command) + "\n")

    def store(self, key, *, pop=False):
        self.memo[key] = self.next
        self.write(self.next, "def")
        self.next += 1
        if pop:
            self.write("pop")

    def reference(self, key):
        previous = self.memo.get(key)
        if previous is None:
            return False
        self.write(previous, "ref")
        return True

    def name(self, n):
        self.write('"' + self.g[n][1] + '"')

    def end_list(self, size):
        self.write("nil")
        for _ in range(size):
            self.write("cons")

    def sequence(self, data, emit):
        items = list(data)
        for t in items:
            emit(t)
        self.end_list(len(items))

    def operator(self, k):
        if not self.reference(("operator", k)):
            self.name(self.g.operator_names[k])
            self.write("typeOp")
            self.store(("operator", k))

    def symbol(self, k):
        if not self.reference(("symbol", k)):
            self.name(self.g.symbol_names[k])
            self.write("const")
            self.store(("symbol", k))

    def ty(self, t):
        if self.reference(("type", t)):
            return
        g = self.g
        kind, *args = g[t]
        if kind == "TVar":
            self.name(args[0])
            self.write("varType")
        else:
            if kind == "TyOp":
                self.operator(args[0])
                self.sequence(g.sequence(args[1], "MoreTypes"), self.ty)
            else:
                self.operator(kind)
                self.sequence(args, self.ty)
            self.write("opType")
        self.store(("type", t))

    def variable(self, x):
        if not self.reference(("variable", x)):
            kind, n, A = self.g[x]
            assert kind == "Var"
            self.name(n)
            self.ty(A)
            self.write("var")
            self.store(("variable", x))

    def term(self, occurrence):
        # A definition's provenance includes the spelling of its binders.
        # Use the source representative of the checked alpha-class.
        if self.reference(("term", occurrence)):
            return
        g = self.g
        t = g.atoms[occurrence]
        kind, *args = g[t]
        if kind == "Var":
            self.variable(t)
            self.write("varTerm")
        elif kind == "Apply":
            left, right = g.occurrences[occurrence]
            self.term(left)
            self.term(right)
            self.write("appTerm")
        elif kind == "Lambda":
            var, body = g.occurrences[occurrence]
            self.variable(g.atoms[var])
            self.term(body)
            self.write("absTerm")
        else:
            if kind == "Const":
                key, A = args
            elif kind == "Equal":
                key, A = "Eq", g("Fun", args[0], g("Fun", args[0], g.bool))
            else:
                assert kind == "Select"
                key, A = "Select", g("Fun", g("Fun", args[0], g.bool), args[0])
            self.symbol(key)
            self.ty(A)
            self.write("constTerm")
        self.store(("term", occurrence))

    def claim(self, event):
        conclusion, hypotheses, _ = event.source
        self.sequence(hypotheses, self.term)
        self.term(conclusion)

    def proof(self, i):
        if not self.reference(("theorem", i)):
            raise ValueError(f"unavailable theorem occurrence {i}")

    def mapping(self, pairs, key, value):
        count = next(pairs)
        for _ in range(count):
            key(next(pairs))
            value(next(pairs))
            self.end_list(2)
        self.end_list(count)

    def emit(self, event):
        g = self.g
        op, i, args = event.kind, event.address, event.arguments
        source = event.source[2]
        if op == "Export":
            self.proof(i)
            self.claim(event)
            self.write("thm")
            return
        if op in ("Import", "Axiom"):
            self.claim(event)
            self.write("axiom")
        elif op == "Define":
            k, _, _ = args
            self.name(g.symbol_names[k])
            self.term(source[1])
            self.write("defineConst")
            self.store(("theorem", i), pop=True)
            self.store(("symbol", k), pop=True)
            return
        elif op == "AbsRep":
            self.pending_type = event
            return
        elif op == "RepAbs":
            assert self.pending_type.arguments == args
            parent, k, a, r, ns = args
            self.name(g.operator_names[k])
            self.name(g.symbol_names[a])
            self.name(g.symbol_names[r])
            self.sequence(g.sequence(ns, "MoreVars"), self.name)
            self.proof(parent)
            self.write("defineTypeOp")
            for key in [
                ("theorem", i),
                ("theorem", self.pending_type.address),
                ("symbol", r),
                ("symbol", a),
                ("operator", k),
            ]:
                self.store(key, pop=True)
            self.pending_type = None
            return
        elif op in ("Refl", "Assume", "Beta"):
            self.term(source[0])
            self.write({"Refl": "refl", "Assume": "assume", "Beta": "betaConv"}[op])
        elif op in ("EqMp", "App", "Deduct"):
            self.proof(args[0])
            self.proof(args[1])
            self.write({"EqMp": "eqMp", "App": "appThm", "Deduct": "deductAntisym"}[op])
        elif op == "Abs":
            self.variable(args[0])
            self.proof(args[1])
            self.write("absThm")
        elif op == "Subst":
            parent, _, _ = args
            entries = iter(source[1:])
            self.mapping(entries, lambda x: self.name(g.names[x]), lambda x: self.ty(g.types[x]))
            self.mapping(entries, lambda x: self.variable(g.atoms[x]), self.term)
            self.end_list(2)
            self.proof(parent)
            self.write("subst")
        else:
            raise ValueError(f"cannot return instruction {op}")
        self.store(("theorem", i), pop=True)

    def close(self):
        if self.pending_type is not None:
            raise ValueError("type definition missing its second theorem")
        for index in range(self.next):
            self.write(index, "remove", "pop")
        self.stream.close()


def compare(poly, stock, originals, directory, *, linked=True):
    """Compare two extensions of the same checked import environment.

    Only regenerated articles populate the next environment. The original
    library has also been read independently before producing any receipts.
    """
    runner = directory / "compare.sml"
    runner.write_text(
        stock
        + ("\nval linkArticles = true;\n" if linked else "\nval linkArticles = false;\n")
        + """
local
  val report = TextIO.openOut "readback.tsv"
  fun read prior file = Article.fromTextFile
        {savable=false, import=prior, interpretation=Interpretation.natural, filename=file}
  fun published a = ThmSet.toList (Thms.thms (Article.thms a))
  fun same (x,y) = Thm.equal x y andalso SequentSet.equal (Thm.axioms x) (Thm.axioms y)
  fun next earlier current = if linkArticles then Article.union earlier current else Article.empty
  fun loop prior =
    case TextIO.inputLine TextIO.stdIn of
      NONE => ()
    | SOME s =>
        let val file = String.substring(s,0,size s - 1)
            val name = OS.Path.file file
            val original = read prior file
            val rebuilt = read prior name
            val xs = published original
            val ys = published rebuilt
            val () = if ListPair.allEq same (xs,ys) then ()
                     else raise Fail ("different exports or axiom support in " ^ name)
            val () = TextIO.output (report, name ^ "\\t" ^ Int.toString (length ys) ^ "\\n")
            val () = TextIO.flushOut report
        in loop (next prior rebuilt) end
in
  val () = loop Article.empty
  val () = TextIO.closeOut report
end;
"""
    )
    feed = "".join(str(path) + "\n" for path in originals)
    p = subprocess.run([poly, "--script", runner], cwd=directory, input=feed, text=True, capture_output=True)
    if p.returncode:
        raise ValueError((p.stdout + p.stderr)[-1800:])
    checks = [line.split("\t") for line in (directory / "readback.tsv").read_text().splitlines()]
    assert [name for name, _ in checks] == [Path(f).name for f in originals]
    return sum(int(n) for _, n in checks)
