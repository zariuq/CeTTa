"""Read statement-only prefixes and give exported proof terms to the original checkers."""
import json
from pathlib import Path
import re
import subprocess

LAWS = """
Theorem megalodon_eq_refl : forall x:set, x = x.
exact (fun x Q h => h).
Qed.
Theorem megalodon_eq_sym : forall x y:set, x = y -> y = x.
exact (fun x y H Q h => H (fun a b:set => Q b a) h).
Qed.
Theorem megalodon_eq_mp : forall P:set->prop, forall x y:set, x = y -> P y -> P x.
exact (fun P x y H h => H (fun a b:set => P b) h).
Qed.
Theorem megalodon_eq_trans : forall x y z:set, x = y -> y = z -> x = z.
exact (fun x y z p q => megalodon_eq_mp (fun u:set => u = z) x y p q).
Qed.
"""


def exact_term(article):
    tag, proof, refs = article
    if tag != 'Article':
        raise ValueError(tag)
    names = {json.loads(k): json.loads(v) for k, v in refs}
    for law in ('megalodon_eq_mp', 'megalodon_eq_sym', 'megalodon_eq_refl', 'megalodon_eq_trans'):
        names[law] = law
    if any(not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_']*", v) for v in names.values()):
        raise ValueError("unprintable source name")

    def index(k, depth):
        n = int(k)
        if not 0 <= n < depth:
            raise ValueError("invalid scope")
        return depth - n - 1

    def write(x, v, h):
        match x:
            case ('Tm.db', k):
                return f"u{index(k, v)}"
            case ('Pf.hyp', k):
                return f"h{index(k, h)}"
            case ('Tm.named' | 'Pf.known', name):
                return names[json.loads(name)]
            case ('Tm.app', ('Tm.app', ('Tm.typeApp', eq, ('Tp.base', '0')), a), b) if write(eq, v, h) == 'eq':
                return f"({write(a, v, h)} = {write(b, v, h)})"
            case ('Pf.termApp' | 'Pf.proofApp' | 'Tm.app', a, b):
                return f"({write(a, v, h)} {write(b, v, h)})"
            case ('Pf.termLam' | 'Tm.lam', ('Tp.base', '0'), b):
                return f"(fun u{v}:set => {write(b, v+1, h)})"
            case ('Pf.proofLam', a, b):
                return f"(fun h{h}:{write(a, v, h)} => {write(b, v, h+1)})"
            case ('Tm.all', ('Tp.base', '0'), b):
                return f"(forall u{v}:set, {write(b, v+1, h)})"
            case ('Tm.imp', a, b):
                return f"({write(a, v, h)} -> {write(b, v, h)})"
            case _:
                raise ValueError(x)
    return write(proof, 0, 0)

def source_replay(prefix, term):
    return prefix + LAWS + f"\nTheorem SearchReplay : TargetForSearch.\nexact {term}.\nQed.\n"

def problem_source(text, name, before=None, proposition=None):
    """The statement is a definition of type prop. No theorem is admitted."""
    if proposition is None:
        match = re.search(r"^Theorem " + re.escape(name) + r"\s*:\s*([^.]+)\.", text, re.M)
        if not match:
            raise ValueError(f"cannot identify {name}")
        proposition = match[1].strip()
    cut = re.search(r"^Theorem " + re.escape(before or name) + r"\s*:", text, re.M)
    if cut is None:
        raise ValueError(f"cannot find the prefix for {name}")
    prefix = text[:cut.start()]
    scopes = []
    for op, label in re.findall(r"^(Section|End) ([\w']+)\.", prefix, re.M):
        if op == "Section":
            scopes.append(label)
        elif scopes.pop() != label:
            raise ValueError("unbalanced sections")
    end = "".join(f"End {x}.\n" for x in reversed(scopes))
    return prefix + "Definition TargetForSearch:prop := " + proposition + ".\n" + end

ARITHMETIC = [
    ("atpRefl", "a", (), "a = a", "eqid"),
    ("atpSym", "a b", ("a = b",), "b = a", "eqcom"),
    ("atpTrans", "a b c", ("a = b", "b = c"), "a = c", "eqtr"),
    ("atpSuc", "a b", ("a = b",), "suc a = suc b", "suceq"),
    ("atpAdd", "a b c d", ("a = b", "c = d"), "a + c = b + d", "addeq"),
    ("atpMul", "a b c d", ("a = b", "c = d"), "a * c = b * d", "muleq"),
]

EXPOSE = {
    "add01": ("a", "0 + a = a"), "addS1": ("a b", "suc a + b = suc (a + b)"),
    "addcom": ("a b", "a + b = b + a"), "addass": ("a b c", "(a + b) + c = a + (b + c)"),
    "mul01": ("a", "0 * a = 0"), "mulcom": ("a b", "a * b = b * a"),
    "mul12": ("a", "a * 1 = a"), "muladd": ("a b c", "a * (b + c) = a * b + a * c"),
    "mulass": ("a b c", "(a * b) * c = a * (b * c)"),
}


def declarations(name, args, prems, claim, rule):
    statement = f"theorem {name} ({args}: nat)"
    hyps = [f"h{i}" for i in range(len(prems))]
    ps = "".join(f" (h{i}: $ {p} $)" for i, p in enumerate(prems))
    clauses = "".join(f"$ {p} $ > " for p in prems)
    proof = "(" + " ".join([rule, *hyps]) + ")" if hyps else rule
    return (f"{statement}: {clauses}$ {claim} $;\n",
            f"pub {statement}{ps}: $ {claim} $ = '{proof};\n")


def prefix(mm, before):
    source = (mm/"examples/peano.mm1").read_text().split(f"\ntheorem {before}:", 1)
    if len(source) != 2:
        raise ValueError(before)
    body = source[0] + "\n"
    spec = (mm/"examples/peano.mm0").read_text()
    spec = spec[:re.search(r"^axiom mulS .*;", spec, re.M).end()] + "\n"
    helpers = ARITHMETIC + [("export_"+name, args, (), formula, name)
                      for name,(args,formula) in EXPOSE.items() if f"\ntheorem {name}:" in body]
    for ds, db in (declarations(*decl) for decl in helpers):
        spec += ds
        body += db
    return spec, body

def nat_term(t):
    if isinstance(t, str):
        return {"X":"a", "Y":"b", "Z":"c"}[t]
    op, *args = t
    if op in ("d0", "d1") and not args:
        return op[-1]
    if op == "suc":
        return "(suc " + nat_term(args[0]) + ")"
    name = {"add":"+", "mul":"*"}[op]
    return f"({nat_term(args[0])} {name} {nat_term(args[1])})"


def natural_proof(article):
    tag, rows, last = article
    if tag != 'Article':
        raise ValueError(tag)
    stack = {}
    for typ, i, (head, name, args), parents in rows:
        if typ != 'Mm0Row' or head != 'thm' or i in stack:
            raise ValueError((head, i))
        if not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", name):
            raise ValueError(name)
        ps = [stack[x] for x in parents]
        terms = [f"$ {nat_term(t)} $" for t in args]
        stack[i] = "(! " + " ".join((name,*terms,*ps)) + ")"
    return stack[last]

def interpretation(symbols, imports, actions):
    bindings = [f"(Variable {name} (Tm.db {i}) (Invoke (Local {i}) () ()))"
                for i, name in enumerate("ZYX")]
    bindings += [f'(Operation {op} "{target}" (Closed "{carrier}"))'
                 for op, target, carrier in symbols]
    bindings += [f'(Import "{lemma}")' for lemma in imports + [c for _, _, c in symbols]]
    bindings += ["(Action atpRefl Refl)", "(Action atpSym Sym)", "(Action atpTrans Trans)"]
    bindings += [f"(Action atp{op.title()} (Cong {op}))" for op, _, _ in symbols]
    return "(" + " ".join(bindings + actions) + ")"


def footprint(goal):
    if goal == 'addmul':
        return ("mul_nat_asso", "forall x y z, nat_p x -> nat_p y -> nat_p z -> "
                "(x+y)*z = x*z + y*z", natural_interpretation())
    op = goal[:3]
    suf = "3_0_1" if goal.endswith("lass") else "3b_1_2"
    operator = f"{op}_SNo"
    assoc = operator + "_assoc"
    comm = operator + "_com"
    return (comm + "_" + suf, None, interpretation(
        [(op, operator, f"SNo_{op}_SNo")], [comm, assoc],
        [f'(Action export_{op}ass (Backward "{assoc}"))',
         f'(Action export_{op}com (Forward "{comm}"))']))


def natural_interpretation():
    return interpretation([("mul","mul_nat","mul_nat_p"), ("add","add_nat","add_nat_p")],
        ["mul_nat_com", "mul_add_nat_distrL"],
        ['(Action export_mulcom (Forward "mul_nat_com"))',
         '(Action export_muladd (Forward "mul_add_nat_distrL"))'])


def checked(argv, work, **kw):
    result = subprocess.run(argv, cwd=work, text=True, capture_output=True, **kw)
    if result.returncode:
        raise RuntimeError(f"{Path(argv[0]).name} failed\n{result.stdout[-850:]}\n{result.stderr[-850:]}")
    return result.stdout


def upstream_megalodon(mg, work, name, article):
    path = work / (name + ".mg")
    text = source_replay(path.read_text(), exact_term(article))
    exact = work / (name + ".exact.mg")
    exact.write_text(text)
    checked([mg/"bin/megalodon", exact], work)


def mm_build(mm, tools, work, name, article=None):
    """Expose already proved results in temporary, matching specification and proof files."""
    spec, source = prefix(mm, name)
    if article is not None:
        original = (mm/"examples/peano.mm1").read_text()
        formula = re.search(r"^theorem " + name + r": \$ ([^$]+) \$", original, re.M)[1]
        decl = f"theorem recomputed (a b c: nat): $ {formula} $"
        spec += decl + ";\n"
        source += f"pub {decl} = '{natural_proof(article)};\n"
    compiler, verifier = tools
    path = work / name
    path.with_suffix(".mm0").write_text(spec)
    path.with_suffix(".mm1").write_text(source)
    checked([compiler, "compile", "-s", "-W", name+".mm1", name+".mmb"], work)
    checked([verifier, name+".mmb"], work, input=spec)


# A right- and left-associated exchange law for each operation and a
# distributive law. The goal read by the host is pinned by the original
# formula in the independent MM1 export.
CASES = {
    "mullass": ("(eq (mul X (mul Y Z)) (mul Y (mul X Z)))", "export_mulass export_mulcom", 8, 3),
    "mulrass": ("(eq (mul (mul X Y) Z) (mul (mul X Z) Y))", "export_mulass export_mulcom", 8, 3),
    "addlass": ("(eq (add X (add Y Z)) (add Y (add X Z)))", "export_addass export_addcom", 8, 3),
    "addrass": ("(eq (add (add X Y) Z) (add (add X Z) Y))", "export_addass export_addcom", 8, 3),
    "addmul": ("(eq (mul (add X Y) Z) (add (mul X Z) (mul Y Z)))", "export_mulcom export_muladd", 10, 4),
}


def cross_inputs(mg, mm, compiler, work):
    text = (mg/"examples/form100/100thms_12.mg").read_text()
    verifier = work/"mm0-c"
    checked(["cc", "-O2", mm/"mm0-c/main.c", "-o", verifier], work)
    tools = compiler, verifier
    queries = {}
    for case, (claim, names, n, q) in CASES.items():
        name, statement, vocabulary = footprint(case)
        (work/(case+".mg")).write_text(problem_source(text, name, proposition=statement))
        mm_build(mm, tools, work, case)
        files = " ".join(json.dumps(str(work/(case+ext))) for ext in (".mmb", ".mm0", ".mg"))
        queries[case] = f"(Experiment {files} ({names}) {claim} {n} {q} {vocabulary})"
    return queries, tools
