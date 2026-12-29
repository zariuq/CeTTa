"""Modules: whose names are whose, what an import gives and what it refuses."""
import argparse
from pathlib import Path
import random
import re
import resource
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent / "modules"
sys.path.insert(0, str(HERE.parents[1] / "tmetta"))
from check import bag


def run(binary, folder, source, *options):
    """The lines a program prints, its errors and its exit status."""
    if options:
        done = subprocess.run([binary, "--lang", "relay", "--quiet", *options], input=source, cwd=folder,
                              text=True, capture_output=True, timeout=90)
    else:
        (folder / "program.metta").write_text(source)
        done = subprocess.run([binary, "--lang", "relay", "--quiet", "program.metta"], cwd=folder,
                              text=True, capture_output=True, timeout=90)
    return done.stdout.splitlines(), done.stderr.splitlines(), done.returncode


def need(label, got, expected):
    if got != expected:
        raise AssertionError(f"{label}\n  got      {got}\n  expected {expected}")


# What is refused: the program, and the reason it is given.
HOOKS = "!(import! &self hooks)\n"
REFUSED = [
    # Another module's name is not defined, declared or ordered here.
    (HOOKS + "(= (hooks:ask 1) mine)", "(Error (= (hooks::ask 1) mine) (ModuleOwnsName hooks::ask))"),
    (HOOKS + "(: hooks:ask (-> Number Number))",
     "(Error (: hooks::ask (-> Number Number)) (ModuleOwnsName hooks::ask))"),
    (HOOKS + "(: (Strategy hooks:ask) (seq fn))",
     "(Error (: (Strategy hooks::ask) (seq fn)) (ModuleOwnsName hooks::ask))"),
    (HOOKS + "(= ((hooks:ask $x) $y) mine)",
     "(Error (= ((hooks::ask $x) $y) mine) (ModuleOwnsName hooks::ask))"),
    (HOOKS + "!(add-atom &self (= (hooks:ask 1) mine))",
     "(Error (add-atom &self (= (hooks::ask 1) mine)) (ModuleOwnsName hooks::ask))"),
    (HOOKS + "!(let $d (quote (= (hooks:ask 1) mine)) (add-atom &self $d))",
     "(Error (add-atom &self (= (hooks::ask 1) mine)) (ModuleOwnsName hooks::ask))"),
    ("(= (hooks::ask 1) mine)\n" + HOOKS, "(Error (import! &self hooks) (ModuleOwnsName hooks::ask))"),
    ("!(import-as! &self scopes s)\n(: mine (AbtSignature s:Abs (Fields body) Bind0))",
     "(Error (: mine (AbtSignature scopes::Abs (Fields body) Bind0)) (ModuleOwnsName scopes::Abs))"),
    ("!(import-as! &self boxes b)\n!(bind! b:&store 5)",
     "(Error (bind! boxes::&store 5) (ModuleOwnsName boxes::&store))"),
    # A word has one meaning in a text.
    ("!(import! &self hooks (ask))\n(= (ask 5) mine)", "(Error (= (hooks::ask 5) mine) (ModuleOwnsName hooks::ask))"),
    ("(= (ask 5) mine)\n!(import! &self hooks (ask))", "(Error (import! &self hooks (ask)) (AmbiguousName ask))"),
    ("(: ask Question)\n!(import! &self hooks (ask))", "(Error (import! &self hooks (ask)) (AmbiguousName ask))"),
    ("(: hooks::ask Question)\n" + HOOKS, "(Error (import! &self hooks) (ModuleOwnsName hooks::ask))"),
    ("!(import! &self boxes (use))\n!(import-as! &self shapes s)\n!(import! &self other (use))",
     "(Error (import! &self other (use)) (AmbiguousName use))"),
    ("!(import-as! &self hooks h)\n!(import-as! &self other h)", "(AmbiguousName h:ask)"),
    # An import gives what the module has, and says so when it has not.
    ("!(import! &self hooks (secret))", "(Error (import! &self hooks (secret)) (NotInModule hooks secret))"),
    ("!(import! &self hooks (count))", "(Error (import! &self hooks (count)) (NotInModule hooks count))"),
    ("!(import! &self hooks ask)", "(Error (import! &self hooks ask) ExpectedNames)"),
    ("!(import! &self fs (read))", "(Error (import! &self fs (read)) (NotInModule fs read))"),
    # A module that is wrong gives nothing.
    ("!(import! &self ring)", "(Error (import! &self ring) (ModuleImportCycle ring))"),
    ("!(import! &self doubled)", "(Error (import! &self doubled) (ModuleNamesTwoThings doubled x))"),
    ("!(import! &self arithmetic)",
     "(Error (import! &self arithmetic) (ModuleDefinesOperation arithmetic size-atom))"),
    ("!(import! &self careless)",
     "(Error (add-atom &self (= (surprise) 1)) (UndeclaredName careless surprise))"),
    ("!(import! &self lost)", "(Error (import! &self lost) (ModuleFileMissing lost nowhere))"),
    ("!(import! &self promises)", "(Error (import! &self promises) (NotInModule promises absent))"),
    # The files of a module are not imported one by one.
    ("!(import! &self area)", "(Error (import! &self area) (PartOfModule shapes))"),
    ("!(import! &self relay_sets)", "(Error (import! &self relay_sets) (PartOfModule set))"),
    # What a text includes is read as if it stood there.
    ("!(include nowhere)", "(Error (include nowhere) Failed to resolve module nowhere)"),
    (HOOKS + "!(include breaks)", "(Error (= (hooks::ask 1) mine) (ModuleOwnsName hooks::ask))"),
    ("!(import! &self muddle)", "(Error (import-as! &self other b) (AmbiguousName b:use))"),
]
# A session goes on after a refusal: it finds nothing of what was refused.
LEFT = [
    ("ring", ["!(ring:x)", "!(chain:x)", "!(ring::x)"], ["[(ring:x)]", "[(chain:x)]", "[(ring::x)]"]),
    ("doubled", ["!(doubled:x)", "!(x)"], ["[(doubled:x)]", "[(x)]"]),
    ("careless", ["!(surprise)", "!(careless:surprise)"], ["[(surprise)]", "[(careless:surprise)]"]),
]
# The same two statements in the other notations.
NOTATIONS = {
    "indent": "import!(&self, shapes)\nshapes:area(shapes:square(3))\n",
    "spoken": "ask call import! with &self shapes end\n"
              "ask call shapes:area with call shapes:square with 3 end end\n",
    "atoms": '(run ((sym "import!") (sym "&self") (sym "shapes")))\n'
             '(run ((sym "shapes:area") ((sym "shapes:square") (gnd "3"))))\n',
}


EXAMPLE = HERE.parents[2] / "examples/relay/imports.metta"
EXPECTED = ["[mine]", "[2]", "[(2 1 0)]", "[(cl:append (a) (b))]", "[((back s0) (go s1))]", "[True]"]


def programs(binary):
    answers = {path.with_suffix(".metta"): path.read_text().splitlines() for path in HERE.glob("*.out")}
    for path, expected in sorted({**answers, EXAMPLE: EXPECTED}.items()):
        done = subprocess.run([binary, "--lang", "relay", "--quiet", path], text=True,
                              capture_output=True, timeout=90)
        need(path.name, (done.stdout.splitlines(), done.stderr, done.returncode), (expected, "", 0))


def refusals(binary, folder):
    (folder / "other.metta").write_text("(= (use $x) other)\n(= (ask $x) other)\n")
    (folder / "promises.metta").write_text("(= (promises:kept) 1)\n")
    (folder / "lost_one.metta").write_text("(= (lost:x) 1)\n")
    (folder / "breaks.metta").write_text("(= (hooks:ask 1) mine)\n")
    (folder / "muddle.metta").write_text("!(import-as! &self boxes b)\n!(import-as! &self other b)\n")
    with (folder / "modules.metta").open("a") as modules:
        modules.write("""(module lost lost_one nowhere)
(module promises promises (exports kept absent))
(module muddle muddle)
""")
    for source, reason in REFUSED:
        out, err, _ = run(binary, folder, source + "\n!(reached)\n")
        need(source, reason in (out + err)[-1] and "[(reached)]" not in out, True)
    for name, source in NOTATIONS.items():
        need(name, run(binary, folder, source, "--syntax", name, "--repl"), (["[9]"], [], 0))
    for name, asked, unknown in LEFT:
        out, err, _ = run(binary, folder, "\n".join([f"!(import! &self {name})", *asked]) + "\n", "--repl")
        need(name + " in a session", out[1:], unknown)


# What a program may say about the words that places.metta only writes.
ABOUT = {
    "nothing": "",
    "equations": """(= (box) none)
(= (box $x) (opened $x))
(= (box $x $y $z) (opened $x $y $z))
(= (seen $x) (mine $x))
(= (pair $x $y) (mine $x $y))
(= (took $x) (mine $x))
""",
    "types": "(: box (-> String String))\n(: seen (-> String String))\n",
    "orders": """(: box (AbtSignature box (Fields first) Bind0))
(: (Strategy box) (seq))
(: seen (AbtSignature seen (Fields first) Bind0))
(: (Strategy seen) (seq))
""",
    "every head": """(= ($f) (mine $f))
(= ($f $x) (mine $f $x))
(= ($f $x $y) (mine $f $x $y))
""",
}


def places(binary, folder):
    """What a program says about a word changes no answer of a library that
    writes it, wherever the library does."""
    names = re.findall(r"^\(= \((at:[^ )]+)\)", (folder / "places.metta").read_text(), re.M)
    asked = "!(import-as! &self places at)\n{}" + "".join(f"!({name})\n" for name in names)
    answers = {about: run(binary, folder, asked.format(text)) for about, text in ABOUT.items()}
    out, err, status = answers["nothing"]
    need("places", (len(out), err, status), (len(names), [], 0))
    need("a tag is data", dict(zip(names, out))["at:let*"], "[(box ((box 1) (box 2)))]")
    for about, got in answers.items():
        for name, expected, found in zip(names, out, got[0] + [""] * len(names)):
            need(f"{name} beside {about}", found, expected)


def nested(binary, folder):
    """A statement may be nested deeper than the C stack."""
    source = "!(import! &self visits)\n{}!(count (collapse (match &self (Kept $x) found)))\n"
    for word in ("here", "visits:here"):
        fact = "(Kept " + "(next " * 200000 + word + ")" * 200001 + "\n"
        need(f"{word}, deep inside", run(binary, folder, source.format(fact)), (["[1]"], [], 0))


# What a program adds and removes while it runs, and what it is asked.
STATEMENTS = """(= (f $x) (one $x))
(= (f 0) zero)
(= ($any end) any)
(= ((g $x) $y) ($y $x))
(= (h $x) (f (f $x)))
(= (hooks:rule 1) extra)
(: f (-> Atom Atom))
(: g (-> Atom Atom))
(: next (Pi Nat Nat))
(= (next $n) (succ $n))
(: two (Definition Nat (succ (succ zero))))
(: three (Definition Nat (succ (Ref two))))
(: Side (Inductive 0 (Sort 0) (Constructors (left Side) (right Side))))
(: ties (AbtSignature Tie (Fields body) (Bind1 body)))
(: (Strategy Both) (seq b))
(Fact 1)""".splitlines()
LINKS = ["(import! &self colours)", "(import-as! &self tied t)", "(import! &self visits)"]
# The first two may have no answer, which ends an evaluation.
QUESTIONS = """(next zero)
(next True)
(f 0)
(f (+ 1 1))
(f end)
((g 1) pair)
(h 0)
(hooks:ask 1)
(Both (f 0) (+ 1 1))
(let $f (t:deep) (App $f 5))
(t:Couple (f 0) (+ 1 1))
(visits:here)
(type:normal (Ref three))
(type:infer (Ref two))
(type:infer left)
(type:infer colours:red)
(type:declarations)
(match &self (Fact $x) $x)""".splitlines()


def revised(binary, folder):
    """A program that was changed answers like one that was written so."""
    (folder / "tied.metta").write_text("""(= (deep) (quote (Lam (Tie (idx 0)))))
(: couple (AbtSignature Couple (Fields first second) Bind0))
(: (Strategy Couple) (seq second))
""")
    asked = "!(asked)\n" + "".join(f"!{question}\n" for question in QUESTIONS)
    for seed in range(60):
        rng = random.Random(seed)
        # Each line is one evaluation, which may make several changes.
        written, links, lines = [], [], [[]]
        for _ in range(rng.randrange(4, 24)):
            choice, absent = rng.random(), [s for s in STATEMENTS if s not in written]
            if choice < .12 and len(links) < len(LINKS):
                links.append(rng.choice([link for link in LINKS if link not in links]))
                lines += [[links[-1]], []]
            elif written and (choice < .4 or not absent):
                lines[-1].append(f"(remove-atom &self (quote {written.pop(rng.randrange(len(written)))}))")
            else:
                written.append(rng.choice(absent))
                lines[-1].append(f"(add-atom &self (quote {written[-1]}))")
            if rng.random() < .8:
                lines[-1].append(f"(collapse {rng.choice(QUESTIONS[2:])})")
            if rng.random() < .4:
                lines.append([])
        start = HOOKS + "(: both (AbtSignature Both (Fields a b) Bind0))\n"
        changed = start
        for line in lines:
            steps = "".join(f"(let $x{i} {step} " for i, step in enumerate(line))
            changed += f"!{line[0]}\n" if line and line[0] in links else f"!{steps}(){')' * len(line)}\n"
        text = start + "".join(f"!{link}\n" for link in links) + "".join(s + "\n" for s in written)
        # A session goes on after an error.
        got, expected = (run(binary, folder, source + asked, "--repl")[0] for source in (changed, text))
        need(f"program {seed}\n{changed}\nwritten as\n{text}",
             *(list(map(bag, out[out.index("[(asked)]") + 1:])) for out in (got, expected)))


def defaults(binary, folder):
    """Resolve the default only in the calling space, at the requested arity."""
    for name in ("size", "count", "search", "run", "emit", "force", "delay", "propose",
                 "preview", "collapse", "reify", "reflect", "superpose", "eval", "serialize",
                 "is-empty", "empty?", "get-type", "get-metatype", "copy_term"):
        source = f"(= ({name} $x) (mine $x))\n!({name} (+ 3 4))\n!({name} (quote (+ 3 4)))"
        need(name, run(binary, folder, source), (["[(mine 7)]", "[(mine (+ 3 4))]"], [], 0))
    for name in ("check", "new", "take", "commit", "unify"):
        source = f"(= ({name} $x $y) (mine $x $y))\n!(let $v 4 ({name} $v (+ $v 2)))"
        need(name, run(binary, folder, source), (["[(mine 4 6)]"], [], 0))
    (folder / "units.metta").write_text("(= (size $x) (unit $x))\n(= (ask $x) (size $x))\n")
    source = """
        !(import! &self relay)
        !(import! &self units)
        (= (measure $arg) (size $arg))
        !(measure (collapse (amb 1 2)))
        !(add-atom &self (= (size nil) mine))
        !(measure nil)
        !(units:ask nil)
        !(remove-atom &self (= (size nil) mine))
        !(measure (collapse (amb 1 2)))
        !(let $_ (add-atom &self (= (size nil) after)) (size nil))
        !(let $s (new-space) (let $_ (add-atom $s (= (size nil) there))
           (Pair (in $s (size nil)) (size nil))))
        (= (take $x $y) local)
        !(take (search 21) 1 100)
        (= (search $x) (mine $x))
        (= (run $x) (ours $x))
        !(relay:first (quote (+ 1 4)) 50)
        !(let $f search ($f (+ 4 5)))
    """
    need("live definitions", run(binary, folder, source),
         (["[2]", "[mine]", "[(unit nil)]", "[2]", "[after]", "[(Pair there after)]",
           "[(Page (21) complete)]", "[(Page (5) complete)]", "[(mine 9)]"], [], 0))


def joins(binary, folder):
    """A join sees the atoms of the program and of the modules it links, each as
    often as it stands there. It finds what the same question finds leg by leg,
    whatever other atoms stand beside the facts."""
    chance = random.Random(11)
    other = ["(= (f $x) $x)", "(= (kept 2 $x) $x)", "(seen 1 $v)", "(kept $v 1)", "(kept 2 (box 3))", "(kept 2 (fn x x))",
             "(kept 2.0 3)", "(kept 2 3 4)", "kept", "($f 2 3)", "((g 2) 3)", "$v", "(ctx (Contextual 0 (kept 2 3)))",
             "((ctx (Contextual 0 kept)) 2 3)", "(kept (ctx (Contextual 0 2)) 3)", "(seen (ctx (Contextual 0 3)) 2)"]
    for number in range(60):
        facts = [(chance.choice(("seen", "kept")), chance.randrange(5), chance.randrange(5)) for _ in range(100)]
        beside = chance.sample(other, number % 3)
        files = {"attic.metta": "", "shed.metta": "", "": ""}
        for atom in [f"({name} {a} {b})" for name, a, b in facts] + beside:
            files[chance.choice(list(files))] += atom + "\n"
        own = files.pop("")
        for name, text in files.items():
            (folder / name).write_text(text)
        source = f"!(import-as! &self attic a)\n!(import-as! &self shed s)\n{own}"
        for legs in (["(seen $x $k)", "(kept $k $y)"], ["(seen $x $k)", "(kept $k $y)", "(seen $y $z)"]):
            each = "found"
            for leg in reversed(legs):
                each = f"(let {leg} (match &self {leg} (quote {leg})) {each})"
            source += "".join(f"!(count {question})\n" for question in (
                f"(reify (match &self (, {' '.join(legs)}) $x))",
                f"(collapse (match &self (, {' '.join(legs)}) found))", f"(collapse {each})"))
        out, err, status = run(binary, folder, source)
        need(source, (out[0:2], out[3:5], err, status), (out[2:3] * 2, out[5:6] * 2, [], 0))
        if not beside:
            seen, kept = ([(a, b) for name, a, b in facts if name == which] for which in ("seen", "kept"))
            two = sum(k == l for _, k in seen for l, _ in kept)
            three = sum(k == l and m == n for _, k in seen for l, m in kept for n, _ in seen)
            need(source, (out[0], out[3]), (f"[{two}]", f"[{three}]"))


def scaling(binary, folder):
    """A program with many equations, its own or its modules', does not pay for
    all of them again with each import and each equation it adds. A join of many
    facts does not compare every pair."""
    for i in range(60):
        (folder / f"piece{i}.metta").write_text(f"(= (piece{i}:value) {i})\n")
    equations = "".join(f"(= (f{i} $x) (+ $x {i}))\n" for i in range(4000))
    (folder / "large.metta").write_text(equations)
    (folder / "kinds.metta").write_text("(= (f7 $x) (+ $x 7))\n" + "".join(
        f"(: T{i} (Inductive 0 (Sort 0) (Constructors (c{i} T{i}) (d{i} (Pi T{i} T{i})))))\n" for i in range(1000)))

    def used():
        spent = resource.getrusage(resource.RUSAGE_CHILDREN)
        return spent.ru_utime + spent.ru_stime

    def seconds(label, source, answer):
        before = used()
        need(label, run(binary, folder, source), ([answer], [], 0))
        return used() - before

    def imports(count):
        lines = "".join(f"!(import! &self piece{i})\n" for i in range(count))
        return seconds(f"{count} imports", f"{equations}{lines}!(piece{count - 1}:value)\n", f"[{count - 1}]")

    def learned(count, text, f, ask):
        source = f"""{text}
(= (learn $n) (if (== $n 0) (known {count})
   (let $x (add-atom &self (= (known $n) ({f} $n))) (let $y {ask} (learn (- $n 1))))))
!(learn {count})
"""
        return seconds(f"{count} new equations", source, f"[{count + 7}]")

    one, sixty = imports(1), imports(60)
    need(f"4000 equations: 1 import {one:.2f} s, 60 imports {sixty:.2f} s", sixty < 5 * one, True)
    for label, *program in (
            ("4000 own equations", equations, "f7", "(known $n)"),
            ("4000 linked equations", "!(import-as! &self large l)", "l:f7", "(known $n)"),
            ("1000 linked types", "!(import-as! &self kinds k)", "k:f7", "(type:infer (k:d3 k:c3))")):
        one, hundred = learned(1, *program), learned(100, *program)
        need(f"{label}: 1 new equation {one:.2f} s, 100 new {hundred:.2f} s", hundred < 5 * one, True)
    facts = "".join(f"(seen {i} {i % 700})\n(kept {i % 700} {i})\n" for i in range(10000))
    alike = [len(range(k, 10000, 700)) for k in range(700)]
    pairs = f"[{sum(n * n for n in alike)}]"
    count = "!(count (reify (match &self (, (seen $i $k) (kept $k $j)) $i)))\n"
    read = seconds("many facts", facts + "!(f 1)\n", "[(f 1)]")
    (folder / "ledger.metta").write_text(facts)
    match = "!(count (collapse (match &self (, (seen $i $k) (kept $k 3)) (Found $i))))\n"
    for label, source, answer in (
            ("counted", facts + count, pairs),
            ("counted beside a module", "!(import! &self piece0)\n" + facts + count, pairs),
            ("matched", facts + match, f"[{alike[3]}]"),
            ("matched beside an equation", "(= (g $x) $x)\n" + facts + match, f"[{alike[3]}]"),
            ("matched in a module", "!(import! &self ledger)\n" + match, f"[{alike[3]}]")):
        joined = seconds(f"a join {label}", source, answer)
        need(f"20000 facts: read {read:.3f} s, read and {label} {joined:.3f} s", joined < 40 * read, True)


def repaired(binary, folder):
    """A failed import leaves nothing; when its cause is gone it succeeds."""
    with (folder / "modules.metta").open("a") as modules:
        modules.write("(module late late)\n(module outer outer)\n")
    outer = "!(import! &self visits)\n(= (outer:{}) 1)\n!(import! &self late)\n"
    (folder / "outer.metta").write_text(outer.format("old"))
    source = "!(import! &self unfinished)\n!(unfinished:after)\n!(match &self (Started) started)\n"
    out, err, _ = run(binary, folder, source)
    need("a file is missing", "Failed to resolve module missing" in out[-1] and len(out) == 1, True)
    session = subprocess.Popen(["timeout", "90", binary, "--lang", "relay", "--quiet", "--repl"], cwd=folder,
                               text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def ask(line):
        """What the session prints for one line."""
        session.stdin.write(line + "\n!(answered)\n")
        session.stdin.flush()
        printed = []
        while (got := session.stdout.readline()) not in ("[(answered)]\n", ""):
            printed.append(got.rstrip("\n"))
        return " ".join(printed)

    try:
        need("first attempt", "Failed to resolve module missing" in ask("!(import! &self unfinished)"), True)
        need("nothing defined", ask("!(unfinished:before)"), "[(unfinished:before)]")
        need("no fact", ask("!(count (collapse (match &self (Started) started)))"), "[0]")
        (folder / "missing.metta").write_text("(= (from-missing) found)\n")
        need("second attempt", ask("!(import! &self unfinished)"), "")
        need("defined", ask("!(unfinished:after)"), "[found]")
        need("one fact", ask("!(count (collapse (match &self (Started) started)))"), "[1]")
        # What a failed module imported is a module of its own, and stays one.
        need("a listed file is missing", "(ModuleFileMissing late late)" in ask("!(import! &self outer)"), True)
        need("its own import", ask("!(import! &self visits)"), "")
        need("what that gives", ask("!(visits:here)"), "[(ghent paris)]")
        (folder / "late.metta").write_text("(= (late:x) 2)\n")
        (folder / "outer.metta").write_text(outer.format("x"))
        need("a name it had", "(NotInModule outer old)" in ask("!(import! &self outer (old))"), True)
        need("listed file", ask("!(import! &self outer)"), "")
        need("both modules", ask("!(outer:x)"), "[1]")
        # A module list with a mistake is read again.  Its files are those
        # beside it, also when the library has a file of that name.
        inner = folder / "inner"
        inner.mkdir()
        (inner / "part.metta").write_text("(= (part:x) 3)\n")
        (inner / "use.metta").write_text("!(import! &self part)\n(= (used) (part:x))\n")
        (inner / "again.metta").write_text("!(import! &self visits)\n")
        (inner / "modules.metta").write_text("(module part)\n(module part part)\n")
        need("a wrong list", "ModuleListForm" in ask("!(import! &self inner/use)"), True)
        (inner / "modules.metta").write_text("(module part part)\n(module visits part)\n")
        need("a mended list", ask("!(import! &self inner/use)"), "")
        need("its module", ask("!(use:used)"), "[3]")
        need("one module of a name", "(ModuleNameTaken visits)" in ask("!(import! &self inner/again)"), True)
    finally:
        session.stdin.close()
        session.wait(timeout=30)


def evidence(binary, folder):
    """An answer means the same under every alias and in every program."""
    rules = "(quote ((= (back (go $x)) $x) (= (back (never)) (never))))"
    pair = "(quote (never)) (quote (go (never)))"
    first = f"""!(import-as! &self memory m)
!(import-as! &self memory n)
!(bind! &a (m:apart? {rules} {pair} s 40))
!(n:check-apart {rules} {pair} &a)
!(=alpha &a (n:apart? {rules} {pair} s 40))
!(car-atom &a)
!(let $a &a $a)
"""
    out, err, status = run(binary, folder, first)
    answers = [line for line in out if line != "[()]"]
    need("two aliases", (answers[:3], err, status), (["[True]", "[True]", "[memory::Impossible]"], [], 0))
    printed = answers[3][1:-1]
    second = f"""!(import! &self memory)
(= (gone $x) mine)
!(memory:check-apart {rules} {pair} (quote {printed}))
!(memory:check-apart {rules} (quote (never)) (quote (never)) (quote {printed}))
!(memory:check-apart {rules} {pair} (quote {printed.replace("memory::Impossible", "Impossible")}))
"""
    out, err, status = run(binary, folder, second)
    need("another program", ([line for line in out if line != "[()]"], err, status),
         (["[True]", "[False]", "[False]"], [], 0))


def session_inputs(binary, folder):
    # Even a tuple beginning with a defined head is command-line data.
    program = folder / "arguments.metta"
    program.write_text("""
(= (do-it $x $y $z) wrong)
!(Before (system:args))
!(import! &self system)
!(All (system:args))
!(Count (system:argc) (system:has-args))
!(At (system:arg 0) (system:arg 1) (system:arg 3) (system:arg 4))
!(Flags (system:is-flag "--pick") (system:is-flag abc))
!(let $t (system:monotonic-ns) (>= (system:monotonic-ns) $t))
!(collapse (system:monotonic-ns))
""")
    for args, values in (
        ((), ["[(All ())]", "[(Count 0 False)]", "[(At Empty Empty Empty Empty)]"]),
        (("do-it", "17", "--pick", ""), ['[(All (do-it 17 --pick ""))]', "[(Count 4 True)]",
                                         '[(At do-it 17 "" Empty)]']),
    ):
        need("session inputs", run(binary, folder, "", program.name, *args),
             (["[(Before (system:args))]", *values, "[(Flags True False)]", "[True]",
               "[(Error (__cetta_lib_system_monotonic_ns ()) ReadOnlyEffect)]"], [], 0))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", default="./cetta")
    binary = str(Path(parser.parse_args().binary).resolve())
    programs(binary)
    for check in (session_inputs, refusals, places, nested, revised, defaults, joins, scaling, repaired, evidence):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work) / "modules"
            shutil.copytree(HERE, folder)
            check(binary, folder)
    print("modules: passed", flush=True)
