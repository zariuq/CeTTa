"""Profile cold guest:compile costs and benchmark opt-in Relay candidate guest_fast.metta.

Compares the unmodified guest compiler against a temporary in-memory/tempdir
copy with candidate definitions from guest_fast.metta substituted via a local
modules.metta, without modifying any shared compiler, runtime, registry, or
test files. Enforces full correctness and refusal parity before reporting
isolated and end-to-end measurements (including non-target/fallback losses).
"""
import argparse
import json
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from relay_theories import MODULES, compile_sources

FAST_PATH = Path(__file__).resolve().with_name("guest_fast.metta")
GSLT_SOURCE = ROOT / "lib/relay/gslt_source.metta"
RELAY_GUEST = ROOT / "lib/relay_guest.metta"
MODULES_FILE = ROOT / "lib/relay/modules.metta"
WORKSHOP = ROOT / "examples/relay/RelayWorkshop.module"
DEPENDENT = ROOT / "langdef/relay/Dependent.module"
MATERIAL = ROOT / "langdef/relay/Material.module"
SEALED = ROOT / "langdef/relay/Sealed.module"
RELAY_DEF = ROOT / "langdef/definitions/Relay.module"
BETA_EXAMPLE = ROOT / "examples/relay/guest_beta.metta"
WORKSHOP_EXAMPLE = ROOT / "examples/relay/guest_workshop.metta"
SCOPES_EXAMPLE = ROOT / "examples/relay/guest_scopes.metta"

FORBIDDEN_PREFIXES = ("fs:", "system:", "__cetta_", "&")
FORBIDDEN_EXACT = (
    "bind!", "new-space", "add-atom", "remove-atom",
    "import!", "reify", "superpose",
)


def check(condition, detail):
    if not condition:
        raise SystemExit(f"FAIL: {detail}")


def parse_override_heads(text):
    heads = []
    seen = set()
    for line in text.splitlines():
        s = line.strip()
        if s.startswith("(= ("):
            head = s[4:].split()[0].rstrip(")")
            if head not in seen:
                seen.add(head)
                heads.append(head)
    return heads


def audit_candidate_source(gslt_text, fast_text):
    # Verify balanced parentheses and absence of ambient/effect primitives.
    depth = 0
    in_str = False
    esc = False
    for lineno, line in enumerate(fast_text.splitlines(), 1):
        code_part = []
        for ch in line:
            if in_str:
                if esc:
                    esc = False
                elif ch == "\\":
                    esc = True
                elif ch == '"':
                    in_str = False
            else:
                if ch == ";":
                    break
                code_part.append(ch)
                if ch == '"':
                    in_str = True
                elif ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    check(depth >= 0, f"unmatched ')' in guest_fast.metta line {lineno}")
        joined = "".join(code_part)
        for token in joined.replace("(", " ").replace(")", " ").split():
            for pref in FORBIDDEN_PREFIXES:
                check(not token.startswith(pref),
                      f"forbidden token {token!r} in guest_fast.metta line {lineno}")
            for bad in FORBIDDEN_EXACT:
                check(token != bad,
                      f"forbidden token {token!r} in guest_fast.metta line {lineno}")
    check(depth == 0 and not in_str, f"unbalanced syntax in guest_fast.metta (depth={depth})")

    source_heads = set(parse_override_heads(gslt_text))
    fast_heads = parse_override_heads(fast_text)
    replaced = [h for h in fast_heads if h in source_heads]
    check(len(replaced) > 0, "guest_fast.metta must override at least one gslt_source head")
    return replaced, fast_heads


def line_paren_delta(line):
    delta = 0
    in_str = False
    esc = False
    for ch in line:
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        else:
            if ch == ";":
                break
            if ch == '"':
                in_str = True
            elif ch == "(":
                delta += 1
            elif ch == ")":
                delta -= 1
    return delta


def substitute_source(gslt_text, fast_text):
    replaced, _ = audit_candidate_source(gslt_text, fast_text)
    override_set = set(replaced)
    kept = []
    skip_depth = 0
    for line in gslt_text.splitlines():
        if skip_depth > 0:
            skip_depth += line_paren_delta(line)
            check(skip_depth >= 0, "unbalanced parentheses while skipping overridden head")
            continue
        s = line.strip()
        if s.startswith("(= ("):
            head = s[4:].split()[0].rstrip(")")
            if head in override_set:
                skip_depth = line_paren_delta(line)
                check(skip_depth >= 0, f"unbalanced override start for {head}")
                continue
        kept.append(line)
    check(skip_depth == 0, "unterminated skipped definition in gslt_source.metta")
    return "\n".join(kept) + "\n" + fast_text + "\n", replaced


class WorkspaceEnv:
    """Temporary module workspace keeping baseline and candidate isolated."""

    def __init__(self, fast_text):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        gslt_text = GSLT_SOURCE.read_text()
        guest_text = RELAY_GUEST.read_text()
        fast_gslt, self.replaced_heads = substitute_source(gslt_text, fast_text)

        self.base_dir = self.root / "base"
        self.fast_dir = self.root / "fast"
        self.base_dir.mkdir()
        self.fast_dir.mkdir()

        # Both directories mirror the live production module export boundary.
        guest_module_line = next(
            (line.strip() for line in MODULES_FILE.read_text().splitlines()
             if line.strip().startswith("(module guest ")),
            "(module guest gslt_source relay_guest (exports book compile open))",
        )
        (self.base_dir / "gslt_source.metta").write_text(gslt_text)
        (self.base_dir / "relay_guest.metta").write_text(guest_text)
        (self.base_dir / "modules.metta").write_text(guest_module_line + "\n")

        (self.fast_dir / "gslt_source.metta").write_text(fast_gslt)
        (self.fast_dir / "relay_guest.metta").write_text(guest_text)
        (self.fast_dir / "modules.metta").write_text(guest_module_line + "\n")

        # Separate probe copies (flat script includes) for phase-level and
        # isolated-operation measurements that call internal gslt:/fast: heads.
        self.base_flat = guest_text + "\n" + gslt_text + "\n"
        self.fast_flat = guest_text + "\n" + fast_gslt + "\n"

    def close(self):
        self._tmp.cleanup()

    def run_module(self, binary, mode, source_text, relay_text_path=None, timeout=120):
        work_dir = self.fast_dir if mode == "fast" else self.base_dir
        prog = work_dir / "driver.metta"
        prog.write_text(source_text)
        cmd = [str(binary), "--quiet", "--lang", "relay"]
        if relay_text_path is not None:
            cmd.extend(["--relay-text", "source", str(relay_text_path)])
        cmd.append(str(prog))
        p = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, timeout=timeout)
        check(p.returncode == 0 and not p.stderr,
              f"{mode} run failed (rc={p.returncode}): {p.stderr[:300]} | {p.stdout[:300]}")
        return p.stdout

    def measure_module(self, binary, mode, source_text, relay_text_path=None, timeout=150):
        work_dir = self.fast_dir if mode == "fast" else self.base_dir
        prog = work_dir / "bench.metta"
        prog.write_text(source_text)
        cmd = ["perf", "stat", "-x,", "-e", "instructions:u", "--",
               "/usr/bin/time", "-f", "%M,RSS,",
               str(binary), "--quiet", "--lang", "relay"]
        if relay_text_path is not None:
            cmd.extend(["--relay-text", "source", str(relay_text_path)])
        cmd.append(str(prog))
        t0 = perf_counter()
        p = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, timeout=timeout)
        secs = perf_counter() - t0
        check(p.returncode == 0,
              f"{mode} bench failed (rc={p.returncode}): {p.stderr[:300]} | {p.stdout[:300]}")
        ins_rows = []
        rss_rows = []
        extra_stderr = []
        for s in p.stderr.splitlines():
            if ",instructions:u," in s:
                ins_rows.append(int(s.split(",")[0]))
            elif ",RSS," in s:
                rss_rows.append(int(s.split(",")[0]))
            elif s.strip():
                extra_stderr.append(s)
        check(not extra_stderr, f"unexpected {mode} stderr: {extra_stderr[:3]}")
        check(len(ins_rows) == 1 and len(rss_rows) == 1,
              f"could not parse perf/time stderr: {p.stderr[:300]}")
        return ins_rows[0], rss_rows[0], secs, p.stdout

    def measure_flat(self, binary, mode, tail_expr, relay_text_path, timeout=150):
        prefix = self.fast_flat if mode == "fast" else self.base_flat
        prog = self.root / f"flat_{mode}.metta"
        prog.write_text(prefix + "\n" + tail_expr)
        cmd = ["perf", "stat", "-x,", "-e", "instructions:u", "--",
               "/usr/bin/time", "-f", "%M,RSS,",
               str(binary), "--quiet", "--lang", "relay"]
        if relay_text_path is not None:
            cmd.extend(["--relay-text", "source", str(relay_text_path)])
        cmd.append(str(prog))
        t0 = perf_counter()
        p = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, timeout=timeout)
        secs = perf_counter() - t0
        check(p.returncode == 0,
              f"flat {mode} failed (rc={p.returncode}): {p.stderr[:300]} | {p.stdout[:300]}")
        ins_rows = []
        rss_rows = []
        extra_stderr = []
        for s in p.stderr.splitlines():
            if ",instructions:u," in s:
                ins_rows.append(int(s.split(",")[0]))
            elif ",RSS," in s:
                rss_rows.append(int(s.split(",")[0]))
            elif s.strip():
                extra_stderr.append(s)
        check(not extra_stderr, f"unexpected flat {mode} stderr: {extra_stderr[:3]}")
        check(len(ins_rows) == 1 and len(rss_rows) == 1,
              f"could not parse flat perf/time stderr: {p.stderr[:300]}")
        return ins_rows[0], rss_rows[0], secs, p.stdout

    def run_flat(self, binary, mode, tail_expr, relay_text_path=None, timeout=120):
        prefix = self.fast_flat if mode == "fast" else self.base_flat
        prog = self.root / f"flat_run_{mode}.metta"
        prog.write_text(prefix + "\n" + tail_expr)
        cmd = [str(binary), "--quiet", "--lang", "relay"]
        if relay_text_path is not None:
            cmd.extend(["--relay-text", "source", str(relay_text_path)])
        cmd.append(str(prog))
        p = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, timeout=timeout)
        check(p.returncode == 0 and not p.stderr,
              f"flat {mode} failed (rc={p.returncode}): {p.stderr[:300]} | {p.stdout[:300]}")
        return p.stdout


def decode_compiled_tuple(stdout, expected_images):
    check(stdout.startswith("[(") and stdout.rstrip().endswith(")]"),
          f"unexpected compiler output shape: {stdout[:250]}")
    out = stdout.strip()[2:-2].lstrip()
    decoder = json.JSONDecoder(strict=False)
    for name, reference in expected_images.items():
        result, end = decoder.raw_decode(out)
        check(result == reference, f"{name}: compiled program differs from reference")
        out = out[end:].lstrip()
    check(not out, f"unrequested trailing output: {out[:200]}")


def guest_workload(entries, shared):
    rows = " ".join(json.dumps(s) for s in entries)
    setup = "((Book $pick) (guest:book $text))" if shared else ""
    build = "($pick (quote (Compile $entry)))" if shared else "(guest:compile $text $entry)"
    return f"""!(import! &self guest)
!(let* (($text (document:text &source)) {setup})
    (map-atom (quote ({rows})) $entry
        (let (Compiled $n $f $code) {build} $code)))
"""


def verify_exact_parity(env, binary, label, relay_expr, relay_text_path=None):
    base_out = env.run_module(binary, "base", relay_expr, relay_text_path)
    fast_out = env.run_module(binary, "fast", relay_expr, relay_text_path)
    check(base_out == fast_out,
          f"parity mismatch on {label}:\n  BASE: {base_out[:400]}\n  FAST: {fast_out[:400]}")
    return fast_out


def verify_correctness_gate(env, binary, all_profiles):
    """Run check_guest.py coverage plus adversarial refusal, binder, and fallback tests."""
    # 1. Exact bit-for-bit compilation across RelayWorkshop and library profiles.
    workshop_names = ("EchoService", "BumpService", "PlanBase", "FlagControl")
    workshop_images = compile_sources(binary, [(n, WORKSHOP, n) for n in workshop_names])
    for name, image in workshop_images.items():
        expr = (
            '!(import! &self guest)\n'
            f'!(let (Compiled $n $f $code) (guest:compile (document:text &source) {json.dumps(name)})\n'
            f'   (== $code {json.dumps(image)}))\n'
        )
        out = verify_exact_parity(env, binary, f"workshop:{name}", expr, WORKSHOP)
        check(out.splitlines() == ["[True]"], f"workshop:{name} image mismatch: {out[:200]}")

    profile_entries = [
        ("Dependent", "Core", DEPENDENT),
        ("ExplicitPaths", "ExplicitPaths", DEPENDENT),  # 34 judgments -> exercises PortHash
        ("Sealed", "Syntax", SEALED),
        ("RequestReplay", "RequestReplay", RELAY_DEF),
    ]
    if all_profiles:
        seen = {(p, e) for p, e, _ in profile_entries}
        for family, keys in MODULES.items():
            for key in keys:
                prof = family if key == "Core" else key
                if (prof, key) not in seen:
                    profile_entries.append((prof, key, ROOT / f"langdef/relay/{family}.module"))

    for prof, entry, path in profile_entries:
        expr = (
            '!(import! &self guest)\n'
            '!(import! &self theory)\n'
            f'!(let (Compiled $n $f $code) (guest:compile (document:text &source) {json.dumps(entry)})\n'
            f'   (== $code (theory:text {prof})))\n'
        )
        out = verify_exact_parity(env, binary, f"profile:{prof}/{entry}", expr, path)
        check(out.splitlines() == ["[True]"], f"profile:{prof}/{entry} mismatch: {out[:200]}")

    # 2. Behavioral checks mirroring tests/relay/check_guest.py against candidate guest.
    out = verify_exact_parity(env, binary, "workshop_script", WORKSHOP_EXAMPLE.read_text(), WORKSHOP)
    check(out.splitlines() == [
        "[(Review (SameRules False) (SameFields True) (Before zero) (Replay Accepted) (After zero))]",
        "[(Review (SameRules False) (SameFields True) (Before (Pair zero zero)) "
        "(Replay (Rejected article)) (After (Pair zero (succ zero))))]",
        "[(Review (SameRules False) (SameFields True) (Before zero) (Replay (Rejected article)) (After zero))]",
        "[(Review (SameRules False) (SameFields True) (Before zero) (Replay Accepted) (After zero))]",
        '[(RouteSurvives "Plan")]',
    ], f"guest_workshop mismatch: {out[:400]}")

    flag_query = """!(import! &self guest)
!(let* (((Guest $stamp $syntax $ask) (guest:open (document:text &source) "FlagControl"))
        ($term (quote (Toggle Off (fn x (Toggle On (fn y (Emit x)))))))
        ((Inferred $id $answer $proof) ($ask (quote (Query Infer (runCmd $term) 60000))))
        ($ok ($ask (quote (Query (Replay $proof) $answer 60000)))))
   (Read (== $id $stamp) (index-atom $answer 2) (== $ok (Checked $stamp))
     ($ask (quote (Query (Replay $proof) (runCmd $term Off) 60000)))
     ($ask (quote (Query Check (valid Abort) 60000)))
     ($ask (quote (Query Check (runCmd $term) 60000)))
     ($ask (quote (Query Infer (runCmd $term On) 60000)))
     ($ask (quote (Query Check (wellCmd $open) 60000)))
     ($ask (quote (Query Infer (runCmd $term) 0)))
     ($ask (quote (Query Infer (runCmd $term) 1)))
     (car-atom ($ask (quote (Query Infer (runCmd Halt) 60000))))))
"""
    out = verify_exact_parity(env, binary, "flag_control", flag_query, WORKSHOP)
    check(out.splitlines() == [
        "[(Read True On True (Rejected article) (Outside judgment) (Outside judgment) "
        "(Outside judgment) (Outside open) (Pending budget) (Pending search) NotDerived)]"
    ], f"flag_control mismatch: {out[:400]}")

    beta_text = BETA_EXAMPLE.read_text()
    out = verify_exact_parity(env, binary, "guest_beta", beta_text)
    check(out.splitlines() == ["[(Beta True (Rejected witness))]"], f"guest_beta mismatch: {out[:200]}")

    beta_neg = beta_text.split("!(let*", 1)[0] + """
!(let* (((Guest $stamp $syntax $ask) (guest:open &language "Core"))
        ($from &src) ($to &result) ($other &capture)
        ((Proved $key $w) ($ask (quote (Proof Find "Expr" $from ~> $to 60000)))))
   (Results
     (car-atom ($ask (quote (Proof Find "Expr" $from ~> $other 60000))))
     ($ask (quote (Proof (Replay $w) "Expr" $from = $to 60000)))
     ($ask (quote (Proof (Replay $w) "Expr" One ~> $to 60000)))
     ($ask (quote (Proof (Replay $w) "Expr" $from ~> $to 1)))
     ($ask (quote (Proof Find "Expr" $from ~> $to 1)))
     ($ask (quote (Proof Find "Expr" $from other $to 60000)))
     ($ask (quote (Proof (Replay MadeUp) "Expr" $from ~> $to 60000)))
     (car-atom ($ask (quote (Proof Find "Expr" One ~>* One 500))))
     (car-atom ($ask (quote (Proof Find "Expr" One = One 500))))))
"""
    out = verify_exact_parity(env, binary, "guest_beta_negatives", beta_neg)
    check(out.splitlines() == [
        "[(Results NotDerived (Rejected witness) (Rejected witness) (Pending replay) "
        "(Pending search) (Outside relation) (Outside witness) Proved Proved)]"
    ], f"guest_beta_negatives mismatch: {out[:300]}")

    # Binder-domain fields check (Locks with and without Key constructor).
    for tag, extra in (("plain", ""), ("badge", 'Badge . |- "badge" : Key;')):
        locks_src = f"""Module Locks {{ Theory Core() {{
            Types {{ Expr; Key; }}
            Terms {{ {extra} Lit . |- "lit" : Expr;
                    Lock . ^x.p:[Key -> Expr] |- "lock" p : Expr; }}
            Judgments {{ ok(Expr); }}
            Inferences {{ LitOK . |- ok("Lit"); }}
          }} }}"""
        locks_expr = f"""!(import! &self guest)
!(import! &self derive)
!(import! &self routes)
!(import! &self mathematics)
!(bind! &m (mathematics:freeze))
!(let* (((Guest $id $v $ask) (guest:open {json.dumps(locks_src)} "Core"))
        ((Directions $m $l $r) (routes:directions $v () "Expr"))
        ((CheckedMethods $label $s $n) (derive:check &m $v () "Expr" $m $r))
        ($t (quote (Lock (fn x Lit))))
        ($i (derive:prove &m $v () "Expr" $m $r $t 90000)))
   (Methods $n (== (derive:replay &m $v () "Expr" $m $t $i 90000) (CheckedInstance $label $s))))
"""
        out = verify_exact_parity(env, binary, f"fields_locks_{tag}", locks_expr)
        check(out.splitlines() == ["[(Methods 2 True)]"], f"fields_locks_{tag}: {out[:200]}")

    if SCOPES_EXAMPLE.exists():
        scopes_src = SCOPES_EXAMPLE.read_text()
        out_fast = env.run_module(binary, "fast", scopes_src)
        out_base = env.run_module(binary, "base", scopes_src)
        # First line is a multiset whose discovery order may vary; sort its items.
        b_lines = out_base.splitlines()
        f_lines = out_fast.splitlines()
        check(len(b_lines) == len(f_lines) == 6, f"guest_scopes lines: {len(f_lines)}")
        check(sorted(b_lines[0][1:-1].split(", ")) == sorted(f_lines[0][1:-1].split(", "))
              and b_lines[1:] == f_lines[1:],
              f"guest_scopes mismatch:\n  BASE: {b_lines}\n  FAST: {f_lines}")

    # Exact labels ("Lam" and "Sort") and repeated alternatives.
    alias = """Module Alias {
 Theory TermsOf() {
  Types { Expr; }
  Terms {
    One . |- "one" : Expr;
    Lam . ^x.p:[Expr -> Expr] |- "fn" p : Expr;
    Sort . e:Expr |- "sort" e : Expr;
  }
  Judgments { copy(Expr) -> (Expr); }
  Inferences { Same . x:Expr |- copy(x,x); }
 }
}"""
    alias_expr = f"""!(import! &self guest)
!(let* (((Guest $stamp $syntax $ask) (guest:open {json.dumps(alias)} "TermsOf"))
       ($t (quote ("Sort" ("Lam" (fn x x)))))
       ($answer ($ask (quote (Query Infer (copy $t) 20000)))))
   (case $answer
     (((Inferred $id (copy $s $r) $proof)
        (Result (== $s $r) $r (== ($ask (quote (Query (Replay $proof) (copy $t $r) 20000))) (Checked $stamp))))
      ($bad $bad))))
"""
    out = verify_exact_parity(env, binary, "exact_labels", alias_expr)
    check(out.splitlines() == ['[(Result True ("Sort" ("Lam" (Lam (idx 0)))) True)]'], f"exact_labels: {out}")

    rep_mod = """Module Alternatives { Theory Replies() {
 Types { Value; }
 Terms { Blue . |- "blue" : Value; Rose . |- "rose" : Value; }
 Judgments { colour() -> (Value); }
 Inferences { B . |- colour("Blue"); R . |- colour("Rose"); B2 . |- colour("Blue"); }
} }"""
    rep_expr = f"""!(import! &self guest)
!(let (Guest $id $v $ask) (guest:open {json.dumps(rep_mod)} "Replies")
  (case ($ask (quote (Query Infer (colour) 60000)))
   (((Inferred $name $claim $a)
     (let $review ($ask (quote (Query (Replay $a) $claim 60000)))
       (Choice (index-atom $claim 1) (index-atom (index-atom $a 1) 2)
               (== $review (Checked $id)))))
    ($bad $bad))))
"""
    out = verify_exact_parity(env, binary, "repeated_alternatives", rep_expr)
    rows = out.strip()[1:-1].split(", ")
    check(sorted(rows) == ["(Choice Blue 0 True)", "(Choice Blue 2 True)", "(Choice Rose 1 True)"],
          f"repeated_alternatives mismatch: {out}")

    # Documents, bundles, authority, and closed-input checks.
    base_mod = (
        'Module Toy { Theory Syntax() { Types { Expr; } '
        'Terms { One . |- "one" : Expr; Lam . ^x.t:[Expr -> Expr] |- "fn" t : Expr; } '
        'Judgments { same(Expr,Expr); } Inferences { Yes . x:Expr |- same(x,x); } } }'
    )
    use_mod = 'import "base" as Base Module Combined { Theory Main() { Base.Syntax() } }'
    bad_mod = base_mod.replace("same(x,x)", "same(x,y)")
    docs_expr = f"""!(import! &self guest)
(= (first-two $r) (Tags (car-atom $r) (index-atom $r 1)))
!(bind! &base {json.dumps(base_mod)})
!(bind! &use {json.dumps(use_mod)})
!(== (guest:compile (Bundle &use (("base" &base))) "Main") (guest:compile &base "Syntax"))
!(guest:compile (Bundle &use (("base" &base) ("base" &base))) "Main")
!(guest:compile (Bundle &use (("base" &self))) "Main")
!(guest:compile (Bundle &use (("bogus"))) "Main")
!(guest:compile (quote (Bundle "text" (($hole "text")))) "Main")
!(let (Book $pick) (guest:book &base) ($pick (quote (Unknown "Syntax"))))
!(map-atom ((guest:compile &use "Main") (guest:compile &base "Missing")
           (guest:compile {json.dumps(bad_mod)} "Syntax")
           (guest:compile (str:concat &base " trailing") "Syntax")
           (guest:compile "not-a-module" "Syntax"))
   $r (first-two $r))
"""
    out = verify_exact_parity(env, binary, "documents_authority", docs_expr)
    check(out.splitlines() == [
        "[True]",
        "[(Outside documents)]",
        "[(Outside open)]",
        "[(Outside documents)]",
        "[(Outside open)]",
        "[(Outside request)]",
        "[((Tags Refused formation) (Tags Refused formation) (Tags Refused formation) "
        "(Tags Refused parse) (Tags Refused parse))]",
    ], f"documents_authority mismatch: {out}")

    # 3. Adversarial edge cases: named-binder hygiene, shadowing, reserved premise names,
    #    non-plain fallbacks (bare collections, subst, proving, formed equations, computed
    #    judgments), and exact refusal/error-priority parity!
    adversarial_cases = [
        # Nested same-named binders, fresh colliding with formal name, nullary shadowed by formal.
        ("binder_shadowing_and_nullary", """Module Hygiene { Theory Core() {
          Types { Expr; }
          Terms {
            Zero . |- "zero" : Expr;
            Lam . ^x.b:[Expr -> Expr] |- "lam" x "." b : Expr;
            Pair . a:Expr, b:Expr |- "pair" a b : Expr;
          }
          Judgments { ok(Expr); step(Expr) -> (Expr); }
          Inferences {
            ShadowNullary . Zero:Expr |- ok(Zero);
            UseNullary . |- ok("Zero");
            NestedBind . b:Expr -> Expr -> Expr |
              fresh x:Expr in { fresh x:Expr in { ok(?b[x, x]) } }
              |- ok("Lam"(^x."Lam"(^x.?b[x, x])));
            FreshCollidesFormal . x:Expr, b:Expr -> Expr |
              fresh x:Expr in { with ok(x) in { ok(?b[x]) } }
              |- ok("Pair"(x, "Lam"(^x.?b[x])));
          }
        } }""", "Core"),
        # Reserved premise judgment names ("fresh", "with") must quote in premise calls only.
        ("reserved_premise_names", """Module Reserved { Theory Core() {
          Types { Expr; }
          Terms { Zero . |- "zero" : Expr; }
          Judgments { fresh(Expr); with(Expr); ok(Expr); }
          Inferences {
            BaseFresh . |- fresh("Zero");
            BaseWith . |- with("Zero");
            UseBoth . x:Expr | fresh(x), with(x), with fresh(x) in { with(x) } |- ok(x);
          }
        } }""", "Core"),
        # Proving premises (==, /=, ~>, ~>*) with same and distinct endpoint sorts.
        ("proving_premises", """Module Proofs { Theory Core() {
          Types { A; B; }
          Terms {
            Zero . |- "zero" : A;
            One . |- "one" : A;
            Wrap . x:A |- "wrap" x : B;
          }
          Rewrites { Step1 . |- "Zero" ~> "One"; }
          Judgments { ok(A); okB(B); }
          Inferences {
            Same . x:A, y:A | [A] x == y, [A] x /= y, [A] x ~> y, [A] x ~>* y |- ok(x);
            Cross . x:A, y:B | [A, B] x ~> y, [A, B] x ~>* y |- okB(y);
          }
        } }""", "Core"),
        # Fallback: explicit beta-substitution (PSubst & PInstantiate) inside inference argument.
        ("fallback_subst", """Module SubstInf { Theory Core() {
          Types { Expr; }
          Terms { Zero . |- "zero" : Expr; Succ . x:Expr |- "s" x : Expr; }
          Judgments { ok(Expr); }
          Inferences {
            BetaArg . x:Expr | ok((subst ^y."Succ"(y) x)) |- ok([x / #0] "Succ"(#0));
          }
        } }""", "Core"),
        # Fallback: bare collection carrier with inference readings.
        ("fallback_bare_collection", """Module CollInf { Theory Core() {
          Types { Item; Bag; }
          Terms {
            One . |- "one" : Item;
            Pack . xs:HashBag(Item) |- "{" xs sep(",") "}" : Bag ![bare];
          }
          Judgments { has(Bag); }
          Inferences {
            Single . x:Item |- has({x});
          }
        } }""", "Core"),
        # Fallback: indexed Inductives/Operations and dependent judgment telescope.
        ("fallback_operations", """Module Ops { Theory Core() {
          Inductives {
            Nat parameters () indices () : Type { Zero () : Nat; Succ (n : Nat) : Nat; }
            Vector parameters () indices (n : Nat) : Type {
              Nil () : Vector Zero;
              Cons (n : Nat, x : Nat, xs : Vector n) : Vector (Succ n);
            }
          }
          Judgments { wf[n : Nat, v : Vector n]; }
          Inferences {
            WfNil . |- wf("Zero", "Nil");
            WfCons [n : Nat, x : Nat, xs : Vector n] | wf(n, xs) |- wf("Succ"(n), "Cons"(n, x, xs));
          }
        } }""", "Core"),
        # Polymorphic sorts, constructors, judgments, and inference schemes.
        ("poly_schemes", """Module PolyInf { Theory Core() {
          Types { List(S); }
          Terms {
            Nil[S] . |- "nil" : List(S);
            Rev[S] . l:List(S) |- "rev" l : List(S);
          }
          Judgments { equal[S](S, S); }
          Inferences {
            Map[S, T] . f:S -> T, a:S, b:S | equal(a, b) |- equal(?f[a], ?f[b]);
            RevNil[S] . |- equal("Rev"[S]("Nil"[S]()), "Nil"[S]());
          }
        } }""", "Core"),
        # Higher-order bound-variable invocation (?f[arg] on fresh-bound f)
        # plus anonymous binder naming (^. #0).
        ("ho_bvar_invoke_and_anon", """Module HOBvar { Theory Core() {
          Types { Expr; }
          Terms {
            Zero . |- "zero" : Expr;
            Lam . ^x.b:[Expr -> Expr] |- "lam" b : Expr;
          }
          Judgments { ok(Expr); }
          Inferences {
            FreshInvoke . | fresh f:Expr -> Expr in { ok(?f["Zero"]) } |- ok("Zero");
            AnonBinder . |- ok("Lam"(^.#0));
          }
        } }""", "Core"),
        # A simultaneous binder block must elaborate at its declared arity.
        ("mlambda_parity", """Module MultiCall { Theory Core() {
          Types { Expr; }
          Terms {
            Zero . |- "zero" : Expr;
            Pair . a:Expr, b:Expr |- "pair" a b : Expr;
          }
          Judgments { take2(Expr -> Expr -> Expr); }
          Inferences {
            CallMulti . |- take2(^[x, y]."Pair"(x, y));
          }
        } }""", "Core"),
        # Computed judgment allowed in premise, refused in conclusion.
        ("computed_premise_ok", """Module CompOK { Theory Core() {
          Types { Expr; }
          Terms { One . |- "one" : Expr; Two . |- "two" : Expr; }
          Rewrites { R . |- "One" ~> "Two"; }
          Judgments { eval(Expr) ~> (Expr); ok(Expr); }
          Inferences { Use . x:Expr, y:Expr | eval(x, y) |- ok(y); }
        } }""", "Core"),
        ("refuse_computed_conclusion", """Module CompBad { Theory Core() {
          Types { Expr; }
          Terms { One . |- "one" : Expr; }
          Judgments { eval(Expr) ~> (Expr); }
          Inferences { Bad . |- eval("One", "One"); }
        } }""", "Core"),
        # Exact refusal parity & error priority checks:
        ("refuse_dup_formal", """Module R1 { Theory Core() {
          Types { Expr; } Terms { One . |- "one" : Expr; }
          Judgments { ok(Expr); }
          Inferences { Bad . x:Expr, x:Expr |- ok(x); }
        } }""", "Core"),
        ("refuse_dup_before_bad_sort", """Module R2 { Theory Core() {
          Types { Expr; } Terms { One . |- "one" : Expr; }
          Judgments { ok(Expr); }
          Inferences { Bad . x:NoSuch, x:Expr |- ok(x); }
        } }""", "Core"),
        ("refuse_undeclared_ctx_sort", """Module R3 { Theory Core() {
          Types { Expr; } Terms { One . |- "one" : Expr; }
          Judgments { ok(Expr); }
          Inferences { Bad . x:Ghost |- ok("One"); }
        } }""", "Core"),
        ("refuse_undeclared_fresh_sort", """Module R4 { Theory Core() {
          Types { Expr; } Terms { One . |- "one" : Expr; }
          Judgments { ok(Expr); }
          Inferences { Bad . | fresh x:Ghost in { ok("One") } |- ok("One"); }
        } }""", "Core"),
        ("refuse_undeclared_judgment", """Module R5 { Theory Core() {
          Types { Expr; } Terms { One . |- "one" : Expr; }
          Judgments { ok(Expr); }
          Inferences { Bad . |- nope("One"); }
        } }""", "Core"),
        ("refuse_wrong_arity", """Module R6 { Theory Core() {
          Types { Expr; } Terms { One . |- "one" : Expr; }
          Judgments { ok(Expr); }
          Inferences { Bad . |- ok("One", "One"); }
        } }""", "Core"),
        ("refuse_arity_before_arg_sort", """Module R7 { Theory Core() {
          Types { Expr; Other; } Terms { One . |- "one" : Expr; Two . |- "two" : Other; }
          Judgments { ok(Expr); }
          Inferences { Bad . |- ok("Two", "One"); }
        } }""", "Core"),
        ("refuse_wrong_arg_sort", """Module R8 { Theory Core() {
          Types { Expr; Other; } Terms { One . |- "one" : Expr; Two . |- "two" : Other; }
          Judgments { ok(Expr); }
          Inferences { Bad . |- ok("Two"); }
        } }""", "Core"),
        ("refuse_premise_before_conclusion", """Module R9 { Theory Core() {
          Types { Expr; Other; } Terms { One . |- "one" : Expr; Two . |- "two" : Other; }
          Judgments { ok(Expr); }
          Inferences { Bad . | ok("Two") |- nope("One"); }
        } }""", "Core"),
        ("refuse_undeclared_claim_sort", """Module R10 { Theory Core() {
          Types { Expr; } Terms { One . |- "one" : Expr; }
          Judgments { ok(Expr); }
          Inferences { Bad . x:Expr | [Ghost] x == x |- ok(x); }
        } }""", "Core"),
        ("refuse_undeclared_var_arg", """Module R11 { Theory Core() {
          Types { Expr; } Terms { One . |- "one" : Expr; }
          Judgments { ok(Expr); }
          Inferences { Bad . x:Expr |- ok(y); }
        } }""", "Core"),
        ("refuse_non_arrow_invoke", """Module R12 { Theory Core() {
          Types { Expr; } Terms { One . |- "one" : Expr; }
          Judgments { ok(Expr); }
          Inferences { Bad . x:Expr |- ok(?x["One"]); }
        } }""", "Core"),
        ("refuse_ctor_arity", """Module R13 { Theory Core() {
          Types { Expr; } Terms { Wrap . x:Expr |- "w" x : Expr; One . |- "one" : Expr; }
          Judgments { ok(Expr); }
          Inferences { Bad . |- ok("Wrap"("One", "One")); }
        } }""", "Core"),
        # Multi-reading bare collection carrier: inference-readings splits into 2 formed rules.
        ("fallback_ambiguous_bare_coll_readings", """Module R14 { Theory Core() {
          Types { Item; Bag; }
          Terms {
            One . |- "one" : Item;
            PackA . xs:HashBag(Item) |- "{" xs sep(",") "}" : Bag ![bare];
            PackB . xs:HashBag(Item) |- "[" xs sep(",") "]" : Bag ![bare];
          }
          Judgments { has(Bag); }
          Inferences { Split . |- has({"One"}); }
        } }""", "Core"),
        ("refuse_ill_typed_subst", """Module R15 { Theory Core() {
          Types { A; B; }
          Terms { One . |- "one" : A; }
          Judgments { ok(B); }
          Inferences {
            Bad . x:A | ok((subst ^z."One" x)) |- ok(x);
          }
        } }""", "Core"),
        # Formed equations (marked inference laws with quoted names).
        ("formed_equations", """Module Formed { Theory Core() {
          Types { Term; }
          Terms { Zero . |- "zero" : Term; Succ . x:Term |- "succ" x : Term; }
          Equations { E . x:Term |- "Succ"(x) = x; }
          Judgments { conv(Term, Term, Term); }
          Formation { Term : conv; }
        } }""", "Core"),
        # Unreduced tfamily in non-scheme theories (context, fresh, proving, nested types).
        ("tfamily_context", """Module TF1 { Theory Core() {
          Types { Foo; Expr; }
          Terms { Zero . |- "zero" : Expr; }
          Judgments { ok(Expr); }
          Inferences { Bad . x:Foo(Expr) |- ok("Zero"); }
        } }""", "Core"),
        ("tfamily_fresh", """Module TF2 { Theory Core() {
          Types { Foo; Expr; }
          Terms { Zero . |- "zero" : Expr; }
          Judgments { ok(Expr); }
          Inferences { Bad . | fresh x:Foo(Expr) in { ok("Zero") } |- ok("Zero"); }
        } }""", "Core"),
        ("tfamily_proving_eq", """Module TF3 { Theory Core() {
          Types { Foo; Expr; }
          Terms { Zero . |- "zero" : Expr; }
          Judgments { ok(Expr); }
          Inferences { Bad . x:Foo(Expr) | [Foo(Expr)] x == x |- ok("Zero"); }
        } }""", "Core"),
        ("tfamily_proving_apart", """Module TF4 { Theory Core() {
          Types { Foo; Expr; }
          Terms { Zero . |- "zero" : Expr; }
          Judgments { ok(Expr); }
          Inferences { Bad . x:Foo(Expr) | [Foo(Expr)] x /= x |- ok("Zero"); }
        } }""", "Core"),
        ("tfamily_proving_cross", """Module TF5 { Theory Core() {
          Types { Foo; Expr; }
          Terms { Zero . |- "zero" : Expr; }
          Judgments { ok(Expr); }
          Inferences { Bad . x:Foo(Expr), y:Expr | [Foo(Expr), Expr] x ~> y |- ok(y); }
        } }""", "Core"),
        ("tfamily_nested_types", """Module TF6 { Theory Core() {
          Types { Foo; Expr; }
          Terms { Zero . |- "zero" : Expr; }
          Judgments { ok(Expr); }
          Inferences {
            A . f:Foo(Expr) -> Expr |- ok("Zero");
            B . xs:HashBag(Foo(Expr)) |- ok("Zero");
            C . f:Expr* -> Foo(Expr) |- ok("Zero");
          }
        } }""", "Core"),
    ]
    for label, mod_text, entry in adversarial_cases:
        expr = f'!(import! &self guest)\n!(guest:compile {json.dumps(mod_text)} {json.dumps(entry)})\n'
        out = verify_exact_parity(env, binary, f"adv:{label}", expr)
        if label.startswith("refuse_"):
            check("Refused" in out, f"expected Refused on {label}, got: {out[:250]}")
        else:
            check(out.startswith("[(Compiled "), f"expected Compiled on {label}, got: {out[:250]}")

    # Direct internal parity checks:
    # (a) programmatic proving bvar sort error priority over argument sort errors,
    # (b) non-identity judgment port projections via gslt:transform-theory-observing.
    proving_prio_expr = """!(let* (($lang (language "T" (LCons "A" LNil) LNil LNil LNil))
        ($ports (LCons (JudgmentPorts "ok" (PortTelescope LNil (LCons (tbase "A") LNil)) (LCons 0 LNil) LNil ordinary) LNil))
        ($rule (item (origin 0 inference "R") (lbl inference "R")
                 (dinference "R" LNil
                   (LCons (proving "=" (tbase (bvar 5)) (tbase (bvar 5)) (fvar "bad") (fvar "bad")) LNil)
                   (judgment "ok" (LCons (fvar "bad") LNil))))))
   (gslt:transform-calculus $lang $ports LNil (LCons $rule LNil) LNil False LNil))
"""
    b_prio = env.run_flat(binary, "base", proving_prio_expr)
    f_prio = env.run_flat(binary, "fast", proving_prio_expr)
    check(b_prio == f_prio and "unbound variable in rewrite" in f_prio,
          f"proving error priority mismatch:\n  BASE: {b_prio}\n  FAST: {f_prio}")

    proj_mod = """Module Proj { Theory Core() {
      Types { A; B; }
      Terms { One . |- "one" : A; Two . |- "two" : B; }
      Judgments { pair(A, B); }
      Inferences { Make . x:A, y:B |- pair(x, y); }
    } }"""
    proj_expr = f"""!(let* (((Resolved $env $scope $module) (guest:documents {json.dumps(proj_mod)} ()))
        ((gslt:theory-value $name $value) (gslt:entry-in $env $scope $module "Core"))
        ((Presentation $lang $v) (gslt:read-presentation $name $value)))
   (gslt:transform-theory-observing $lang $v (LCons ("pair" (1)) LNil)))
"""
    b_proj = env.run_flat(binary, "base", proj_expr)
    f_proj = env.run_flat(binary, "fast", proj_expr)
    check(b_proj == f_proj and b_proj.startswith("[(Compiled "),
          f"non-identity projection mismatch:\n  BASE: {b_proj[:300]}\n  FAST: {f_proj[:300]}")

    return len(workshop_images) + len(profile_entries), len(adversarial_cases) + 2


def run_phase_breakdown(env, binary, runs):
    """Isolate every cold phase of baseline guest:compile on EchoService and Dependent Core."""
    targets = [
        ("EchoService", WORKSHOP, "EchoService", "12"),
        ("Dependent/Core", DEPENDENT, "Core", "97"),
    ]
    stages = [
        ("0_load", lambda e: '!(let $t (document:text &source) (== $t $t))',
         lambda out, n: out.strip() == "[True]"),
        ("1_parse_c", lambda e: '''!(let* (($t (document:text &source))
        ($p (langdef:load-baked-parser "gslt-module-reader"))
        ($r (reader:unique $p $t))
        ($_ (langdef:close-parser $p)))
   (car-atom $r))''', lambda out, n: out.strip() == "[Parsed]"),
        ("2_decode", lambda e: '''!(let* (($t (document:text &source))
        ($p (langdef:load-baked-parser "gslt-module-reader"))
        ($r (guest:parse $p $t))
        ($_ (langdef:close-parser $p)))
   (car-atom $r))''', lambda out, n: out.strip() == "[gslt:parsed-document]"),
        ("3_theories", lambda e: '''!(let* (($t (document:text &source))
        ($r (guest:documents $t ())))
   (car-atom $r))''', lambda out, n: out.strip() == "[Resolved]"),
        ("4_entry", lambda e: f'''!(let* (($t (document:text &source))
        ((Resolved $env $scope $module) (guest:documents $t ()))
        ($r (gslt:entry-in $env $scope $module {json.dumps(e)})))
   (car-atom $r))''', lambda out, n: out.strip() == "[gslt:theory-value]"),
        ("5a_pres_ports", lambda e: f'''!(let* (($t (document:text &source))
        ((Resolved $env $scope $module) (guest:documents $t ()))
        ((gslt:theory-value $name $value) (gslt:entry-in $env $scope $module {json.dumps(e)}))
        ((Presentation $lang (gvalue $items $exports $origins $collections $bare)) (gslt:read-presentation $name $value))
        ((JudgmentPresentation $judgments $rules $family-names) (gslt:judgment-presentation $items))
        ($declarations (gslt:declaration-bodies $judgments))
        ($readings (gslt:read-judgment-ports LNil $declarations)))
   (gslt:length $rules))''', lambda out, n: out.strip() == f"[{n}]"),
        ("5b_jclauses", lambda e: f'''!(let* (($t (document:text &source))
        ((Resolved $env $scope $module) (guest:documents $t ()))
        ((gslt:theory-value $name $value) (gslt:entry-in $env $scope $module {json.dumps(e)}))
        ((Presentation $lang (gvalue $items $exports $origins $collections $bare)) (gslt:read-presentation $name $value))
        ((JudgmentPresentation $judgments $rules $family-names) (gslt:judgment-presentation $items))
        ($declarations (gslt:declaration-bodies $judgments))
        ($readings (gslt:read-judgment-ports LNil $declarations))
        ((JudgmentClauses $reading $formations $ordinary $marked) (gslt:judgment-clauses $lang $readings $items $rules)))
   (gslt:length $ordinary))''', lambda out, n: out.strip() == f"[{n}]"),
        ("5c_inf_elab_emit", lambda e: f'''!(let* (($t (document:text &source))
        ((Resolved $env $scope $module) (guest:documents $t ()))
        ((gslt:theory-value $name $value) (gslt:entry-in $env $scope $module {json.dumps(e)}))
        ((Presentation $lang (gvalue $items $exports $origins $collections $bare)) (gslt:read-presentation $name $value))
        ((JudgmentPresentation $judgments $rules $family-names) (gslt:judgment-presentation $items))
        ($declarations (gslt:declaration-bodies $judgments))
        ($readings (gslt:read-judgment-ports LNil $declarations))
        ((JudgmentClauses $reading $formations $ordinary $marked) (gslt:judgment-clauses $lang $readings $items $rules))
        ($r2 (gslt:write-inferences $reading $readings (gslt:declaration-bodies $ordinary)))
        ($txt (gslt:inference-text $r2)))
   (== $txt $txt))''', lambda out, n: out.strip() == "[True]"),
        # Full guest:compile: delta over 5c covers object-signature, modes, families,
        # bad-in, transform-language-at, and guest:compile wrapper overhead.
        ("6_full_compile", lambda e: f'''!(let (Compiled $n $f $code) (guest:compile (document:text &source) {json.dumps(e)})
   (Compiled $n $f (== $code $code)))''', lambda out, n: out.strip().startswith("[(Compiled ") and out.strip().endswith(" True)]")),
    ]

    print("\n=== 1. COLD PHASE BREAKDOWN (baseline, median of runs) ===")
    for tname, path, entry, expected_rules in targets:
        print(f"Target: {tname}")
        print(f"  {'phase':18s} {'cum(M)':>10s} {'delta(M)':>10s} {'share':>7s} {'RSS(MiB)':>9s} {'sec':>7s}")
        results = []
        for sname, mk, validator in stages:
            rows = []
            for _ in range(runs):
                ins, rss, sec, out = env.measure_flat(binary, "base", mk(entry), path)
                check(validator(out, expected_rules), f"phase {tname}/{sname} unexpected stdout: {out[:200]}")
                rows.append((ins, rss, sec))
            ins, rss, sec = map(median, zip(*rows))
            results.append((sname, ins, rss, sec))
        total_ins = results[-1][1]
        prev = 0.0
        for sname, ins, rss, sec in results:
            delta = ins - prev
            print(f"  {sname:18s} {ins/1e6:10.2f} {delta/1e6:10.2f} {100.0*delta/total_ins:6.1f}% {rss/1024:9.1f} {sec:7.3f}")
            prev = ins


def run_isolated_comparison(env, binary, runs):
    """Compare baseline vs candidate on the isolated inference elaboration+emission operation."""
    print("\n=== 2. ISOLATED OPERATION (inference elaboration + emission, delta above jclauses) ===")
    print(f"  {'target':16s} {'base(M)':>10s} {'fast(M)':>10s} {'speedup':>8s} {'b_proc_RSS':>10s} {'f_proc_RSS':>10s}")
    for tname, path, entry, expected_rules in [
        ("EchoService", WORKSHOP, "EchoService", "12"),
        ("Dependent/Core", DEPENDENT, "Core", "97"),
    ]:
        prefix = f'''!(let* (($t (document:text &source))
        ((Resolved $env $scope $module) (guest:documents $t ()))
        ((gslt:theory-value $name $value) (gslt:entry-in $env $scope $module {json.dumps(entry)}))
        ((Presentation $lang (gvalue $items $exports $origins $collections $bare)) (gslt:read-presentation $name $value))
        ((JudgmentPresentation $judgments $rules $family-names) (gslt:judgment-presentation $items))
        ($declarations (gslt:declaration-bodies $judgments))
        ($readings (gslt:read-judgment-ports LNil $declarations))
        ((JudgmentClauses $reading $formations $ordinary $marked) (gslt:judgment-clauses $lang $readings $items $rules)))
   '''
        jc_expr = prefix + "(gslt:length $ordinary))"
        base_text_expr = prefix + (
            "(let* (($r2 (gslt:write-inferences $reading $readings (gslt:declaration-bodies $ordinary)))"
            " (none (gslt:bad-in $r2))) (gslt:inference-text $r2)))"
        )
        fast_text_expr = prefix + (
            "(let* (($fenv (fast:build-env $reading $readings))"
            " ((Ok $lines) (fast:emit-inferences $fenv False $ordinary))) (fast:join-lines $lines)))"
        )
        # Verify exact byte-for-byte text equality of the isolated operation before timing.
        b_txt = env.run_flat(binary, "base", base_text_expr, path)
        f_txt = env.run_flat(binary, "fast", fast_text_expr, path)
        check(b_txt == f_txt and len(b_txt) > 100,
              f"isolated op text mismatch on {tname}: len base={len(b_txt)} fast={len(f_txt)}")

        base_op_expr = prefix + (
            "(let* (($r2 (gslt:write-inferences $reading $readings (gslt:declaration-bodies $ordinary)))"
            " (none (gslt:bad-in $r2)) ($txt (gslt:inference-text $r2))) (== $txt $txt)))"
        )
        fast_op_expr = prefix + (
            "(let* (($fenv (fast:build-env $reading $readings))"
            " ((Ok $lines) (fast:emit-inferences $fenv False $ordinary))"
            " ($txt (fast:join-lines $lines))) (== $txt $txt)))"
        )
        jc_b_rows, jc_f_rows, b_rows, f_rows = [], [], [], []
        for _ in range(runs):
            jbi, _, _, jbo = env.measure_flat(binary, "base", jc_expr, path)
            check(jbo.strip() == f"[{expected_rules}]", f"isolated jc_b bad stdout: {jbo[:100]}")
            bi, br, bs, bo = env.measure_flat(binary, "base", base_op_expr, path)
            check(bo.strip() == "[True]", f"isolated base bad stdout: {bo[:100]}")
            jfi, _, _, jfo = env.measure_flat(binary, "fast", jc_expr, path)
            check(jfo.strip() == f"[{expected_rules}]", f"isolated jc_f bad stdout: {jfo[:100]}")
            fi, fr, fs, fo = env.measure_flat(binary, "fast", fast_op_expr, path)
            check(fo.strip() == "[True]", f"isolated fast bad stdout: {fo[:100]}")
            jc_b_rows.append(jbi)
            b_rows.append((bi, br, bs))
            jc_f_rows.append(jfi)
            f_rows.append((fi, fr, fs))
        jc_b = median(jc_b_rows)
        b_ins, b_rss, _ = map(median, zip(*b_rows))
        jc_f = median(jc_f_rows)
        f_ins, f_rss, _ = map(median, zip(*f_rows))
        d_b = b_ins - jc_b
        d_f = f_ins - jc_f
        print(f"  {tname:16s} {d_b/1e6:10.2f} {d_f/1e6:10.2f} {d_b/d_f:7.2f}x {b_rss/1024:9.1f}M {f_rss/1024:9.1f}M")


def run_end_to_end_and_losses(env, binary, runs):
    """Paired end-to-end guest:compile / guest:book benchmarks including loss/fallback cases."""
    workshop_names = ("EchoService", "BumpService", "PlanBase", "FlagControl")
    workshop_images = compile_sources(binary, [(n, WORKSHOP, n) for n in workshop_names])
    dep_images = compile_sources(binary, [
        ("Core", DEPENDENT, "Core"),
        ("ExplicitPaths", DEPENDENT, "ExplicitPaths"),
    ])
    hotg_images = compile_sources(binary, [("HOTG", MATERIAL, "HOTG")])

    workloads = [
        ("EchoService 1 fresh", WORKSHOP, {"EchoService": workshop_images["EchoService"]}, False),
        ("EchoService 1 shared", WORKSHOP, {"EchoService": workshop_images["EchoService"]}, True),
        ("RelayWorkshop 4 fresh", WORKSHOP, workshop_images, False),
        ("RelayWorkshop 4 shared", WORKSHOP, workshop_images, True),
        ("Dependent Core fresh", DEPENDENT, {"Core": dep_images["Core"]}, False),
        ("Dependent Core shared", DEPENDENT, {"Core": dep_images["Core"]}, True),
        ("Dependent ExplicitPaths", DEPENDENT, {"ExplicitPaths": dep_images["ExplicitPaths"]}, False),
        ("Material HOTG fresh", MATERIAL, hotg_images, False),
    ]

    print("\n=== 3. END-TO-END guest:compile / guest:book (module import, median of runs) ===")
    print(f"  {'workload':25s} {'base(M)':>9s} {'fast(M)':>9s} {'ins_x':>7s} {'b_RSS':>8s} {'f_RSS':>8s} {'b_s':>6s} {'f_s':>6s}")
    for label, path, images, shared in workloads:
        src = guest_workload(list(images.keys()), shared)
        b_rows = []
        f_rows = []
        for _ in range(runs):
            bi, br, bs, bout = env.measure_module(binary, "base", src, path)
            decode_compiled_tuple(bout, images)
            b_rows.append((bi, br, bs))
            fi, fr, fs, fout = env.measure_module(binary, "fast", src, path)
            decode_compiled_tuple(fout, images)
            f_rows.append((fi, fr, fs))
        bi, br, bs = map(median, zip(*b_rows))
        fi, fr, fs = map(median, zip(*f_rows))
        print(f"  {label:25s} {bi/1e6:9.1f} {fi/1e6:9.1f} {bi/fi:6.2f}x {br/1024:7.1f}M {fr/1024:7.1f}M {bs:6.3f} {fs:6.3f}")

    # Losses / overhead / non-target controls.
    bare_coll_mod = """Module CollCtrl { Theory Core() {
      Types { Item; Bag; }
      Terms { One . |- "one" : Item; Pack . xs:HashBag(Item) |- "{" xs sep(",") "}" : Bag ![bare]; }
      Judgments { has(Bag); }
      Inferences {
        R1 . x:Item |- has({x});
        R2 . x:Item, y:Item |- has({x, y});
        R3 . x:Item, y:Item, z:Item |- has({x, y, z});
      }
    } }"""
    subst_mod = """Module SubstCtrl { Theory Core() {
      Types { Expr; }
      Terms { Zero . |- "zero" : Expr; Succ . x:Expr |- "s" x : Expr; }
      Judgments { ok(Expr); }
      Inferences {
        S1 . x:Expr | ok((subst ^y."Succ"(y) x)) |- ok(x);
        S2 . x:Expr | ok([x / #0] "Succ"("Succ"(#0))) |- ok(x);
      }
    } }"""
    refusal_mod = """Module RefCtrl { Theory Core() {
      Types { Expr; Other; }
      Terms { One . |- "one" : Expr; Two . |- "two" : Other; }
      Judgments { ok(Expr); }
      Inferences { Bad . |- ok("Two"); }
    } }"""

    loss_cases = [
        ("import-only overhead", '!(import! &self guest)\n!(== 1 1)\n', None),
        ("rewrite-only (guest_beta)", BETA_EXAMPLE.read_text(), None),
        ("fallback: bare collection",
         f'!(import! &self guest)\n!(guest:compile {json.dumps(bare_coll_mod)} "Core")\n', None),
        ("fallback: subst in inf",
         f'!(import! &self guest)\n!(guest:compile {json.dumps(subst_mod)} "Core")\n', None),
        ("refusal: ill-typed arg",
         f'!(import! &self guest)\n!(guest:compile {json.dumps(refusal_mod)} "Core")\n', None),
    ]
    print("\n=== 4. LOSSES, OVERHEAD & NON-TARGET CONTROLS (median of runs) ===")
    print(f"  {'control':25s} {'base(M)':>9s} {'fast(M)':>9s} {'ratio':>7s} {'delta(M)':>9s} {'b_RSS':>8s} {'f_RSS':>8s}")
    for label, src, path in loss_cases:
        b_rows = []
        f_rows = []
        for _ in range(runs):
            bi, br, bs, bout = env.measure_module(binary, "base", src, path)
            fi, fr, fs, fout = env.measure_module(binary, "fast", src, path)
            check(bout == fout, f"loss control mismatch on {label}")
            b_rows.append((bi, br, bs))
            f_rows.append((fi, fr, fs))
        bi, br, _ = map(median, zip(*b_rows))
        fi, fr, _ = map(median, zip(*f_rows))
        print(f"  {label:25s} {bi/1e6:9.1f} {fi/1e6:9.1f} {bi/fi:6.2f}x {(fi-bi)/1e6:+9.2f} {br/1024:7.1f}M {fr/1024:7.1f}M")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--all-profiles", action="store_true",
                        help="verify all 16 profiles in the correctness gate (default checks key profiles)")
    parser.add_argument("--verify-only", action="store_true",
                        help="run only the correctness and refusal parity gate")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    fast_text = FAST_PATH.read_text()

    env = WorkspaceEnv(fast_text)
    try:
        profiles_n, adv_n = verify_correctness_gate(env, binary, args.all_profiles)
        print(f"PASS: correctness gate ({profiles_n} exact profiles, {adv_n} adversarial/refusal checks, "
              f"replaced heads: {', '.join(env.replaced_heads)})", flush=True)
        if not args.verify_only:
            run_phase_breakdown(env, binary, args.runs)
            run_isolated_comparison(env, binary, args.runs)
            run_end_to_end_and_losses(env, binary, args.runs)
    finally:
        env.close()


if __name__ == "__main__":
    main()
