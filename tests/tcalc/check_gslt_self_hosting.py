#!/usr/bin/env python3
"""Self-hosting differential check of verbatim lib/gslt/ compiler passes on PeTTaHO.

Loads pure compiler passes verbatim from `lib/gslt/` (and pure list helpers from
`lib/lib_ast.metta`) via `cetta --lang petta --print-syntax atoms`, assembles each
showcase as a flat PeTTa program with real positive and negative compiler queries,
executes it on `langdef/definitions/ho/PeTTaHO.module` over Higher-Order Transform
(`runProgram`), replay-checks every derivation with `read-judgment`, and verifies
exact differential agreement against `cetta --lang petta --run-observation`.
"""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_petta_ho as ho
import check_petta_ho_definitions as defs_mod


def run_tcalc_local(binary: Path, program: str, queries: str, budget: int, timeout: int = 180):
    t0 = time.perf_counter()
    proc = subprocess.run(
        [str(binary), "--lang", "tcalc", "--profile", f"budget={budget}", "/dev/stdin"],
        input=program + "\n" + queries + "\n",
        cwd=ho.ROOT, text=True, capture_output=True, timeout=timeout,
    )
    dt_ms = (time.perf_counter() - t0) * 1000
    if proc.returncode != 0:
        raise RuntimeError(f"tcalc failed (rc={proc.returncode}): {proc.stderr[-400:]}")
    return proc.stdout.splitlines(), dt_ms


def replay_check_local(binary: Path, program: str, derivation: str, budget: int, timeout: int = 180):
    lines, dt_ms = run_tcalc_local(
        binary, program, f"(read-judgment {derivation})", budget=budget, timeout=timeout
    )
    checked = [l for l in lines if l.startswith("(judgment-proof checked ")]
    if len(checked) != 1:
        raise AssertionError(f"Replay failed: {lines[:3]}")
    return dt_ms, len(derivation)


def replay_must_reject_local(
    binary: Path, program: str, derivation: str, wrong_conclusion: str, budget: int, timeout: int = 180
):
    lines, _ = run_tcalc_local(
        binary,
        program,
        f"(read-judgment {derivation} (conclusion {wrong_conclusion}))",
        budget=budget,
        timeout=timeout,
    )
    rejected = [l for l in lines if l.startswith("(judgment-proof invalid")]
    if len(rejected) != 1:
        raise AssertionError(f"Expected forged conclusion to be rejected, got: {lines[:3]}")


def is_import_run(form) -> bool:
    return (
        isinstance(form, tuple)
        and len(form) == 2
        and form[0] == "run"
        and defs_mod.is_expr_list(form[1])
        and len(form[1]) >= 1
        and defs_mod.is_sym(form[1][0], "import!")
    )


class PatScopeTranslator:
    """Exact pattern-scoped translator from `--print-syntax atoms` to PeTTaHO terms.

    Each `let` / `let*` / `case` / `match` binds ONLY unbound variables that actually
    occur in its OWN pattern and nowhere outside its scope. For `case`, variables
    confined exclusively to the disjoint arms are isolated per-arm, preventing outer
    `let`/`let*` or enclosing equations from capturing inner branch pattern variables
    as live `fresh` variables.
    """

    def __init__(self):
        self.next_id = 0

    def fresh_ho_name(self, vk) -> str:
        self.next_id += 1
        base = "".join(ch if ch.isalnum() else "_" for ch in vk[0]) or "v"
        if base[0].isdigit():
            base = "v" + base
        return f"v_{base}_{self.next_id}"

    def _counts_of(self, nodes) -> dict:
        c: dict = {}
        for n in nodes:
            defs_mod.count_var_occurrences(n, c)
        return c

    def _pat_local_vars(self, pat_nodes, scope_nodes, env: dict, scope_counts: dict) -> list:
        pat_order: list = []
        for pn in pat_nodes:
            defs_mod.collect_vars(pn, pat_order)
        sc = self._counts_of(scope_nodes)
        return [
            vk for vk in pat_order
            if vk not in env and sc.get(vk, 0) == scope_counts.get(vk, 0)
        ]

    def tr_pat(self, node, env: dict, eq_fresh: dict) -> str:
        if defs_mod.is_sym(node):
            return defs_mod.enc_sym_name(defs_mod.unquote_str(node[1]))
        if defs_mod.is_var(node):
            vk = defs_mod.var_key(node)
            if vk not in env:
                if vk not in eq_fresh:
                    eq_fresh[vk] = self.fresh_ho_name(vk)
                return f'("var" {eq_fresh[vk]})'
            kind, hname = env[vk]
            return hname if kind == "atom" else f'("var" {hname})'
        if defs_mod.is_gnd(node):
            return ho.vint(int(defs_mod.unquote_str(node[1])))
        if defs_mod.is_str(node):
            return ho.vstr(defs_mod.unquote_str(node[1]))
        if defs_mod.is_expr_list(node):
            if len(node) == 3 and defs_mod.is_sym(node[0], "cons"):
                return ho.cons_cell(self.tr_pat(node[1], env, eq_fresh), self.tr_pat(node[2], env, eq_fresh))
            return ho.expr([self.tr_pat(ch, env, eq_fresh) for ch in node])
        raise ValueError(f"Unsupported pattern node: {node}")

    def tr_raw(self, node, env: dict) -> str:
        if defs_mod.is_sym(node):
            return defs_mod.enc_sym_name(defs_mod.unquote_str(node[1]))
        if defs_mod.is_var(node):
            vk = defs_mod.var_key(node)
            kind, hname = env[vk]
            return hname if kind == "atom" else f'("var" {hname})'
        if defs_mod.is_gnd(node):
            return ho.vint(int(defs_mod.unquote_str(node[1])))
        if defs_mod.is_str(node):
            return ho.vstr(defs_mod.unquote_str(node[1]))
        if defs_mod.is_expr_list(node):
            return ho.expr([self.tr_raw(ch, env) for ch in node])
        raise ValueError(f"Unsupported raw node: {node}")

    def tr_expr(self, node, env: dict, scope_counts: dict, eq_fresh: dict) -> str:
        if defs_mod.is_sym(node):
            return defs_mod.enc_sym_name(defs_mod.unquote_str(node[1]))
        if defs_mod.is_var(node):
            vk = defs_mod.var_key(node)
            if vk not in env:
                if vk not in eq_fresh:
                    eq_fresh[vk] = self.fresh_ho_name(vk)
                return f'("var" {eq_fresh[vk]})'
            kind, hname = env[vk]
            return hname if kind == "atom" else f'("var" {hname})'
        if defs_mod.is_gnd(node):
            return ho.vint(int(defs_mod.unquote_str(node[1])))
        if defs_mod.is_str(node):
            return ho.vstr(defs_mod.unquote_str(node[1]))
        if not defs_mod.is_expr_list(node):
            raise ValueError(f"Unsupported expr node: {node}")
        if len(node) == 0:
            return ho.expr([])

        head = node[0]
        # (let pat rhs body)
        if defs_mod.is_sym(head, "let") and len(node) == 4:
            pat, rhs, bd = node[1], node[2], node[3]
            rhs_t = self.tr_expr(rhs, env, scope_counts, eq_fresh)
            loc = self._pat_local_vars([pat], [pat, bd], env, scope_counts)
            env2 = dict(env)
            hnames = []
            for vk in loc:
                hn = self.fresh_ho_name(vk)
                env2[vk] = ("atom", hn)
                hnames.append(hn)
            cl = ho.rule(
                self.tr_pat(pat, env2, eq_fresh),
                ho.body(self.tr_expr(bd, env2, scope_counts, eq_fresh)),
            )
            for hn in reversed(hnames):
                cl = ho.bind(hn, cl)
            return ho.a_let(rhs_t, cl)

        # (let* ((p1 e1) ...) body)
        if defs_mod.is_sym(head, "let*") and len(node) == 3 and defs_mod.is_expr_list(node[1]):
            return self._tr_let_star(node[1], node[2], env, scope_counts, eq_fresh)

        # (case scrut ((p1 b1) ...))
        if defs_mod.is_sym(head, "case") and len(node) == 3 and defs_mod.is_expr_list(node[2]):
            scrut_t = self.tr_expr(node[1], env, scope_counts, eq_fresh)
            arms = node[2]
            arms_total = self._counts_of(arms)
            branches = []
            for arm in arms:
                assert defs_mod.is_expr_list(arm) and len(arm) == 2, arm
                pat, bd = arm[0], arm[1]
                # Disjoint-arm isolation: vars confined strictly to the arms of this
                # case have independent lifetimes per arm.
                arm_counts = self._counts_of([pat, bd])
                eff_counts = dict(scope_counts)
                for vk, ac in arm_counts.items():
                    if vk not in env and arms_total.get(vk, 0) == scope_counts.get(vk, 0):
                        eff_counts[vk] = ac
                loc = self._pat_local_vars([pat], [pat, bd], env, eff_counts)
                env2 = dict(env)
                hnames = []
                for vk in loc:
                    hn = self.fresh_ho_name(vk)
                    env2[vk] = ("atom", hn)
                    hnames.append(hn)
                cl = ho.rule(
                    self.tr_pat(pat, env2, eq_fresh),
                    ho.body(self.tr_expr(bd, env2, eff_counts, eq_fresh)),
                )
                for hn in reversed(hnames):
                    cl = ho.bind(hn, cl)
                branches.append(cl)
            return ho.a_case(scrut_t, branches)

        # (match space pat body) or (match space (, g1 ...) body)
        if defs_mod.is_sym(head, "match") and len(node) == 4:
            sp_t = self.tr_expr(node[1], env, scope_counts, eq_fresh)
            pat, bd = node[2], node[3]
            loc = self._pat_local_vars([pat], [pat, bd], env, scope_counts)
            env2 = dict(env)
            hnames = []
            for vk in loc:
                hn = self.fresh_ho_name(vk)
                env2[vk] = ("atom", hn)
                hnames.append(hn)
            if defs_mod.is_expr_list(pat) and len(pat) >= 2 and defs_mod.is_sym(pat[0], ","):
                conj = ho.c_done(self.tr_expr(bd, env2, scope_counts, eq_fresh))
                for g in reversed(pat[1:]):
                    conj = ho.c_goal(self.tr_pat(g, env2, eq_fresh), conj)
                for hn in reversed(hnames):
                    conj = ho.c_bind(hn, conj)
                return ho.a_conj_match(sp_t, conj)
            cl = ho.rule(
                self.tr_pat(pat, env2, eq_fresh),
                ho.body(self.tr_expr(bd, env2, scope_counts, eq_fresh)),
            )
            for hn in reversed(hnames):
                cl = ho.bind(hn, cl)
            return ho.a_match(sp_t, cl)

        # (quote inner)
        if defs_mod.is_sym(head, "quote") and len(node) == 2:
            q_vars: list = []
            defs_mod.collect_vars(node[1], q_vars)
            env_q = dict(env)
            for vk in q_vars:
                if vk not in env_q:
                    if vk not in eq_fresh:
                        eq_fresh[vk] = self.fresh_ho_name(vk)
                    env_q[vk] = ("var", eq_fresh[vk])
            return ho.expr([defs_mod.enc_sym_name("quote"), self.tr_raw(node[1], env_q)])

        return ho.expr([self.tr_expr(ch, env, scope_counts, eq_fresh) for ch in node])

    def _tr_let_star(self, pairs, final_body, env: dict, scope_counts: dict, eq_fresh: dict) -> str:
        if len(pairs) == 0:
            return f'("aLetStar" ("lsNil" {self.tr_expr(final_body, env, scope_counts, eq_fresh)}))'
        pair0 = pairs[0]
        assert defs_mod.is_expr_list(pair0) and len(pair0) == 2, pair0
        pat, rhs = pair0[0], pair0[1]
        rhs_t = self.tr_expr(rhs, env, scope_counts, eq_fresh)
        rest_pairs = pairs[1:]
        loc = self._pat_local_vars([pat], [pat, rest_pairs, final_body], env, scope_counts)
        env2 = dict(env)
        hnames = []
        for vk in loc:
            hn = self.fresh_ho_name(vk)
            env2[vk] = ("atom", hn)
            hnames.append(hn)
        rest_t = self._tr_let_star(rest_pairs, final_body, env2, scope_counts, eq_fresh)
        cl = ho.rule(self.tr_pat(pat, env2, eq_fresh), ho.body(rest_t))
        for hn in reversed(hnames):
            cl = ho.bind(hn, cl)
        return f'("aLetStar" ("lsCons" {rhs_t} {cl}))'


def translate_equation_scoped(lhs, rhs):
    assert defs_mod.is_expr_list(lhs) and len(lhs) >= 1 and defs_mod.is_sym(lhs[0]), lhs
    h_name = defs_mod.unquote_str(lhs[0][1])
    pats = lhs[1:]
    counts: dict = {}
    defs_mod.count_var_occurrences(lhs, counts)
    defs_mod.count_var_occurrences(rhs, counts)
    tr = PatScopeTranslator()

    head_vars: list = []
    for p in pats:
        defs_mod.collect_vars(p, head_vars)
    env: dict = {}
    head_hnames = []
    for vk in head_vars:
        hn = tr.fresh_ho_name(vk)
        env[vk] = ("atom", hn)
        head_hnames.append(hn)

    eq_fresh: dict = {}
    pat_t = ho.expr([tr.tr_pat(p, env, eq_fresh) for p in pats])
    rhs_t = tr.tr_expr(rhs, env, counts, eq_fresh)
    bd_t = ho.body(rhs_t)
    for hn in reversed(list(eq_fresh.values())):
        bd_t = ho.body_fresh(hn, bd_t)
    cl = ho.rule(pat_t, bd_t)
    for hn in reversed(head_hnames):
        cl = ho.bind(hn, cl)
    return defs_mod.enc_name(h_name), cl


def translate_query_scoped(expr_node) -> str:
    counts: dict = {}
    defs_mod.count_var_occurrences(expr_node, counts)
    tr = PatScopeTranslator()
    eq_fresh: dict = {}
    bd_t = ho.body(tr.tr_expr(expr_node, {}, counts, eq_fresh))
    for hn in reversed(list(eq_fresh.values())):
        bd_t = ho.body_fresh(hn, bd_t)
    return bd_t


def parse_metta_program_scoped(binary: Path, prog_path: Path):
    """Parse `.metta` via `--print-syntax atoms` using exact pattern-scoped lowering."""
    forms = parse_atoms_forms(binary, prog_path)
    defs, sigs, facts, queries = [], [], [], []
    for form in forms:
        if isinstance(form, tuple) and len(form) == 2 and form[0] == "run":
            queries.append(translate_query_scoped(form[1]))
        elif defs_mod.is_expr_list(form) and len(form) == 3 and defs_mod.is_sym(form[0], "="):
            defs.append(translate_equation_scoped(form[1], form[2]))
        elif (
            defs_mod.is_expr_list(form)
            and len(form) == 3
            and defs_mod.is_sym(form[0], ":")
            and defs_mod.is_sym(form[1])
            and defs_mod.is_expr_list(form[2])
            and len(form[2]) >= 2
            and defs_mod.is_sym(form[2][0], "->")
        ):
            h_name = defs_mod.unquote_str(form[1][1])
            param_types = form[2][1:-1]
            flags = [defs_mod.is_sym(t, "Atom") for t in param_types]
            if any(flags):
                sigs.append((defs_mod.enc_name(h_name), ho.type_mask(flags)))
            facts.append(defs_mod.translate_fact(form))
        else:
            facts.append(defs_mod.translate_fact(form))
    return defs, sigs, facts, queries


def form_defined_head(form):
    """Return the head symbol name for `(= (h ...) ...)` or `(: h ...)`, else None."""
    if not defs_mod.is_expr_list(form) or len(form) != 3:
        return None
    if defs_mod.is_sym(form[0], "="):
        lhs = form[1]
        if defs_mod.is_expr_list(lhs) and len(lhs) >= 1 and defs_mod.is_sym(lhs[0]):
            return defs_mod.unquote_str(lhs[0][1])
    if defs_mod.is_sym(form[0], ":") and defs_mod.is_sym(form[1]):
        return defs_mod.unquote_str(form[1][1])
    return None


def render_atoms_node(node) -> str:
    """Render a `--print-syntax atoms` AST node back to canonical PeTTa syntax."""
    if defs_mod.is_sym(node):
        return defs_mod.unquote_str(node[1])
    if defs_mod.is_var(node):
        return "$" + defs_mod.unquote_str(node[1])
    if defs_mod.is_gnd(node):
        return defs_mod.unquote_str(node[1])
    if defs_mod.is_str(node):
        return node[1]
    if isinstance(node, tuple) and len(node) == 2 and node[0] == "run":
        return "!" + render_atoms_node(node[1])
    if defs_mod.is_expr_list(node):
        return "(" + " ".join(render_atoms_node(ch) for ch in node) + ")"
    raise ValueError(f"Unsupported atoms AST node: {node}")


def parse_atoms_forms(binary: Path, metta_path: Path):
    proc = subprocess.run(
        [str(binary), "--lang", "petta", "--print-syntax", "atoms", str(metta_path)],
        capture_output=True, text=True, timeout=30, check=True,
    )
    return ho.parse_sexpr(proc.stdout)


def load_verbatim_module(binary: Path, src_path: Path, work: Path, only_heads=None):
    """Load verbatim definitions from `src_path` via `--print-syntax atoms`.

    Strips `!(import! ...)` directives. When `only_heads` is None and the source
    has no `!(import! ...)` directives, returns the raw file text verbatim;
    otherwise renders the kept AST forms and verifies exact AST round-trip via
    `--print-syntax atoms`.
    """
    forms = parse_atoms_forms(binary, src_path)
    had_imports = any(is_import_run(f) for f in forms)
    kept = [f for f in forms if not is_import_run(f)]

    if only_heads is not None:
        wanted = set(only_heads)
        kept = [f for f in kept if form_defined_head(f) in wanted]
        found = {form_defined_head(f) for f in kept}
        missing = sorted(wanted - found)
        if missing:
            raise AssertionError(f"Missing expected definitions {missing} in {src_path}")

    def_count = sum(
        1
        for f in kept
        if defs_mod.is_expr_list(f) and len(f) == 3 and defs_mod.is_sym(f[0], "=")
    )

    if only_heads is None and not had_imports:
        return src_path.read_text(), def_count

    rendered = "\n".join(render_atoms_node(f) for f in kept) + "\n"
    rt_path = work / f"rt_{src_path.stem}.metta"
    rt_path.write_text(rendered)
    rt_forms = parse_atoms_forms(binary, rt_path)
    if rt_forms != kept:
        raise AssertionError(f"AST round-trip mismatch while extracting from {src_path}")
    return rendered, def_count


def format_obs_tokens(toks) -> str:
    """Pretty-print a canonical observation token tuple for readable sanity assertions."""
    it = iter(toks)

    def read_one():
        kind, val = next(it)
        if kind == "symbol":
            return val
        if kind == "integer":
            return str(val)
        if kind == "string":
            return json.dumps(val, ensure_ascii=False)
        if kind == "variable":
            return f"$V{val}"
        if kind == "hole":
            return "<hole>"
        if kind == "expression":
            return "(" + " ".join(read_one() for _ in range(val)) + ")"
        return f"<{kind}:{val}>"

    return read_one()


SHOWCASES = [
    {
        "name": "1_unification",
        "title": "Scoped HO & Eigenvariable Unifier (lib/gslt/binding/unification.metta)",
        "batch_size": 3,
        "sources": [
            (
                "lib/gslt/binding/unification.metta",
                (
                    "logic:lookup-var",
                    "logic:deref",
                    "logic:is-ground",
                    "logic:is-ground-list",
                    "logic:check-bind",
                    "logic:inspect",
                    "logic:inspect-two",
                    "logic:inspect-list",
                    "logic:unify-two",
                    "logic:unify",
                    "logic:unify-list",
                ),
            ),
        ],
        "queries": [
            # 1. Positive: alpha-equivalent lambda + bvar + valid Eigen (level 1 <= 2)
            '!(logic:unify (lambda x (apply f (LCons (LVar 1 2) (LCons (bvar 0) LNil)))) '
            '(lambda y (apply f (LCons (apply g (LCons (Eigen e0 1) LNil)) (LCons (bvar 0) LNil)))) '
            'LNil 10)',
            # 2. Positive: Miller-style level lowering (LVar 2 at level 3 lowered to level 1)
            '!(logic:unify (LVar 1 1) '
            '(apply pair (LCons (LVar 2 3) (LCons (Eigen e0 0) LNil))) LNil 10)',
            # 3. Negative: dangling bvar outside lambda is refused
            '!(logic:unify (LVar 1 2) (bvar 0) LNil 10)',
            # 4. Negative: direct occurs-check refusal via logic:check-bind
            '!(logic:check-bind 1 2 (apply f (LCons (LVar 1 2) LNil)) LNil 10)',
            # 5. Negative: cyclic LVar occurs-check refusal via logic:unify
            '!(logic:unify (LVar 1 2) (apply f (LCons (LVar 1 2) LNil)) LNil 10)',
            # 6. Negative: direct eigenvariable level-escape refusal (Eigen lvl 2 > LVar lvl 1)
            '!(logic:unify (LVar 1 1) (apply f (LCons (Eigen e1 2) LNil)) LNil 10)',
            # 7. Negative: indirect eigenvariable escape through existing substitution
            '!(logic:unify (LVar 1 1) (apply f (LCons (LVar 2 3) LNil)) '
            '(LCons (Bind 2 (Eigen e1 3)) LNil) 10)',
            # 8. Positive: sort-arrow unification exercising logic:unify-two & logic:inspect-two
            '!(logic:unify (sort-arrow (LVar 1 1) (apply Int LNil)) '
            '(sort-arrow (apply Nat LNil) (LVar 2 1)) LNil 10)',
            # 9. Negative: logic:unify-list arity mismatch refusal
            '!(logic:unify-list (LCons (LVar 1 1) LNil) LNil LNil 10)',
            # 10. Positive: multi-arg logic:unify-list + logic:deref chain + logic:is-ground
            '!(case (logic:unify-list '
            '(LCons (LVar 1 3) (LCons (LVar 2 2) (LCons (LVar 3 1) LNil))) '
            '(LCons (LVar 2 2) (LCons (LVar 3 1) (LCons (apply c LNil) LNil))) LNil 10) '
            '(((OkS $s $n) (Resolved (logic:deref $s (LVar 1 3)) '
            '(logic:is-ground $s (LVar 1 3)) (logic:is-ground $s (LVar 9 1)) $n)) '
            '(Fail Fail)))',
        ],
        "expected": [
            "(OkS (LCons (Bind 1 (apply g (LCons (Eigen e0 1) LNil))) LNil) 10)",
            "(OkS (LCons (Bind 1 (apply pair (LCons (LVar 2 3) (LCons (Eigen e0 0) LNil)))) "
            "(LCons (Bind 2 (LVar 10 1)) LNil)) 11)",
            "Fail",
            "Fail",
            "Fail",
            "Fail",
            "Fail",
            "(OkS (LCons (Bind 2 (apply Int LNil)) (LCons (Bind 1 (apply Nat LNil)) LNil)) 10)",
            "Fail",
            "(Resolved (apply c LNil) true false 10)",
        ],
    },
    {
        "name": "2_priorities",
        "title": "Operator-Precedence & Cycle-Detection Pass (priorities + sequences + lib_ast)",
        "sources": [
            ("lib/gslt/presentation/priorities.metta", None),
            ("lib/gslt/syntax/sequences.metta", None),
            (
                "lib/lib_ast.metta",
                (
                    "ast:list-append",
                    "ast:list-length",
                    "ast:list-length-acc",
                    "ast:list-reverse",
                    "ast:list-reverse-acc",
                ),
            ),
        ],
        "queries": [
            # 1. Positive: right Pow > left Mul > left Add and order:compare across all relations
            '!(case (order:levels '
            '(LCons (LCons (note:group right (LCons Pow LNil)) '
            '(LCons (note:group left (LCons Mul LNil)) '
            '(LCons (note:group left (LCons Add LNil)) LNil))) LNil)) '
            '(((note:order $lvls) '
            '(Cmp (order:compare $lvls Pow Mul) '
            '(order:compare $lvls Add Mul) '
            '(order:compare $lvls Add Add) '
            '(order:compare $lvls Pow Pow) '
            '(order:compare $lvls Foo Add))) '
            '($other $other)))',
            # 2. Positive: non-associative operator level returns apart on self-comparison
            '!(case (order:levels '
            '(LCons (LCons (note:group none (LCons Eq LNil)) LNil) LNil)) '
            '(((note:order $lvls) (order:compare $lvls Eq Eq)) '
            '($other $other)))',
            # 3. Negative: contradictory precedence cycle (A > B and B > A) refused via order:on-cycle
            '!(order:levels '
            '(LCons (LCons (note:group left (LCons A LNil)) (LCons (note:group left (LCons B LNil)) LNil)) '
            '(LCons (LCons (note:group left (LCons B LNil)) (LCons (note:group left (LCons A LNil)) LNil)) LNil)))',
            # 4. Negative: mixed left/right associativity at same level refused via order:both-sides
            '!(order:levels '
            '(LCons (LCons (note:group left (LCons Plus LNil)) LNil) '
            '(LCons (LCons (note:group right (LCons Plus LNil)) LNil) LNil)))',
        ],
        "expected": [
            "(Cmp tighter looser left right none)",
            "apart",
            '(gslt:bad "the priorities contradict each other" (LCons B (LCons A LNil)))',
            '(gslt:bad "operators of one level repeat from the left and from the right" (LCons Plus LNil))',
        ],
    },
    {
        "name": "3_nullary_diagnostics",
        "title": "Nullary-Constructor Scope Resolver & Refusal Scanner (nullary_heads + diagnostics)",
        "sources": [
            ("lib/gslt/syntax/sequences.metta", ("gslt:member",)),
            ("lib/gslt/syntax/nullary_heads.metta", None),
            ("lib/gslt/syntax/diagnostics.metta", None),
        ],
        "queries": [
            # 1. Positive: resolve free nullary Zero while keeping bound x and non-nullary y as fvar
            '!(gslt:resolve (LCons Zero (LCons Nil LNil)) (LCons x LNil) '
            '(apply Pair (LCons (fvar Zero) (LCons (fvar x) (LCons (fvar y) LNil)))))',
            # 2. Positive: resolve inside lambda / subst / coll
            '!(gslt:resolve (LCons Zero LNil) LNil '
            '(lambda hint (subst (apply Succ (LCons (fvar Zero) LNil)) (fvar z))))',
            # 3. Positive + Shadowing: outside allof both Zero & One resolve; inside (allof Nat Zero ...) Zero stays bound
            '!(gslt:resolve-premise (LCons Zero (LCons One LNil)) LNil '
            '(step (fvar Zero) (fvar One)))',
            '!(gslt:resolve-premise (LCons Zero (LCons One LNil)) LNil '
            '(allof Nat Zero (step (fvar Zero) (fvar One))))',
            # 4. Diagnostic hit (direct)
            '!(gslt:bad-in (gslt:bad "duplicate rule" Foo))',
            # 5. Diagnostic hit (deeply nested AST)
            '!(gslt:bad-in (theory T (rules (r1 ok) (r2 (gslt:bad "unknown sort" Missing)))))',
            # 6. Diagnostic clean miss on nested AST with empty tuple and integer
            '!(gslt:bad-in (theory T (rules (r1 ok) (r2 ())) 42))',
            # 7. Atom-typed rest parameter test: tail of (prove S A = B) is (= B), must not evaluate =
            '!(gslt:bad-in (prove S A = B))',
            '!(gslt:bad-in (prove S A = (gslt:bad "bad rhs" B)))',
        ],
        "expected": [
            "(apply Pair (LCons (apply Zero LNil) (LCons (fvar x) (LCons (fvar y) LNil))))",
            "(lambda hint (subst (apply Succ (LCons (apply Zero LNil) LNil)) (fvar z)))",
            "(step (apply Zero LNil) (apply One LNil))",
            "(allof Nat Zero (step (fvar Zero) (apply One LNil)))",
            '(some (gslt:bad "duplicate rule" Foo))',
            '(some (gslt:bad "unknown sort" Missing))',
            "none",
            "none",
            '(some (gslt:bad "bad rhs" B))',
        ],
    },
    {
        "name": "4_diagonal",
        "title": "Cantor Diagonal Route Enumerator (lib/gslt/families/diagonal.metta)",
        "sources": [
            ("lib/gslt/families/diagonal.metta", None),
        ],
        "queries": [
            "!(gslt:route-pair-at 0 0)",
            "!(gslt:route-pair-at 1 0)",
            "!(gslt:route-pair-at 2 0)",
            "!(gslt:route-pair-at 3 0)",
            "!(gslt:route-pair-at 4 0)",
            "!(gslt:route-pair-at 5 0)",
        ],
        "expected": [
            "(Pair 0 0)",
            "(Pair 1 0)",
            "(Pair 0 1)",
            "(Pair 2 0)",
            "(Pair 1 1)",
            "(Pair 0 2)",
        ],
    },
]


def run_showcase(binary: Path, petta_prog: str, source_root: Path, work: Path, spec: dict, budget: int):
    chunks = []
    total_defs = 0
    for rel_path, only_heads in spec["sources"]:
        src_path = source_root / rel_path
        if not src_path.is_file():
            raise FileNotFoundError(f"Source module not found: {src_path}")
        text, n_defs = load_verbatim_module(binary, src_path, work, only_heads=only_heads)
        chunks.append(text.rstrip())
        total_defs += n_defs

    defs_prefix = "\n\n".join(chunks)
    all_queries = spec["queries"]
    all_expected = spec["expected"]
    bsize = spec.get("batch_size") or len(all_queries)

    total_matched = 0
    total_queries = len(all_queries)
    total_steps = 0
    total_run_ms = 0.0
    total_replay_ms = 0.0
    total_proof_bytes = 0
    derivation_count = 0
    verdict = "agree"
    detail = ""

    for b_idx, start in enumerate(range(0, total_queries, bsize), start=1):
        sub_qs = all_queries[start : start + bsize]
        sub_exp = all_expected[start : start + bsize]
        flat_text = defs_prefix + "\n\n" + "\n".join(sub_qs) + "\n"
        prog_path = work / f"showcase_{spec['name']}_b{b_idx}.metta"
        prog_path.write_text(flat_text)

        engine_qs = defs_mod.run_engine_observation(binary, prog_path, work)
        defs, sigs, facts, queries = parse_metta_program_scoped(binary, prog_path)
        assert len(queries) == len(sub_qs), (spec["name"], b_idx, len(queries), len(sub_qs))

        q = (
            f"(derive runProgram {ho.mk_prog(defs, sigs)} {defs_mod.enc_store(facts)} "
            f"{defs_mod.enc_bodies(queries)} (shared))"
        )
        lines, run_ms = run_tcalc_local(binary, petta_prog, q, budget=budget, timeout=180)
        total_run_ms += run_ms
        q_lines = [l for l in lines if l.startswith("(queried ")]
        if q_lines != ["(queried runProgram answered)"]:
            status_tok = q_lines[0] if q_lines else "no-queried-line"
            return {
                "name": spec["name"],
                "title": spec["title"],
                "defs": total_defs,
                "status": "budget-ceiling" if "incomplete" in status_tok else "error",
                "matched": f"{total_matched}/{total_queries}",
                "steps": total_steps,
                "run_ms": total_run_ms,
                "replay_ok": False,
                "replay_ms": total_replay_ms,
                "proof_bytes": total_proof_bytes,
                "derivations": derivation_count,
                "detail": f"batch {b_idx}: {status_tok} (budget={budget})",
            }

        ans_lines = [l for l in lines if l.startswith("(answer ")]
        der_lines = [l for l in lines if l.startswith("(derivation ")]
        assert len(ans_lines) == 1 and len(der_lines) == 1, (
            spec["name"], b_idx, len(ans_lines), len(der_lines)
        )

        ho_qs, nsteps = defs_mod.dec_query_results(ans_lines[0], der_lines[0])
        b_verdict, b_matched, b_detail = defs_mod.compare_runs(engine_qs, ho_qs)
        total_steps += nsteps
        total_matched += b_matched

        if b_verdict not in ("agree", "agree-up-to-order"):
            verdict = b_verdict
            detail = f"batch {b_idx}: {b_detail}"
        else:
            if b_verdict == "agree-up-to-order" and verdict == "agree":
                verdict = "agree-up-to-order"
            for q_off, (want, (ok, ans_list, out_bytes, reason)) in enumerate(
                zip(sub_exp, ho_qs), start=1
            ):
                if not ok or out_bytes != b"" or len(ans_list) != 1:
                    verdict = "unexpected-answer"
                    detail = (
                        f"q{start + q_off} ok={ok} reason={reason} "
                        f"n_ans={len(ans_list)} out={out_bytes!r}"
                    )
                    break
                got_str = format_obs_tokens(ans_list[0])
                if got_str != want:
                    verdict = "unexpected-answer"
                    detail = f"q{start + q_off} expected={want} got={got_str}"
                    break

        replay_ms, proof_bytes = replay_check_local(
            binary, petta_prog, der_lines[0], budget=max(budget, 50000000), timeout=180
        )
        total_replay_ms += replay_ms
        total_proof_bytes += proof_bytes
        derivation_count += 1

        if spec["name"] == "4_diagonal" and b_idx == 1:
            replay_must_reject_local(
                binary,
                petta_prog,
                der_lines[0],
                f'(runProgram {ho.mk_prog(defs, sigs)} {defs_mod.enc_store(facts)} {defs_mod.enc_bodies(queries)} ("qrNil"))',
                budget=max(budget, 50000000),
                timeout=180,
            )

        if verdict not in ("agree", "agree-up-to-order"):
            break

    return {
        "name": spec["name"],
        "title": spec["title"],
        "defs": total_defs,
        "status": verdict,
        "matched": f"{total_matched}/{total_queries}",
        "steps": total_steps,
        "run_ms": total_run_ms,
        "replay_ok": derivation_count > 0,
        "replay_ms": total_replay_ms,
        "proof_bytes": total_proof_bytes,
        "derivations": derivation_count,
        "detail": detail,
    }


GOAL_DIRECTED_LET_PROBES = """(= (dupFresh) ($w $w))
(= (myid $v) $v)
(= (trick1) (Pair $w (Pair $w (println! "SIDE"))))
(= (trick2) (Pair $w (+ $w 10)))
(= (trick3) (Pair (myid $w) (+ $w 10)))
(= (trick4) (cons $w (+ $w 10)))
(= (trick5) (Pair $w (Pair $w (println! "SIDE"))))
(= (trick6) (Pair $w (Pair $w (/ 1 0))))
(= (trick7) (Pair $w (car-atom $w)))
(= (trickCons) (Pair $w (car-atom $w)))
(= (trickConsCdr) (Pair $w (cdr-atom $w)))
(= (trickConsDecons) (Pair $w (decons-atom $w)))
(= (trickBacktrackSameW) (Pair $w (superpose ((Pair $w 1) (Pair $w 2)))))
(= (trickBacktrackWild) (Pair $w (superpose ((car-atom $w) (cdr-atom $w)))))
!(let (Pair $x $y) (Pair 1 (+ $x 10)) ($x $y))
!(let (A $x) (B (println! "SIDE")) $x)
!(let (A $x) (B (/ 1 0)) $x)
!(let (cons 1 $t) (cons 2 (println! "SIDE")) $t)
!(let (A $x) (superpose ((A 1) (B (println! "SIDE")))) $x)
!(let (A $x) (superpose ((let $_ (println! 1) (A 10)) (let $_ (println! 2) (A 20)))) (println! $x))
!(let (Pair (A $x) $w) (Pair $w (B (println! "SIDE"))) $x)
!(let (A $x) $y (pair $x $y))
!(let (A $y $x) $y $x)
!(let (Pair $x $x) (Pair (A 1) (B (println! "SIDE"))) $x)
!(let (Pair (A B) $y) (Pair (dupFresh) (println! "SIDE")) $y)
!(let (Pair 1 (Pair 2 $x)) (trick1) $x)
!(let (Pair 1 $x) (trick2) $x)
!(let (Pair 1 $x) (trick3) $x)
!(let (cons 1 $t) (trick4) $t)
!(let (Pair (A $x) (Pair (B $y) $z)) (trick5) ($x $y $z))
!(let (Pair (A $x) (Pair (B $y) $z)) (trick6) ($x $y $z))
!(let (Pair (A $x) $r) (trick7) $r)
!(let (Pair ((A $x) (B $z)) $y) (Pair (dupFresh) (println! "SIDE")) $y)
!(car-atom (cons 1 2))
!(cdr-atom (cons 1 2))
!(decons-atom (cons 1 2))
!(car-atom (cons 1 $t))
!(cdr-atom (cons 1 $t))
!(decons-atom (cons 1 $t))
!(let (Pair (cons $h $t) $r) (trickCons) ($h $r))
!(let (Pair (cons $h $t) $r) (trickConsCdr) ($t $r))
!(let (Pair (cons $h $t) $r) (trickConsDecons) ($h $t $r))
!(let (Pair 1 (Pair 1 $x)) (trickBacktrackSameW) $x)
!(let (Pair (A $x) $r) (trickBacktrackWild) ($x $r))
!(let (Pair (cons $h $t) $r) (trickBacktrackWild) ($h $t $r))
"""


def run_goal_directed_let_check(binary: Path, petta_prog: str, work: Path, budget: int):
    prog_path = work / "goal_directed_let_probes.metta"
    prog_path.write_text(GOAL_DIRECTED_LET_PROBES)
    engine_qs = defs_mod.run_engine_observation(binary, prog_path, work)
    defs, sigs, facts, queries = parse_metta_program_scoped(binary, prog_path)
    q = (
        f"(derive runProgram {ho.mk_prog(defs, sigs)} {defs_mod.enc_store(facts)} "
        f"{defs_mod.enc_bodies(queries)} (shared))"
    )
    lines, run_ms = run_tcalc_local(binary, petta_prog, q, budget=budget, timeout=120)
    q_lines = [l for l in lines if l.startswith("(queried ")]
    if q_lines != ["(queried runProgram answered)"]:
        raise AssertionError(f"Goal-directed let probes failed: {q_lines}")
    ans_lines = [l for l in lines if l.startswith("(answer ")]
    der_lines = [l for l in lines if l.startswith("(derivation ")]
    ho_qs, nsteps = defs_mod.dec_query_results(ans_lines[0], der_lines[0])
    verdict, matched, detail = defs_mod.compare_runs(engine_qs, ho_qs)
    if verdict != "agree":
        raise AssertionError(f"Goal-directed let probes diverged: {verdict} ({matched}/{len(engine_qs)}) {detail}")
    replay_ms, proof_bytes = replay_check_local(
        binary, petta_prog, der_lines[0], budget=max(budget, 50000000), timeout=120
    )
    print(
        f"  {verdict:<17} {'0_goal_let_probes':<23} defs=0   "
        f"q={matched}/{len(engine_qs):<4} steps={nsteps:<7} "
        f"run={run_ms:7.1f}ms  replay=OK ({replay_ms:.1f}ms, {proof_bytes}B)",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path, help="path to cetta binary")
    parser.add_argument("work", type=Path, help="working directory for compiled outputs")
    parser.add_argument(
        "--compiler-root",
        type=Path,
        default=ho.ROOT,
        help="root containing lib/tcalc_gslt_transform.metta",
    )
    parser.add_argument(
        "--source-root",
        type=Path,
        default=ho.ROOT,
        help="root containing verbatim lib/gslt/ and lib/lib_ast.metta sources",
    )
    parser.add_argument("--budget", type=int, default=10000000000, help="tcalc budget per showcase")
    parser.add_argument("--filter", type=str, default="", help="only run showcases containing substring")
    args = parser.parse_args()

    binary = args.cetta.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    compiler_root = args.compiler_root.resolve(strict=True)
    source_root = args.source_root.resolve(strict=True)

    selected = [s for s in SHOWCASES if not args.filter or args.filter in s["name"]]
    assert selected, f"No showcases matched filter {args.filter!r}"

    out = work / "PeTTaHO.tcalc"
    rules, frames, c_ms, petta_prog = ho.compile_module(
        binary, ho.HO_DIR / "PeTTaHO.module", out, work, compiler_root=compiler_root
    )
    print(
        f"COMPILED PeTTaHO.module: {rules} rules, {frames} frames, "
        f"{len(petta_prog)}B in {c_ms:.1f}ms",
        flush=True,
    )

    reference = Path(ho.petta_reference(binary))
    if not args.filter:
        run_goal_directed_let_check(reference, petta_prog, work, budget=args.budget)

    rows = []
    for spec in selected:
        row = run_showcase(reference, petta_prog, source_root, work, spec, budget=args.budget)
        rows.append(row)
        extra = f"  [{row['detail']}]" if row["detail"] else ""
        replay_str = (
            f"OK ({row['replay_ms']:.1f}ms, {row['proof_bytes']}B)"
            if row["replay_ok"]
            else "FAIL"
        )
        print(
            f"  {row['status']:<17} {row['name']:<23} defs={row['defs']:<3} "
            f"q={row['matched']:<6} steps={row['steps']:<7} "
            f"run={row['run_ms']:7.1f}ms  replay={replay_str}{extra}",
            flush=True,
        )

    agreed = sum(1 for r in rows if r["status"] == "agree" and r["replay_ok"])
    print(f"\nSELF-HOSTING SUMMARY: {agreed}/{len(rows)} exact agree + read-judgment replay verified")
    return 0 if agreed == len(rows) else 1


if __name__ == "__main__":
    sys.exit(main())
