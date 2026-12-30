#!/usr/bin/env python3
"""Automatic .metta -> PeTTaHO frontend and differential check against CeTTa.

Uses `cetta --lang petta --print-syntax atoms FILE` (no hand-written parser) to
translate every file in `tests/definitions/petta/*.metta` into `PeTTaHO.module`
`runProgram` queries, executes them on Higher-Order Transform, replay-checks every
passing derivation with `read-judgment`, and compares per-query answers (as bags up
to variable alpha-renaming and unobserved space handles), printed output bytes, and
success/fault status against `cetta --lang petta --run-observation`.
"""

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_petta_ho as ho


DEF_TESTS_DIR = ho.ROOT / "tests/definitions/petta"

NAME_TO_BUILTIN = {
    "true": "nTrue",
    "false": "nFalse",
    "&self": "nSelf",
    "Empty": "nEmptySym",
    "Symbol": "nSym",
    "Variable": "nVar",
    "Expression": "nExpr",
    "Grounded": "nGrounded",
    "let": "nLet",
    "let*": "nLetStar",
    "case": "nCase",
    "match": "nMatch",
    "if": "nIf",
    "progn": "nProgn",
    "prog1": "nProg1",
    "superpose": "nSuperpose",
    "collapse": "nCollapse",
    "unique": "nUnique",
    "empty": "nEmpty",
    "quote": "nQuote",
    "eval": "nEval",
    "test": "nTest",
    "println!": "nPrintln",
    "cons": "nCons",
    "==": "nEq",
    "!=": "nNeq",
    "not": "nNot",
    "and": "nAnd",
    "or": "nOr",
    "+": "nAdd",
    "-": "nSub",
    "*": "nMul",
    "%": "nMod",
    "/": "nDiv",
    "<": "nLt",
    "<=": "nLe",
    ">": "nGt",
    ">=": "nGe",
    "int:and": "nIntAnd",
    "int:or": "nIntOr",
    "int:xor": "nIntXor",
    "int:shift-left": "nIntShl",
    "int:shift-right": "nIntShr",
    "int:bit-length": "nIntBitLen",
    "str:concat": "nStrConcat",
    "cons-atom": "nConsAtom",
    "decons-atom": "nDeconsAtom",
    "car-atom": "nCarAtom",
    "cdr-atom": "nCdrAtom",
    "size-atom": "nSizeAtom",
    "index-atom": "nIndexAtom",
    "reverse": "nReverse",
    "is-member": "nIsMember",
    "unique-atom": "nUniqueAtom",
    "union-atom": "nUnionAtom",
    "sort-atom": "nSortAtom",
    "msort": "nMsort",
    "get-metatype": "nGetMetatype",
    "new-space": "nNewSpace",
    "add-atom": "nAddAtom",
    "remove-atom": "nRemoveAtom",
    "get-atoms": "nGetAtoms",
    "get-state": "nGetState",
    "change-state!": "nChangeState",
}


# ── Parsing `--print-syntax atoms` into structured AST & HO PeTTaHO terms ────

def unquote_str(tok: str) -> str:
    return json.loads(tok)


def is_sym(node, name: str | None = None) -> bool:
    if not (isinstance(node, tuple) and len(node) == 2 and node[0] == "sym"):
        return False
    if name is None:
        return True
    return unquote_str(node[1]) == name


def is_var(node) -> bool:
    return isinstance(node, tuple) and len(node) == 3 and node[0] == "var"


def var_key(node):
    return (unquote_str(node[1]), int(node[2]))


def is_gnd(node) -> bool:
    return isinstance(node, tuple) and len(node) == 2 and node[0] == "gnd"


def is_str(node) -> bool:
    return isinstance(node, tuple) and len(node) == 2 and node[0] == "str"


def is_expr_list(node) -> bool:
    if not isinstance(node, tuple):
        return False
    if len(node) == 0:
        return True
    return node[0] not in ("sym", "var", "gnd", "str", "run")


def enc_name(name: str) -> str:
    if name in NAME_TO_BUILTIN:
        return f'("{NAME_TO_BUILTIN[name]}")'
    return ho.uname(name)


def enc_sym_name(name: str) -> str:
    return f'("sym" {enc_name(name)})'


def collect_vars(node, out: list):
    """Collect distinct var_keys in left-to-right pre-order."""
    if is_var(node):
        vk = var_key(node)
        if vk not in out:
            out.append(vk)
    elif is_expr_list(node):
        for ch in node:
            collect_vars(ch, out)


def count_var_occurrences(node, counts: dict):
    """Count total syntactic occurrences of each var_key in `node`."""
    if is_var(node):
        vk = var_key(node)
        counts[vk] = counts.get(vk, 0) + 1
    elif is_expr_list(node):
        for ch in node:
            count_var_occurrences(ch, counts)


class ScopeTranslator:
    """Translates `--print-syntax atoms` trees to HO PeTTaHO terms with exact clause scoping.

    Variables occurring solely inside one `let`/`let*`/`case`/`match` clause's pattern+body
    are bound locally on that clause (enabling zero-fresh `kLetVar` and immediate bound-var
    elimination); variables shared across multiple sites or appearing in RHS/scrutinee stay
    bound at the enclosing equation or query level.
    """

    def __init__(self, total_counts: dict):
        self.total_counts = total_counts
        self.next_id = 0

    def fresh_ho_name(self, vk) -> str:
        self.next_id += 1
        base = "".join(ch if ch.isalnum() else "_" for ch in vk[0]) or "v"
        if base[0].isdigit():
            base = "v" + base
        return f"v_{base}_{self.next_id}"

    def local_vars_for(self, subnodes, outer_env: dict) -> list:
        """Return distinct var_keys appearing inside `subnodes` and NOWHERE outside them."""
        sub_counts: dict = {}
        order: list = []
        for sn in subnodes:
            count_var_occurrences(sn, sub_counts)
            collect_vars(sn, order)
        return [
            vk for vk in order
            if vk not in outer_env and sub_counts.get(vk, 0) == self.total_counts.get(vk, 0)
        ]

    def tr_pat(self, node, env: dict) -> str:
        if is_sym(node):
            return enc_sym_name(unquote_str(node[1]))
        if is_var(node):
            vk = var_key(node)
            kind, hname = env[vk]
            return hname if kind == "atom" else f'("var" {hname})'
        if is_gnd(node):
            return ho.vint(int(unquote_str(node[1])))
        if is_str(node):
            return ho.vstr(unquote_str(node[1]))
        if is_expr_list(node):
            if len(node) == 3 and is_sym(node[0], "cons"):
                return ho.cons_cell(self.tr_pat(node[1], env), self.tr_pat(node[2], env))
            return ho.expr([self.tr_pat(ch, env) for ch in node])
        raise ValueError(f"Unsupported pattern node: {node}")

    def tr_expr(self, node, env: dict) -> str:
        if is_sym(node):
            return enc_sym_name(unquote_str(node[1]))
        if is_var(node):
            vk = var_key(node)
            kind, hname = env[vk]
            return hname if kind == "atom" else f'("var" {hname})'
        if is_gnd(node):
            return ho.vint(int(unquote_str(node[1])))
        if is_str(node):
            return ho.vstr(unquote_str(node[1]))
        if not is_expr_list(node):
            raise ValueError(f"Unsupported expr node: {node}")
        if len(node) == 0:
            return ho.expr([])

        head = node[0]
        # (let pat rhs body)
        if is_sym(head, "let") and len(node) == 4:
            pat, rhs, bd = node[1], node[2], node[3]
            rhs_t = self.tr_expr(rhs, env)
            loc = self.local_vars_for([pat, bd], env)
            env2 = dict(env)
            hnames = []
            for vk in loc:
                hn = self.fresh_ho_name(vk)
                env2[vk] = ("atom", hn)
                hnames.append(hn)
            cl = ho.rule(self.tr_pat(pat, env2), ho.body(self.tr_expr(bd, env2)))
            for hn in reversed(hnames):
                cl = ho.bind(hn, cl)
            return ho.a_let(rhs_t, cl)

        # (let* ((p1 e1) ...) body)
        if is_sym(head, "let*") and len(node) == 3 and is_expr_list(node[1]):
            return self._tr_let_star(node[1], node[2], env)

        # (case scrut ((p1 b1) ...))
        if is_sym(head, "case") and len(node) == 3 and is_expr_list(node[2]):
            scrut_t = self.tr_expr(node[1], env)
            branches = []
            for arm in node[2]:
                assert is_expr_list(arm) and len(arm) == 2, arm
                pat, bd = arm[0], arm[1]
                loc = self.local_vars_for([pat, bd], env)
                env2 = dict(env)
                hnames = []
                for vk in loc:
                    hn = self.fresh_ho_name(vk)
                    env2[vk] = ("atom", hn)
                    hnames.append(hn)
                cl = ho.rule(self.tr_pat(pat, env2), ho.body(self.tr_expr(bd, env2)))
                for hn in reversed(hnames):
                    cl = ho.bind(hn, cl)
                branches.append(cl)
            return ho.a_case(scrut_t, branches)

        # (match space pat body) or (match space (, g1 ...) body)
        if is_sym(head, "match") and len(node) == 4:
            sp_t = self.tr_expr(node[1], env)
            pat, bd = node[2], node[3]
            loc = self.local_vars_for([pat, bd], env)
            env2 = dict(env)
            hnames = []
            for vk in loc:
                hn = self.fresh_ho_name(vk)
                env2[vk] = ("atom", hn)
                hnames.append(hn)
            if is_expr_list(pat) and len(pat) >= 2 and is_sym(pat[0], ","):
                conj = ho.c_done(self.tr_expr(bd, env2))
                for g in reversed(pat[1:]):
                    conj = ho.c_goal(self.tr_pat(g, env2), conj)
                for hn in reversed(hnames):
                    conj = ho.c_bind(hn, conj)
                return ho.a_conj_match(sp_t, conj)
            cl = ho.rule(self.tr_pat(pat, env2), ho.body(self.tr_expr(bd, env2)))
            for hn in reversed(hnames):
                cl = ho.bind(hn, cl)
            return ho.a_match(sp_t, cl)

        # (quote inner) — translate inner as raw syntax (preserves symbols/vars/lists)
        if is_sym(head, "quote") and len(node) == 2:
            return ho.expr([enc_sym_name("quote"), self.tr_raw(node[1], env)])

        return ho.expr([self.tr_expr(ch, env) for ch in node])

    def tr_raw(self, node, env: dict) -> str:
        """Translate inside `quote` or bare facts purely structurally without lowering special forms."""
        if is_sym(node):
            return enc_sym_name(unquote_str(node[1]))
        if is_var(node):
            vk = var_key(node)
            kind, hname = env[vk]
            return hname if kind == "atom" else f'("var" {hname})'
        if is_gnd(node):
            return ho.vint(int(unquote_str(node[1])))
        if is_str(node):
            return ho.vstr(unquote_str(node[1]))
        if is_expr_list(node):
            return ho.expr([self.tr_raw(ch, env) for ch in node])
        raise ValueError(f"Unsupported quoted/data node: {node}")

    def _tr_let_star(self, pairs, final_body, env: dict) -> str:
        if len(pairs) == 0:
            return f'("aLetStar" ("lsNil" {self.tr_expr(final_body, env)}))'
        pair0 = pairs[0]
        assert is_expr_list(pair0) and len(pair0) == 2, pair0
        pat, rhs = pair0[0], pair0[1]
        rhs_t = self.tr_expr(rhs, env)
        rest_pairs = pairs[1:]
        loc = self.local_vars_for([pat, rest_pairs, final_body], env)
        env2 = dict(env)
        hnames = []
        for vk in loc:
            hn = self.fresh_ho_name(vk)
            env2[vk] = ("atom", hn)
            hnames.append(hn)
        rest_t = self._tr_let_star(rest_pairs, final_body, env2)
        cl = ho.rule(self.tr_pat(pat, env2), ho.body(rest_t))
        for hn in reversed(hnames):
            cl = ho.bind(hn, cl)
        return f'("aLetStar" ("lsCons" {rhs_t} {cl}))'


def translate_equation(lhs, rhs):
    """Translate `(= (h p1 ... pn) rhs)` to `(enc_name(h), Clause)`."""
    assert is_expr_list(lhs) and len(lhs) >= 1 and is_sym(lhs[0]), lhs
    h_name = unquote_str(lhs[0][1])
    pats = lhs[1:]
    counts: dict = {}
    count_var_occurrences(lhs, counts)
    count_var_occurrences(rhs, counts)
    tr = ScopeTranslator(counts)

    # Head pattern variables are bound via `bind ^x.` (Atom binders);
    # any RHS-only variable not local to a single inner let/case/match is bound via `bodyFresh ^y.`!
    head_vars: list = []
    for p in pats:
        collect_vars(p, head_vars)
    all_vars: list = list(head_vars)
    collect_vars(rhs, all_vars)

    # Determine which non-head vars can be bound locally inside inner forms by checking
    # whether they are unbound after translating rhs with head_vars only; simpler & exact:
    # find vars that appear in `rhs` and will NOT be claimed by any single inner let/case/match.
    env: dict = {}
    head_hnames = []
    for vk in head_vars:
        hn = tr.fresh_ho_name(vk)
        env[vk] = ("atom", hn)
        head_hnames.append(hn)

    # First mark any non-head var that needs equation-level binding via `bodyFresh`:
    # test by discovering which vars are NOT claimed locally!
    non_head = [vk for vk in all_vars if vk not in env]
    eq_fresh = []
    for vk in non_head:
        if not is_claimed_locally(rhs, vk, counts, set(env.keys())):
            hn = tr.fresh_ho_name(vk)
            env[vk] = ("var", hn)
            eq_fresh.append(hn)

    pat_t = ho.expr([tr.tr_pat(p, env) for p in pats])
    bd_t = ho.body(tr.tr_expr(rhs, env))
    for hn in reversed(eq_fresh):
        bd_t = ho.body_fresh(hn, bd_t)
    cl = ho.rule(pat_t, bd_t)
    for hn in reversed(head_hnames):
        cl = ho.bind(hn, cl)
    return enc_name(h_name), cl


def translate_query(expr_node) -> str:
    """Translate `(run expr)` into a closed `Body`."""
    counts: dict = {}
    count_var_occurrences(expr_node, counts)
    tr = ScopeTranslator(counts)
    all_vars: list = []
    collect_vars(expr_node, all_vars)

    env: dict = {}
    top_fresh = []
    for vk in all_vars:
        if not is_claimed_locally(expr_node, vk, counts, set()):
            hn = tr.fresh_ho_name(vk)
            env[vk] = ("var", hn)
            top_fresh.append(hn)

    bd_t = ho.body(tr.tr_expr(expr_node, env))
    for hn in reversed(top_fresh):
        bd_t = ho.body_fresh(hn, bd_t)
    return bd_t


def translate_fact(atom_node) -> str:
    """Translate a top-level bare space atom into a closed `Entry` (`itemBind` / `item`)."""
    counts: dict = {}
    count_var_occurrences(atom_node, counts)
    tr = ScopeTranslator(counts)
    all_vars: list = []
    collect_vars(atom_node, all_vars)
    env: dict = {}
    hnames = []
    for vk in all_vars:
        hn = tr.fresh_ho_name(vk)
        env[vk] = ("var", hn)
        hnames.append(hn)
    ent = ho.item(tr.tr_raw(atom_node, env))
    for hn in reversed(hnames):
        ent = ho.item_bind(hn, ent)
    return ent


def is_claimed_locally(node, vk, total_counts: dict, outer_bound: set) -> bool:
    """Return True iff `vk` is claimed by some inner `let`/`let*`/`case`/`match` clause."""
    if not is_expr_list(node) or len(node) == 0:
        return False
    head = node[0]

    if is_sym(head, "quote") and len(node) == 2:
        return False

    def sub_claims(subnodes) -> bool:
        sc: dict = {}
        for sn in subnodes:
            count_var_occurrences(sn, sc)
        return sc.get(vk, 0) == total_counts.get(vk, 0)

    if is_sym(head, "let") and len(node) == 4:
        if vk not in outer_bound and sub_claims([node[1], node[3]]):
            return True
        return is_claimed_locally(node[2], vk, total_counts, outer_bound) or is_claimed_locally(
            node[3], vk, total_counts, outer_bound
        )

    if is_sym(head, "let*") and len(node) == 3 and is_expr_list(node[1]):
        pairs = node[1]
        for i, pair in enumerate(pairs):
            if is_expr_list(pair) and len(pair) == 2:
                if vk not in outer_bound and sub_claims([pair[0], pairs[i + 1 :], node[2]]):
                    return True
                if is_claimed_locally(pair[1], vk, total_counts, outer_bound):
                    return True
        return is_claimed_locally(node[2], vk, total_counts, outer_bound)

    if is_sym(head, "case") and len(node) == 3 and is_expr_list(node[2]):
        if is_claimed_locally(node[1], vk, total_counts, outer_bound):
            return True
        for arm in node[2]:
            if is_expr_list(arm) and len(arm) == 2:
                if vk not in outer_bound and sub_claims([arm[0], arm[1]]):
                    return True
                if is_claimed_locally(arm[1], vk, total_counts, outer_bound):
                    return True
        return False

    if is_sym(head, "match") and len(node) == 4:
        if is_claimed_locally(node[1], vk, total_counts, outer_bound):
            return True
        if vk not in outer_bound and sub_claims([node[2], node[3]]):
            return True
        return is_claimed_locally(node[3], vk, total_counts, outer_bound)

    return any(is_claimed_locally(ch, vk, total_counts, outer_bound) for ch in node)


def parse_metta_program(binary: Path, prog_path: Path):
    """Parse `.metta` via `cetta --lang petta --print-syntax atoms` into `(defs, sigs, facts, queries)`."""
    proc = subprocess.run(
        [ho.petta_reference(binary), "--lang", "petta", "--print-syntax", "atoms", str(prog_path)],
        capture_output=True, text=True, timeout=30, check=True,
    )
    forms = ho.parse_sexpr(proc.stdout)
    defs = []
    sigs = []
    facts = []
    queries = []

    for form in forms:
        if isinstance(form, tuple) and len(form) == 2 and form[0] == "run":
            queries.append(translate_query(form[1]))
        elif is_expr_list(form) and len(form) == 3 and is_sym(form[0], "="):
            defs.append(translate_equation(form[1], form[2]))
        elif (
            is_expr_list(form)
            and len(form) == 3
            and is_sym(form[0], ":")
            and is_sym(form[1])
            and is_expr_list(form[2])
            and len(form[2]) >= 2
            and is_sym(form[2][0], "->")
        ):
            h_name = unquote_str(form[1][1])
            param_types = form[2][1:-1]
            flags = [is_sym(t, "Atom") for t in param_types]
            if any(flags):
                sigs.append((enc_name(h_name), ho.type_mask(flags)))
            facts.append(translate_fact(form))
        else:
            facts.append(translate_fact(form))

    return defs, sigs, facts, queries


def enc_bodies(bodies) -> str:
    res = '("bsNil")'
    for bd in reversed(bodies):
        res = f'("bsCons" {bd} {res})'
    return res


def enc_store(facts, next_space: int = 1) -> str:
    return f'("store" {ho.entries_list(facts)} {ho.enc_z(next_space)} ("sNil") ("cellNil"))'


# ── Canonical observation tokenizers & output byte renderers ─────────────────

def obs_tokens_of_entry(node, env=(), seen=None):
    """Convert a closed PeTTaHO `Entry` to canonical token tuple."""
    if seen is None:
        seen = {}
    if node[0] == '"item"':
        return obs_tokens_of_atom(node[1], env, seen)
    if node[0] == '"itemBind"':
        lam = node[1]
        if isinstance(lam, tuple) and len(lam) == 2 and lam[0] == "lam":
            v = f"v{len(env)}"
            return obs_tokens_of_entry(lam[1], (v,) + env, seen)
        if isinstance(lam, tuple) and len(lam) == 2 and lam[0].endswith("."):
            v = lam[0][:-1]
            return obs_tokens_of_entry(lam[1], (v,) + env, seen)
    raise ValueError(f"Unknown Entry: {node}")


def obs_tokens_of_answer(node, env=(), seen=None):
    """Convert a PeTTaHO `Answer` to canonical cetta-structural-v1 token tuple."""
    if seen is None:
        seen = {}
    if node[0] == '"ansVal"':
        return obs_tokens_of_atom(node[1], env, seen)
    if node[0] == '"ansFresh"':
        lam = node[1]
        if isinstance(lam, tuple) and len(lam) == 2 and lam[0] == "lam":
            v = f"v{len(env)}"
            return obs_tokens_of_answer(lam[1], (v,) + env, seen)
        if isinstance(lam, tuple) and len(lam) == 2 and lam[0].endswith("."):
            v = lam[0][:-1]
            return obs_tokens_of_answer(lam[1], (v,) + env, seen)
    raise ValueError(f"Unknown Answer: {node}")


def obs_tokens_of_atom(node, env, seen: dict) -> tuple:
    head = node[0]

    if is_sym(head, "quote") and len(node) == 2:
        return False
    if head == '"sym"':
        return (("symbol", ho.dec_name(node[1])),)
    if head == '"var"':
        arg = node[1]
        if isinstance(arg, tuple) and len(arg) == 2 and arg[0] == "bound":
            idx = int(arg[1])
            vname = env[idx] if idx < len(env) else f"b{idx}"
        else:
            vname = str(arg)
        if vname not in seen:
            seen[vname] = len(seen)
        return (("variable", seen[vname]),)
    if head == '"val"':
        inner = node[1]
        if inner[0] == '"vInt"':
            return (("integer", str(ho.dec_z(inner[1]))),)
        if inner[0] == '"vStr"':
            return (("string", ho.dec_text(inner[1])),)
        if inner[0] == '"vSpace"':
            return (("hole", ""),)
        raise ValueError(f"Unknown Value in answer: {inner}")
    if head == '"expr"':
        items = []
        cur = node[1]
        while cur[0] == '"aCons"':
            items.append(cur[1])
            cur = cur[2]
        assert cur[0] == '"aNil"'
        toks = [("expression", len(items))]
        for it in items:
            toks.extend(obs_tokens_of_atom(it, env, seen))
        return tuple(toks)
    if head == '"consCell"':
        return (
            ("expression", 3),
            ("internal-tag", 5),  # CETTA_INTERNAL_TAG_PETTA_OPEN_CONS
            *obs_tokens_of_atom(node[1], env, seen),
            *obs_tokens_of_atom(node[2], env, seen),
        )
    if head == '"aPartial"':
        items = []
        cur = node[2]
        while cur[0] == '"aCons"':
            items.append(cur[1])
            cur = cur[2]
        assert cur[0] == '"aNil"'
        toks = [("expression", 3), ("internal-tag", 10), ("symbol", ho.dec_name(node[1])), ("expression", len(items))]
        for it in items:
            toks.extend(obs_tokens_of_atom(it, env, seen))
        return tuple(toks)
    raise ValueError(f"Unknown Atom in answer: {node}")


def render_atom_for_print(node, env, seen: dict) -> str:
    head = node[0]

    if is_sym(head, "quote") and len(node) == 2:
        return False
    if head == '"sym"':
        return ho.dec_name(node[1])
    if head == '"var"':
        arg = node[1]
        if isinstance(arg, tuple) and len(arg) == 2 and arg[0] == "bound":
            idx = int(arg[1])
            vname = env[idx] if idx < len(env) else f"b{idx}"
        else:
            vname = str(arg)
        if vname not in seen:
            seen[vname] = len(seen)
        return f"$V{seen[vname]}"
    if head == '"val"':
        inner = node[1]
        if inner[0] == '"vInt"':
            return str(ho.dec_z(inner[1]))
        if inner[0] == '"vStr"':
            return json.dumps(ho.dec_text(inner[1]), ensure_ascii=False)
        if inner[0] == '"vSpace"':
            return f"&space({ho.dec_z(inner[1])})"
        raise ValueError(f"Unexpected Value in print: {inner}")
    if head == '"expr"':
        items = []
        cur = node[1]
        while cur[0] == '"aCons"':
            items.append(render_atom_for_print(cur[1], env, seen))
            cur = cur[2]
        assert cur[0] == '"aNil"'
        return "(" + " ".join(items) + ")"
    if head == '"consCell"':
        return f"(cons {render_atom_for_print(node[1], env, seen)} {render_atom_for_print(node[2], env, seen)})"
    if head == '"aPartial"':
        items = []
        cur = node[2]
        while cur[0] == '"aCons"':
            items.append(render_atom_for_print(cur[1], env, seen))
            cur = cur[2]
        assert cur[0] == '"aNil"'
        return f"(partial {ho.dec_name(node[1])} ({' '.join(items)}))"
    raise ValueError(f"Unknown Atom in print: {node}")


def render_entry_for_print(node, env=(), seen=None) -> str:
    if seen is None:
        seen = {}
    if node[0] == '"item"':
        return render_atom_for_print(node[1], env, seen)
    if node[0] == '"itemBind"':
        lam = node[1]
        if isinstance(lam, tuple) and len(lam) == 2 and lam[0] == "lam":
            v = f"v{len(env)}"
            return render_entry_for_print(lam[1], (v,) + env, seen)
        if isinstance(lam, tuple) and len(lam) == 2 and lam[0].endswith("."):
            v = lam[0][:-1]
            return render_entry_for_print(lam[1], (v,) + env, seen)
    raise ValueError(f"Unknown Entry in print: {node}")


def render_out_answer_bytes(node, env=(), seen=None) -> bytes:
    if seen is None:
        seen = {}
    if node[0] == '"ansVal"':
        inner = node[1]
        if inner[0] == '"val"' and inner[1][0] == '"vTestReport"':
            ok = inner[1][1][0] == '"tt"'
            s1 = render_entry_for_print(inner[1][2], (), {})
            s2 = render_entry_for_print(inner[1][3], (), {})
            mark = "\u2705" if ok else "\u274c"
            return f"is {s1}, should {s2}. {mark} \n".encode("utf-8")
        return (render_atom_for_print(inner, env, seen) + "\n").encode("utf-8")
    if node[0] == '"ansFresh"':
        lam = node[1]
        if isinstance(lam, tuple) and len(lam) == 2 and lam[0] == "lam":
            v = f"v{len(env)}"
            return render_out_answer_bytes(lam[1], (v,) + env, seen)
        if isinstance(lam, tuple) and len(lam) == 2 and lam[0].endswith("."):
            v = lam[0][:-1]
            return render_out_answer_bytes(lam[1], (v,) + env, seen)
    raise ValueError(f"Unknown out Answer: {node}")


def dec_answers_raw(node) -> list:
    out = []
    cur = node
    while cur[0] == '"ansCons"':
        out.append(cur[1])
        cur = cur[2]
    assert cur[0] == '"ansNil"', cur
    return out


def dec_query_results(ans_line: str, der_line: str):
    """Decode `runProgram` shared output into `[(ok:bool, ans_tokens_list, out_bytes, reason), ...], nsteps`."""
    out_args, nsteps = ho.shared_root_output(ans_line, der_line)
    assert len(out_args) == 1, out_args
    cur = out_args[0]
    results = []
    while cur[0] == '"qrCons"':
        qr = cur[1]
        if qr[0] == '"qOk"':
            ans_toks = [obs_tokens_of_answer(a) for a in dec_answers_raw(qr[1])]
            out_bytes = b"".join(render_out_answer_bytes(o) for o in dec_answers_raw(qr[2]))
            results.append((True, ans_toks, out_bytes, None))
        elif qr[0] == '"qFault"':
            reason = qr[1][0].strip('"')
            out_bytes = b"".join(render_out_answer_bytes(o) for o in dec_answers_raw(qr[2]))
            results.append((False, [], out_bytes, reason))
        else:
            raise ValueError(f"Unknown QueryResult: {qr}")
        cur = cur[2]
    assert cur[0] == '"qrNil"', cur
    return results, nsteps


def normalize_engine_answer(raw_tokens) -> tuple:
    """Normalize CeTTa `--run-observation` JSON token array to canonical tuple."""
    seen: dict = {}
    out = []
    for kind, val in raw_tokens:
        if kind == "symbol":
            out.append(("symbol", bytes.fromhex(val).decode("utf-8")))
        elif kind == "string":
            out.append(("string", bytes.fromhex(val).decode("utf-8")))
        elif kind == "integer":
            out.append(("integer", str(val)))
        elif kind == "big-integer":
            out.append(("integer", bytes.fromhex(val).decode("ascii")))
        elif kind == "variable":
            if val not in seen:
                seen[val] = len(seen)
            out.append(("variable", seen[val]))
        elif kind in ("unobserved-grounded", "space"):
            out.append(("hole", ""))
        elif kind == "expression":
            out.append(("expression", int(val)))
        elif kind == "internal-tag":
            out.append(("internal-tag", int(val)))
        else:
            out.append((kind, val))
    return tuple(out)


def run_engine_observation(binary: Path, prog_path: Path, work: Path):
    """Run `cetta --lang petta --run-observation` and return `[(ok:bool, ans_tokens_list, out_bytes, stop), ...]`."""
    obs_path = work / f"{prog_path.stem}.obs.ndjson"
    subprocess.run(
        [ho.petta_reference(binary), "--lang", "petta", "--run-observation", str(obs_path), str(prog_path)],
        capture_output=True, text=True, timeout=60,
    )
    queries = []
    cur_ans = []
    cur_out = bytearray()
    for line in obs_path.read_text().splitlines():
        if not line.strip():
            continue
        ev = json.loads(line)
        kind = ev.get("event")
        if kind == "begin":
            cur_ans = []
            cur_out = bytearray()
        elif kind == "answer":
            cur_ans.append(normalize_engine_answer(ev["value"]))
        elif kind == "effect":
            cur_out.extend(bytes.fromhex(ev["bytes"]))
        elif kind == "end":
            stop = int(ev["stop"])
            queries.append((stop == 0, cur_ans, bytes(cur_out), stop))
    return queries


def compare_runs(engine_qs, ho_qs):
    """Compare engine vs HO runs per lib/definition.metta (bags up to alpha-renaming + exact output + stop)."""
    if len(engine_qs) != len(ho_qs):
        return (
            "differ",
            0,
            f"query_count engine={len(engine_qs)} ho={len(ho_qs)}",
        )
    order_exact = True
    matched = 0
    for idx, ((e_ok, e_ans, e_out, e_stop), (h_ok, h_ans, h_out, h_reason)) in enumerate(
        zip(engine_qs, ho_qs), start=1
    ):
        if e_ok != h_ok:
            return ("differ", matched, f"q{idx} status engine_ok={e_ok}(stop={e_stop}) ho_ok={h_ok}({h_reason})")
        if e_out != h_out:
            return ("differ", matched, f"q{idx} output engine={e_out!r} ho={h_out!r}")
        if Counter(e_ans) != Counter(h_ans):
            return ("differ", matched, f"q{idx} answers engine={e_ans} ho={h_ans}")
        if e_ans != h_ans:
            order_exact = False
        matched += 1
    return ("agree" if order_exact else "agree-up-to-order", matched, "")


def run_one_file(binary: Path, petta_prog: str, prog_path: Path, work: Path, budget: int):
    engine_qs = run_engine_observation(binary, prog_path, work)
    defs, sigs, facts, queries = parse_metta_program(binary, prog_path)
    q = (
        f"(derive runProgram {ho.mk_prog(defs, sigs)} {enc_store(facts)} "
        f"{enc_bodies(queries)} (shared))"
    )
    lines, dt_ms = ho.run_tcalc(binary, petta_prog, q, budget=budget)
    q_lines = [l for l in lines if l.startswith("(queried ")]
    if q_lines != ["(queried runProgram answered)"]:
        status_tok = q_lines[0] if q_lines else "no-queried-line"
        return {
            "file": prog_path.name,
            "status": "budget-ceiling" if "incomplete" in status_tok else "error",
            "matched": f"0/{len(engine_qs)}",
            "steps": 0,
            "ms": dt_ms,
            "replay": "-",
            "detail": f"{status_tok} (budget={budget})",
        }
    ans_lines = [l for l in lines if l.startswith("(answer ")]
    der_lines = [l for l in lines if l.startswith("(derivation ")]
    assert len(ans_lines) == 1 and len(der_lines) == 1, (prog_path.name, len(ans_lines), len(der_lines))

    ho_qs, nsteps = dec_query_results(ans_lines[0], der_lines[0])
    verdict, matched, detail = compare_runs(engine_qs, ho_qs)

    replay_ms, proof_len = ho.replay_check(binary, petta_prog, der_lines[0], budget=max(budget, 5000000))
    return {
        "file": prog_path.name,
        "status": verdict,
        "matched": f"{matched}/{len(engine_qs)}",
        "steps": nsteps,
        "ms": dt_ms,
        "replay": f"OK ({replay_ms:.0f}ms, {proof_len}B)",
        "detail": detail,
    }


FRONTEND_REGRESSIONS = [
    (
        "reg_wtrack_wcatch_tail_nontail_nested",
        """(= (tcase $x) (case $x ((1 ok) (Empty fallback))))
(= (tcase2 $x) (pair (case $x ((1 ok) (Empty fallback))) 99))
(= (tcase3 $x) (case (case $x ((1 ok) (Empty fb1))) ((ok hit) (fb1 hit2) (Empty fb2))))
(= (tcase_err $x) (case (+ $x 1) ((2 ok) (Empty fallback))))
!(let $f tcase ($f 1))
!(let $f tcase ($f 2))
!(let $f tcase (case ($f 1) ((ok hit) (Empty fb2))))
!(let $f tcase2 ($f 1))
!(let $f tcase3 ($f 1))
!(let $f tcase3 ($f 2))
!(let $f tcase_err ($f "s"))
!(let $f tcase_err ($f 1))
""",
    ),
    (
        "reg_wcatch_outer_fault",
        """(= (tcase $x) (case $x ((1 ok) (Empty fb))))
!(let $f tcase (+ ($f 1) "s"))
""",
    ),
    (
        "reg_wcatch_test_failed",
        """(= (tf) (test 1 2))
(= (outer $g) ($g))
!(let $h outer ($h tf))
""",
    ),
    (
        "reg_nested_alit_eval",
        """(= (f $x) (eval (+ $x 1)))
!(let $x (quote (+ 1 2)) (eval (pair $x (+ 3 4))))
!(f (quote (+ 10 20)))
!(eval (quote (+ 1 2)))
!(let $x (quote (+ 1 2)) (eval (quote $x)))
!(let $f eval ($f (quote (+ 1 2))))
!(let $x (quote (+ 1 2)) (eval (let $z $x (+ $z 1))))
""",
    ),
    (
        "reg_sort_total_order",
        """!(sort-atom (true false))
!(sort-atom (! A a ~ () + - true false z))
!(sort-atom ((a 2) "z" 3 b -1 "a" () (a 1) a))
!(msort (trust true tree () false ! + -))
""",
    ),
    (
        "reg_quote_raw_and_eval",
        """(edge a b)
(edge b c)
!(quote (let $x 1 $x))
!(car-atom (quote (let $x 1 $x)))
!(eval (quote (let $x 1 (+ $x 2))))
!(let $c (quote (let $x 1 (+ $x 2))) (eval $c))
!(let $x 10 (quote (let $x 1 $x)))
!(let $x 10 (let $c (quote (let $x 1 (+ $x 2))) (eval $c)))
!(let $c (quote (let* (($x 1) ($y (+ $x 2))) (+ $x $y))) (eval $c))
!(let $c (quote (case (+ 1 1) ((1 a) (2 b) (Empty c)))) (eval $c))
!(let $c (quote (case (empty) ((1 a) (Empty c)))) (eval $c))
!(let $c (quote (match &self (edge a $x) $x)) (eval $c))
!(let $c (quote (match &self (, (edge a $x) (edge $x $y)) $y)) (eval $c))
!(let $c (quote (let (cons $h $t) (1 2 3) (pair $h $t))) (eval $c))
""",
    ),
    (
        "reg_partial_list_ops",
        """(= (add $x $y) (+ $x $y))
!(size-atom (add 1))
!(car-atom (add 1))
!(cdr-atom (add 1))
!(decons-atom (add 1))
!(collapse (decons-atom (add 1)))
""",
    ),
    (
        "reg_unique_fresh_vars",
        """(= (fresh) $y)
!(collapse (unique (superpose ((fresh) (fresh)))))
!(collapse (unique (superpose ((pair (fresh) 1) (pair (fresh) 1)))))
!(let $x (fresh) (collapse (unique (superpose ($x $x)))))
!(let $x (fresh) (let ($a $b) (collapse (unique (superpose ($x $x)))) (r (== $a $b) (== $a $x))))
!(let $x (fresh) (collapse (unique (superpose ($x 1 $x 1)))))
!(let $x (fresh) (let $y (unique (superpose ($x))) (let 42 $x $y)))
""",
    ),
    (
        "reg_type_decl_in_self",
        """(: only-a-type (-> Bool Bool))
!(match &self (: $f $t) ($f $t))
""",
    ),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path, help="path to cetta binary")
    parser.add_argument("work", type=Path, help="working directory for compiled outputs")
    parser.add_argument("--compiler-root", type=Path, default=ho.ROOT, help="root containing lib/tcalc_gslt_transform.metta")
    parser.add_argument("--defs-dir", type=Path, default=DEF_TESTS_DIR, help="directory containing PeTTa definition .metta tests")
    parser.add_argument("--budget", type=int, default=200000000, help="tcalc budget per program")
    parser.add_argument("--filter", type=str, default="", help="only run files containing substring")
    args = parser.parse_args()

    binary = args.cetta.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    compiler_root = args.compiler_root.resolve(strict=True)
    defs_dir = args.defs_dir.resolve(strict=True)
    files = sorted(defs_dir.glob("*.metta"))
    if args.filter:
        files = [f for f in files if args.filter in f.name]
    assert files, f"No .metta files matched in {defs_dir}"

    out = work / "PeTTaHO.tcalc"
    rules, frames, c_ms, petta_prog = ho.compile_module(
        binary, ho.HO_DIR / "PeTTaHO.module", out, work, compiler_root=compiler_root
    )
    print(f"COMPILED PeTTaHO.module: {rules} rules, {frames} frames, {len(petta_prog)}B in {c_ms:.1f}ms", flush=True)

    rows = []
    for f in files:
        row = run_one_file(binary, petta_prog, f, work, budget=args.budget)
        rows.append(row)
        extra = f"  [{row['detail']}]" if row["detail"] else ""
        print(
            f"  {row['status']:<17} {row['file']:<38} q={row['matched']:<6} "
            f"steps={row['steps']:<6} {row['ms']:7.1f}ms  replay={row['replay']}{extra}",
            flush=True,
        )

    reg_rows = []
    if not args.filter:
        print("\nFRONTEND REGRESSIONS:", flush=True)
        for reg_name, reg_src in FRONTEND_REGRESSIONS:
            reg_path = work / f"{reg_name}.metta"
            reg_path.write_text(reg_src)
            row = run_one_file(binary, petta_prog, reg_path, work, budget=args.budget)
            reg_rows.append(row)
            extra = f"  [{row['detail']}]" if row["detail"] else ""
            print(
                f"  {row['status']:<17} {row['file']:<38} q={row['matched']:<6} "
                f"steps={row['steps']:<6} {row['ms']:7.1f}ms  replay={row['replay']}{extra}",
                flush=True,
            )

    agreed = sum(1 for r in rows if r["status"] in ("agree", "agree-up-to-order"))
    ceilings = sum(1 for r in rows if r["status"] == "budget-ceiling")
    differs = sum(1 for r in rows if r["status"] not in ("agree", "agree-up-to-order", "budget-ceiling"))
    reg_agreed = sum(1 for r in reg_rows if r["status"] in ("agree", "agree-up-to-order"))
    reg_bad = len(reg_rows) - reg_agreed
    print(f"\nSUMMARY: {agreed}/{len(rows)} agree, {ceilings} budget-ceiling, {differs} differ/error")
    if reg_rows:
        print(f"REGRESSIONS: {reg_agreed}/{len(reg_rows)} agree")
    return 0 if (ceilings == 0 and differs == 0 and reg_bad == 0) else 1


if __name__ == "__main__":
    sys.exit(main())
