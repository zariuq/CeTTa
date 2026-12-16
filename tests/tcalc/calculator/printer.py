#!/usr/bin/env python3
"""Pure-Python .module source printer and .tcalc S-expression serializer/parser.

Supports base sorts, parameterized sort formers (`BoxP(X)`), polymorphic
constructors and rules (`C[X]`), HashBag/HashSet/Vec (bare/unmarked/wrapped/
flatten/unit), 1- and 2-binders, `forAll`, `Judgments`, `Inferences` (including
`fresh x:S with ... in { ... }`), and Base -> Ext theory extensions.
"""

from __future__ import annotations

from pathlib import Path
import sys

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculator.language import (
    BV,
    FN,
    BinderParam,
    CollKind,
    CollParam,
    CollSort,
    CollTerm,
    Con,
    CongSpec,
    CtorSpec,
    EqSpec,
    ForAllPrem,
    FreshPrem,
    FreshWithPrem,
    InferSpec,
    JudgDecl,
    JudgPrem,
    Lam,
    LangSpec,
    PBV,
    PCollLit,
    PCon,
    PHoasApp,
    PLam,
    PSubst,
    PVar,
    Pat,
    PathPrem,
    PlainParam,
    Premise,
    RwSpec,
    Sort,
    SortApp,
    SortVar,
    StepPrem,
    Term,
    sort_str,
)


# =============================================================================
# 1. MODULE PRINTER (LangSpec -> .module TEXT)
# =============================================================================

def _coll_delims(kind: CollKind) -> tuple[str, str]:
    return {"bag": ("{", "}"), "set": ("#{", "}"), "vec": ("[", "]")}[kind]


def print_pat(p: Pat) -> str:
    if isinstance(p, PVar):
        return p.name
    if isinstance(p, PBV):
        return f"#{p.idx}"
    if isinstance(p, PHoasApp):
        return f"?{p.meta_var}[{p.arg_var}]"
    if isinstance(p, PLam):
        b = p.binder_name or ""
        return f"^{b}.{print_pat(p.body)}"
    if isinstance(p, PCon):
        if not p.args:
            return f'"{p.name}"()'
        return f'"{p.name}"({", ".join(print_pat(a) for a in p.args)})'
    if isinstance(p, PCollLit):
        ld, rd = _coll_delims(p.kind)
        parts = [print_pat(e) for e in p.elems]
        if p.rest_var is not None:
            parts.append(f"...{p.rest_var}")
        return ld + ", ".join(parts) + rd
    if isinstance(p, PSubst):
        if p.use_subst_keyword:
            return f"(subst {print_pat(p.body)} {print_pat(p.arg)})"
        return f"[{print_pat(p.arg)}/#0]{print_pat(p.body)}"
    raise TypeError(f"unknown pattern: {p!r}")


def print_premise(pr: Premise) -> str:
    if isinstance(pr, StepPrem):
        return f"{print_pat(pr.lhs)} ~> {print_pat(pr.rhs)}"
    if isinstance(pr, PathPrem):
        return f"{print_pat(pr.lhs)} ~>* {print_pat(pr.rhs)}"
    if isinstance(pr, FreshPrem):
        return f"{pr.var} # {print_pat(pr.target)}"
    if isinstance(pr, ForAllPrem):
        return f"forAll({pr.coll_var}, {pr.elem_var}, {print_premise(pr.body)})"
    if isinstance(pr, JudgPrem):
        return f"{pr.pred}({', '.join(print_pat(a) for a in pr.args)})"
    if isinstance(pr, FreshWithPrem):
        hs = ", ".join(print_premise(h) for h in pr.hyps)
        bs = ", ".join(print_premise(b) for b in pr.body)
        if hs:
            return f"fresh {pr.var}:{sort_str(pr.sort)} with {hs} in {{ {bs} }}"
        return f"fresh {pr.var}:{sort_str(pr.sort)} in {{ {bs} }}"
    raise TypeError(f"unknown premise: {pr!r}")


def print_ctor(c: CtorSpec) -> str:
    tok = f"k_{c.name.lower()}"
    tp = f"[{', '.join(c.type_params)}]" if c.type_params else ""
    if c.is_coll_ctor:
        p = c.params[0]
        assert isinstance(p, CollParam)
        attrs = []
        if c.coll_mode == "wrapped":
            attrs.append("wrapped")
        elif c.coll_mode == "bare":
            attrs.append("bare")
        if c.flatten:
            attrs.append("flatten")
        if c.unit is not None:
            attrs.append(f'unit "{c.unit}"')
        attr_s = f" ![{', '.join(attrs)}]" if attrs else ""
        ld, rd = _coll_delims(p.kind)
        ctype = sort_str(CollSort(p.kind, p.elem_sort))
        return f'      "{c.name}" . {p.name}:{ctype} |- "{ld}" {p.name} sep(",") "{rd}" : {sort_str(c.result_sort)}{attr_s};'

    if not c.params:
        return f'      "{c.name}"{tp} .  |- "{tok}" : {sort_str(c.result_sort)};'

    pdecls = []
    syn_parts = [f'"{tok}"']
    b_idx = 0
    for p in c.params:
        if isinstance(p, PlainParam):
            pdecls.append(f"{p.name}:{sort_str(p.sort)}")
            syn_parts.append(p.name)
        elif isinstance(p, BinderParam):
            arrow = " -> ".join([sort_str(bs) for bs in p.binder_sorts] + [sort_str(p.body_sort)])
            if len(p.binder_sorts) == 1:
                bname = ("x", "y", "z")[b_idx] if b_idx < 3 else f"x{b_idx}"
                b_idx += 1
                pdecls.append(f"^{bname}.{p.name}:[{arrow}]")
            else:
                pdecls.append(f"^{p.name}:[{arrow}]")
            syn_parts.append(p.name)
        elif isinstance(p, CollParam):
            ld, rd = _coll_delims(p.kind)
            ctype = sort_str(CollSort(p.kind, p.elem_sort))
            pdecls.append(f"{p.name}:{ctype}")
            syn_parts.append(f'"{ld}" {p.name} sep(",") "{rd}"')
        else:
            raise ValueError(f"unexpected param: {p!r}")
    return f'      "{c.name}"{tp} . {", ".join(pdecls)} |- {" ".join(syn_parts)} : {sort_str(c.result_sort)};'


def print_cong(lang: LangSpec, cg: CongSpec) -> str:
    c = lang.ctor_map()[cg.ctor_name]
    if c.is_coll_ctor:
        assert c.coll_kind is not None
        ld, rd = _coll_delims(c.coll_kind)
        if cg.bare_coll_syntax:
            return f"      {cg.name} : if S ~> T then {ld}S, ...rest{rd} ~> {ld}T, ...rest{rd};"
        return f'      {cg.name} : if S ~> T then "{c.name}"({ld}S, ...rest{rd}) ~> "{c.name}"({ld}T, ...rest{rd});'
    lhs_args, rhs_args = [], []
    for i, p in enumerate(c.params):
        if i == cg.slot_idx:
            if isinstance(p, PlainParam):
                lhs_args.append("S"); rhs_args.append("T")
            elif isinstance(p, BinderParam):
                pref = "^." * len(p.binder_sorts)
                lhs_args.append(f"{pref}S"); rhs_args.append(f"{pref}T")
            else:
                raise ValueError(p)
        else:
            if isinstance(p, PlainParam):
                lhs_args.append(f"a{i}"); rhs_args.append(f"a{i}")
            elif isinstance(p, BinderParam):
                pref = "^." * len(p.binder_sorts)
                lhs_args.append(f"{pref}a{i}"); rhs_args.append(f"{pref}a{i}")
            else:
                raise ValueError(p)
    return f'      {cg.name} : if S ~> T then "{c.name}"({", ".join(lhs_args)}) ~> "{c.name}"({", ".join(rhs_args)});'


def _print_theory_body(lang: LangSpec, stage: int, include_types: bool) -> list[str]:
    lines: list[str] = []
    if include_types:
        lines.append("    Types {")
        for s in lang.sorts:
            lines.append(f"      {s};")
        for pname, arity in lang.param_sorts:
            pvars = ", ".join(f"X{i}" if arity > 1 else "X" for i in range(arity))
            lines.append(f"      {pname}({pvars});")
        lines.append("    }")

    stage_ctors = [c for c in lang.ctors if c.owner_stage == stage]
    if stage_ctors:
        lines.append("    Terms {")
        for c in stage_ctors:
            lines.append(print_ctor(c))
        lines.append("    }")

    if include_types and lang.judgments:
        lines.append("    Judgments {")
        for j in lang.judgments:
            ins = ", ".join(sort_str(s) for s in j.in_sorts)
            if j.out_sorts:
                outs = ", ".join(sort_str(s) for s in j.out_sorts)
                lines.append(f"      {j.pred}({ins}) -> ({outs});")
            else:
                lines.append(f"      {j.pred}({ins});")
        lines.append("    }")

    stage_infs = [inf for inf in lang.inferences if inf.decl_stage == stage]
    if stage_infs:
        lines.append("    Inferences {")
        for inf in stage_infs:
            vs_parts = []
            for vn, vt in inf.var_sorts:
                if isinstance(vt, tuple):
                    vs_parts.append(f"{vn}:{sort_str(vt[0])} -> {sort_str(vt[1])}")
                else:
                    vs_parts.append(f"{vn}:{sort_str(vt)}")
            vs = ", ".join(vs_parts)
            conc = f"{inf.pred}({', '.join(print_pat(a) for a in inf.args)})"
            if inf.premises:
                ps = ", ".join(print_premise(pr) for pr in inf.premises)
                lines.append(f"      {inf.name} . {vs} | {ps} |- {conc};")
            else:
                lines.append(f"      {inf.name} . {vs} |- {conc};")
        lines.append("    }")

    stage_eqs = [eq for eq in lang.equations if eq.decl_stage == stage]
    if stage_eqs:
        lines.append("    Equations {")
        for eq in stage_eqs:
            tp = f"[{', '.join(eq.type_params)}]" if eq.type_params else ""
            vs = ", ".join(f"{v}:{sort_str(s)}" for v, s in eq.var_sorts)
            if eq.premises:
                ps = ", ".join(print_premise(pr) for pr in eq.premises)
                lines.append(f'      "{eq.name}"{tp} . {vs} | {ps} |- {print_pat(eq.lhs)} = {print_pat(eq.rhs)};')
            else:
                lines.append(f'      "{eq.name}"{tp} . {vs} |- {print_pat(eq.lhs)} = {print_pat(eq.rhs)};')
        lines.append("    }")

    stage_rws = [rw for rw in lang.rewrites if rw.decl_stage == stage]
    stage_cgs = [cg for cg in lang.congruences if cg.decl_stage == stage]
    if stage_rws or stage_cgs:
        lines.append("    Rewrites {")
        for rw in stage_rws:
            tp = f"[{', '.join(rw.type_params)}]" if rw.type_params else ""
            vs_parts = []
            for v, s in rw.var_sorts:
                if isinstance(s, tuple):
                    vs_parts.append(f"{v}:{sort_str(s[0])} -> {sort_str(s[1])}")
                else:
                    vs_parts.append(f"{v}:{sort_str(s)}")
            vs = ", ".join(vs_parts)
            if rw.premises:
                ps = ", ".join(print_premise(pr) for pr in rw.premises)
                lines.append(f'      "{rw.name}"{tp} . {vs} | {ps} |- {print_pat(rw.lhs)} ~> {print_pat(rw.rhs)};')
            else:
                lines.append(f'      "{rw.name}"{tp} . {vs} |- {print_pat(rw.lhs)} ~> {print_pat(rw.rhs)};')
        for cg in stage_cgs:
            lines.append(print_cong(lang, cg))
        lines.append("    }")
    return lines


def print_pair_module(mod_name: str, pairs: list[tuple[str, LangSpec]]) -> str:
    """Print multiple named theories into a single `.module` file."""
    lines = [f"Module {mod_name} {{"]
    for tname, lang in pairs:
        lines.append(f"  Theory {tname}() {{")
        lines.extend(_print_theory_body(lang, stage=0, include_types=True))
        lines.append("  }")
    lines.append(f"  theory {pairs[0][0]}()")
    lines.append("}")
    return "\n".join(lines) + "\n"


def print_module(lang: LangSpec) -> str:
    if not lang.has_extension:
        lines = [f"Module {lang.name} {{", f"  Theory {lang.name}() {{"]
        lines.extend(_print_theory_body(lang, stage=0, include_types=True))
        lines.extend(["  }", f"  theory {lang.name}()", "}"])
        return "\n".join(lines) + "\n"

    # Two-stage extension: Base() has stage-0 decls, Ext() inherits Base() and adds stage-1 decls!
    lines = [f"Module {lang.name} {{", "  Theory Base() {"]
    lines.extend(_print_theory_body(lang, stage=0, include_types=True))
    lines.extend(["  }", "  Theory Ext() {", "    Base()"])
    lines.extend(_print_theory_body(lang, stage=1, include_types=False))
    lines.extend(["  }", "  theory Ext()", "}"])
    return "\n".join(lines) + "\n"


# =============================================================================
# 2. TERM & SORT <-> .tcalc S-EXPRESSION SERIALIZER & PARSER
# =============================================================================

def sort_to_tcalc(s: Sort, as_term: bool = False) -> str:
    if isinstance(s, str):
        return f'("{s}")' if as_term else f'"{s}"'
    if isinstance(s, SortVar):
        return f'"{s.name}"'
    if isinstance(s, SortApp):
        inner = " ".join(sort_to_tcalc(a, as_term=True) for a in s.args)
        return f'("{s.head}" {inner})'
    if isinstance(s, CollSort):
        head = {"bag": "HashBag", "set": "HashSet", "vec": "Vec"}[s.kind]
        return f"({head} {sort_to_tcalc(s.elem, as_term=False)})"
    raise TypeError(s)


def _coll_head(kind: CollKind) -> str:
    return {"bag": "HashBag", "set": "HashSet", "vec": "Vec"}[kind]


def _is_wrapped_in_tcalc(lang: LangSpec, c: CtorSpec) -> bool:
    """In CeTTa .tcalc, a collection ctor is wrapped iff it is ![wrapped] OR another
    ctor for the same (kind, elem_sort, result_sort) at <= owner_stage is explicitly ![bare]."""
    if c.coll_mode == "wrapped":
        return True
    if c.coll_mode == "bare":
        return False
    # Unmarked (`default`): wrapped if any ![bare] ctor exists for same (kind, elem_sort, result_sort, <= stage)
    return any(
        o.is_coll_ctor
        and o.coll_kind == c.coll_kind
        and o.coll_elem_sort == c.coll_elem_sort
        and o.result_sort == c.result_sort
        and o.owner_stage <= c.owner_stage
        and o.coll_mode == "bare"
        for o in lang.ctors
    )


def term_to_tcalc(lang: LangSpec, t: Term) -> str:
    cmap = lang.ctor_map()
    if isinstance(t, BV):
        return f"^{t.idx}"
    if isinstance(t, FN):
        return f'("{t.name}")'
    if isinstance(t, Lam):
        return f"(lam {term_to_tcalc(lang, t.body)})"
    if isinstance(t, CollTerm):
        hd = f"({_coll_head(t.kind)} {sort_to_tcalc(t.elem_sort)})"
        inner = " ".join(term_to_tcalc(lang, x) for x in t.items)
        return f"({hd} {inner})" if inner else f"({hd})"
    if isinstance(t, Con):
        c = cmap.get(t.name)
        if c is not None and c.is_coll_ctor:
            assert len(t.args) == 1 and isinstance(t.args[0], CollTerm)
            ct = t.args[0]
            if _is_wrapped_in_tcalc(lang, c):
                return f'("{t.name}" {term_to_tcalc(lang, ct)})'
            inner = " ".join(term_to_tcalc(lang, x) for x in ct.items)
            return f'("{t.name}" {inner})' if inner else f'("{t.name}")'
        parts: list[str] = [f'"{t.name}"']
        for ta in t.type_args:
            parts.append(sort_to_tcalc(ta, as_term=True))
        for a in t.args:
            parts.append(term_to_tcalc(lang, a))
        return "(" + " ".join(parts) + ")"
    raise TypeError(f"unknown term: {t!r}")


def _tokenize_sexpr(s: str) -> list[str]:
    toks: list[str] = []
    i, n = 0, len(s)
    while i < n:
        ch = s[i]
        if ch.isspace():
            i += 1
        elif ch in "()":
            toks.append(ch); i += 1
        elif ch == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if (s[j] == "\\" and j + 1 < n) else 1
            toks.append(s[i : j + 1]); i = j + 1
        else:
            j = i
            while j < n and not s[j].isspace() and s[j] not in "()":
                j += 1
            toks.append(s[i:j]); i = j
    return toks


def _parse_sexpr(s: str):
    toks = _tokenize_sexpr(s)
    pos = 0

    def one():
        nonlocal pos
        if pos >= len(toks):
            raise ValueError(f"unexpected EOF in {s!r}")
        t = toks[pos]
        if t == "(":
            pos += 1
            items = []
            while pos < len(toks) and toks[pos] != ")":
                items.append(one())
            if pos >= len(toks) or toks[pos] != ")":
                raise ValueError(f"unclosed '(' in {s!r}")
            pos += 1
            return items
        if t == ")":
            raise ValueError(f"unexpected ')' in {s!r}")
        pos += 1
        return t

    res = one()
    if pos != len(toks):
        raise ValueError(f"trailing tokens in {s!r}")
    return res


def _unquote(tok: str) -> str:
    return tok[1:-1] if len(tok) >= 2 and tok[0] == '"' and tok[-1] == '"' else tok


def _parse_sort_node(node) -> Sort:
    if isinstance(node, str):
        return _unquote(node)
    if isinstance(node, list):
        if len(node) == 1 and isinstance(node[0], str):
            return _unquote(node[0])
        if len(node) == 2 and node[0] in ("HashBag", "HashSet", "Vec"):
            kind: CollKind = {"HashBag": "bag", "HashSet": "set", "Vec": "vec"}[node[0]]
            return CollSort(kind, _parse_sort_node(node[1]))
        if len(node) >= 2 and isinstance(node[0], str):
            return SortApp(_unquote(node[0]), tuple(_parse_sort_node(a) for a in node[1:]))
    raise ValueError(f"cannot parse sort node: {node!r}")


def parse_tcalc_term(lang: LangSpec, s: str, free_names: dict[str, Sort] | None = None) -> Term:
    cmap = lang.ctor_map()
    fn_map = free_names or {}
    sx = _parse_sexpr(s)

    def conv(node, env: list[str | None]) -> Term:
        if isinstance(node, str):
            if node.startswith("^") and node[1:].isdigit():
                return BV(int(node[1:]))
            for depth, bname in enumerate(reversed(env)):
                if bname == node:
                    return BV(depth)
            if node in fn_map:
                return FN(node, fn_map[node])
            raise ValueError(f"unbound atom {node!r} in {s!r}")

        if not isinstance(node, list) or not node:
            raise ValueError(f"empty list in {s!r}")

        head = node[0]
        if head == "lam" and len(node) == 2:
            return Lam(conv(node[1], env + [None]))
        if isinstance(head, str) and head.endswith(".") and len(head) >= 2 and len(node) == 2:
            return Lam(conv(node[1], env + [head[:-1]]))
        if isinstance(head, list) and len(head) == 2 and head[0] in ("HashBag", "HashSet", "Vec"):
            kind: CollKind = {"HashBag": "bag", "HashSet": "set", "Vec": "vec"}[head[0]]
            elem_sort = _parse_sort_node(head[1])
            items = tuple(conv(x, env) for x in node[1:])
            if kind == "bag":
                items = tuple(sorted(items, key=repr))
            elif kind == "set":
                items = tuple(sorted(set(items), key=repr))
            return CollTerm(kind, elem_sort, items)

        if isinstance(head, str) and head.startswith('"'):
            cname = _unquote(head)
            if cname in fn_map and len(node) == 1:
                return FN(cname, fn_map[cname])
            c = cmap.get(cname)
            if c is None:
                raise ValueError(f"unknown constructor {cname!r} in {s!r}")
            if c.is_coll_ctor:
                kind = c.coll_kind
                es = c.coll_elem_sort
                assert kind is not None and es is not None
                if _is_wrapped_in_tcalc(lang, c):
                    if len(node) != 2:
                        raise ValueError(f"wrapped coll {cname} expects 1 arg, got {node}")
                    ct = conv(node[1], env)
                    if not isinstance(ct, CollTerm):
                        raise ValueError(f"wrapped coll {cname} arg not CollTerm: {ct}")
                    return Con(cname, (ct,))
                items = tuple(conv(x, env) for x in node[1:])
                if kind == "bag":
                    items = tuple(sorted(items, key=repr))
                elif kind == "set":
                    items = tuple(sorted(set(items), key=repr))
                return Con(cname, (CollTerm(kind, es, items),))
            # Polymorphic ctor: first len(c.type_params) args are sort terms!
            k_tp = len(c.type_params)
            if len(node) != 1 + k_tp + len(c.params):
                raise ValueError(f"arity mismatch for {cname}: got {len(node)-1}, expected {k_tp}+{len(c.params)}")
            targs = tuple(_parse_sort_node(node[1 + i]) for i in range(k_tp))
            args = tuple(conv(node[1 + k_tp + j], env) for j in range(len(c.params)))
            return Con(cname, args, type_args=targs)
        raise ValueError(f"unrecognized s-expr node {node!r} in {s!r}")

    return conv(sx, [])
