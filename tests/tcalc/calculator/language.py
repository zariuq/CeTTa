#!/usr/bin/env python3
"""Pure-Python GSLT language, sort, pattern, term, rule, and judgment AST.

Covers the full structured language matrix:
  - Base sorts and parameterized sort formers: Types { S0; S1; BoxP(X); }
  - Constructors: constants, ordinary (1..2 plain args), 1- and 2-binders,
    polymorphic constructors C[X], and all 3 collection kinds:
    HashBag ({...}), HashSet (#{...}), Vec ([...]) across all attribute
    combinations (unmarked, ![bare], ![wrapped], ![flatten], ![unit U])
  - Theory extensions (stage 0 Base -> stage 1 Ext) for declaration-scoped
    literal-owner testing
  - Equations (unconditional and conditional)
  - Rewrite rules (monomorphic and polymorphic, root and explicit congruences,
    step / path / fresh / forAll / judgment premises)
  - Judgments and Inferences (relational and functional modes `p(A) -> (B)`,
    including `fresh x:S with h1 in { b1 }` local hypotheses)
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal, Union

CollKind = Literal["bag", "set", "vec"]


# =============================================================================
# SORTS & PARAMETERS
# =============================================================================

@dataclass(frozen=True)
class SortVar:
    name: str


@dataclass(frozen=True)
class SortApp:
    head: str
    args: tuple[Sort, ...]


@dataclass(frozen=True)
class CollSort:
    kind: CollKind
    elem: Sort


Sort = Union[str, SortVar, SortApp, CollSort]


def sort_subst(s: Sort, mapping: dict[str, Sort]) -> Sort:
    if isinstance(s, str):
        return s
    if isinstance(s, SortVar):
        return mapping.get(s.name, s)
    if isinstance(s, SortApp):
        return SortApp(s.head, tuple(sort_subst(a, mapping) for a in s.args))
    if isinstance(s, CollSort):
        return CollSort(s.kind, sort_subst(s.elem, mapping))
    raise TypeError(s)


def sort_str(s: Sort) -> str:
    if isinstance(s, str):
        return s
    if isinstance(s, SortVar):
        return s.name
    if isinstance(s, SortApp):
        return f"{s.head}({', '.join(sort_str(a) for a in s.args)})"
    if isinstance(s, CollSort):
        head = {"bag": "HashBag", "set": "HashSet", "vec": "Vec"}[s.kind]
        return f"{head}({sort_str(s.elem)})"
    raise TypeError(s)


@dataclass(frozen=True)
class PlainParam:
    name: str
    sort: Sort


@dataclass(frozen=True)
class BinderParam:
    name: str
    binder_sorts: tuple[Sort, ...]  # len 1 or 2
    body_sort: Sort


@dataclass(frozen=True)
class CollParam:
    name: str
    kind: CollKind
    elem_sort: Sort


Param = Union[PlainParam, BinderParam, CollParam]


@dataclass(frozen=True)
class CtorSpec:
    name: str
    params: tuple[Param, ...]
    result_sort: Sort
    type_params: tuple[str, ...] = ()
    coll_mode: Literal["default", "bare", "wrapped"] = "default"
    flatten: bool = False
    unit: str | None = None
    owner_stage: int = 0  # 0 = Base theory, 1 = Extension theory

    @property
    def is_coll_ctor(self) -> bool:
        return len(self.params) == 1 and isinstance(self.params[0], CollParam) and not self.type_params

    @property
    def coll_kind(self) -> CollKind | None:
        if self.is_coll_ctor:
            p = self.params[0]
            assert isinstance(p, CollParam)
            return p.kind
        return None

    @property
    def coll_elem_sort(self) -> Sort | None:
        if self.is_coll_ctor:
            p = self.params[0]
            assert isinstance(p, CollParam)
            return p.elem_sort
        return None


# =============================================================================
# CANONICAL TERMS (DE BRUIJN — UP TO ALPHA-RENAMING & COLLECTION ALGEBRA)
# =============================================================================

@dataclass(frozen=True)
class BV:
    idx: int


@dataclass(frozen=True)
class FN:
    name: str
    sort: Sort


@dataclass(frozen=True)
class Lam:
    body: Term


@dataclass(frozen=True)
class CollTerm:
    kind: CollKind
    elem_sort: Sort
    items: tuple[Term, ...]  # sorted (bag), sorted+deduped (set), ordered (vec)


@dataclass(frozen=True)
class Con:
    name: str
    args: tuple[Term, ...]
    type_args: tuple[Sort, ...] = ()  # explicit sort args for polymorphic ctors


Term = Union[BV, FN, Lam, CollTerm, Con]


# =============================================================================
# PATTERNS, PREMISES, JUDGMENTS, EQUATIONS & REWRITE RULES
# =============================================================================

@dataclass(frozen=True)
class PVar:
    name: str


@dataclass(frozen=True)
class PBV:
    idx: int


@dataclass(frozen=True)
class PLam:
    binder_name: str | None
    body: Pat


@dataclass(frozen=True)
class PCon:
    name: str
    args: tuple[Pat, ...]


@dataclass(frozen=True)
class PCollLit:
    kind: CollKind
    elems: tuple[Pat, ...]
    rest_var: str | None = None


@dataclass(frozen=True)
class PSubst:
    body: Pat
    arg: Pat
    use_subst_keyword: bool = False


@dataclass(frozen=True)
class PHoasApp:
    """HOAS meta-application `?body[x]` used inside `fresh x:S with ... in { ... }`."""
    meta_var: str
    arg_var: str


Pat = Union[PVar, PBV, PLam, PCon, PCollLit, PSubst, PHoasApp]


@dataclass(frozen=True)
class StepPrem:
    lhs: Pat
    rhs: Pat


@dataclass(frozen=True)
class PathPrem:
    lhs: Pat
    rhs: Pat


@dataclass(frozen=True)
class FreshPrem:
    var: str
    target: Pat


@dataclass(frozen=True)
class ForAllPrem:
    coll_var: str
    elem_var: str
    body: Premise


@dataclass(frozen=True)
class JudgPrem:
    pred: str
    args: tuple[Pat, ...]


@dataclass(frozen=True)
class FreshWithPrem:
    """`fresh x:S with h1, ... in { b1, ... }` inside an Inference rule."""
    var: str
    sort: Sort
    hyps: tuple[JudgPrem, ...]
    body: tuple[JudgPrem, ...]


Premise = Union[StepPrem, PathPrem, FreshPrem, ForAllPrem, JudgPrem, FreshWithPrem]


@dataclass(frozen=True)
class JudgDecl:
    pred: str
    in_sorts: tuple[Sort, ...]
    out_sorts: tuple[Sort, ...] = ()

    @property
    def all_sorts(self) -> tuple[Sort, ...]:
        return self.in_sorts + self.out_sorts


@dataclass(frozen=True)
class InferSpec:
    name: str
    var_sorts: tuple[tuple[str, Sort | tuple[Sort, Sort]], ...]  # (v, Sort) or (body, (A, B)) for arrow A -> B
    premises: tuple[Premise, ...]
    pred: str
    args: tuple[Pat, ...]
    decl_stage: int = 0


@dataclass(frozen=True)
class EqSpec:
    name: str
    var_sorts: tuple[tuple[str, Sort], ...]
    premises: tuple[Premise, ...]
    lhs: Pat
    rhs: Pat
    type_params: tuple[str, ...] = ()
    decl_stage: int = 0


@dataclass(frozen=True)
class RwSpec:
    name: str
    var_sorts: tuple[tuple[str, Sort], ...]
    premises: tuple[Premise, ...]
    lhs: Pat
    rhs: Pat
    type_params: tuple[str, ...] = ()
    decl_stage: int = 0


@dataclass(frozen=True)
class CongSpec:
    name: str
    ctor_name: str
    slot_idx: int = 0
    bare_coll_syntax: bool = False
    decl_stage: int = 0


@dataclass(frozen=True)
class LangSpec:
    name: str
    sorts: tuple[str, ...]
    ctors: tuple[CtorSpec, ...]
    param_sorts: tuple[tuple[str, int], ...] = ()  # e.g. (("BoxP", 1),)
    judgments: tuple[JudgDecl, ...] = ()
    inferences: tuple[InferSpec, ...] = ()
    equations: tuple[EqSpec, ...] = ()
    rewrites: tuple[RwSpec, ...] = ()
    congruences: tuple[CongSpec, ...] = ()
    has_extension: bool = False  # If True, prints Base() (stage 0) and Ext() (Base() + stage 1)!

    def ctor_map(self) -> dict[str, CtorSpec]:
        return {c.name: c for c in self.ctors}

    def judg_map(self) -> dict[str, JudgDecl]:
        return {j.pred: j for j in self.judgments}

    def ground_sorts(self) -> list[Sort]:
        """Enumerate simple ground sorts (base sorts + 1-level SortApps) for polymorphic instantiation."""
        gs: list[Sort] = list(self.sorts)
        for pname, arity in self.param_sorts:
            if arity == 1:
                for s in self.sorts:
                    gs.append(SortApp(pname, (s,)))
        return gs
