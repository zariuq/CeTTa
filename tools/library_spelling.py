#!/usr/bin/env python3
"""The PeTTa, Prime or Relay spelling of a shared library source.

A shared library is written in base HE.  Its spelling for another dialect
is the same program with the HE-specific forms rewritten, and nothing else
changed.

Native results sealed by function/case (the PeTTa spelling):

  (function (case CALL (((return $v) (return $v)) ($r (return $r)))))
      -> (case CALL (((return $v) $v) ($r $r)))
  (function (case CALL (($r (return $r)))))
      -> CALL

  (function (case VALUE ((PATTERN (return BODY)))))
      -> (let PATTERN VALUE BODY)

A native answers (return VALUE); HE's function hands VALUE back untouched,
and PeTTa never evaluates a value twice, so the plain case is exact there.

Native data that HE must not compute is sealed by instructions alone, whose
branches reach the function as they are, and is spelled as the case above:

  (function (chain (eval (N ARGS...)) $r
    (unify $r (return $v) (return $v) (return $r))))

HE's unify of two values is spelled as PeTTa's lib_he defines it, at the
call itself, so the spelling needs no import for it (PeTTa resolves a
nested import against the top-level program's directory, where lib_he is
not):

  (unify A B THEN ELSE) -> (if (= A B) THEN ELSE)

A spelling that still uses a name lib_he defines imports lib_he first.

Raw syntax reification keeps its argument untouched. PeTTa implements
langdef:quote-syntax by quoting a quote form; its unspecified result lets
the wrapper body run, while its Atom parameter remains source data.
HE's parse answers an Error for a text that is not one atom, and its
new-space for a kind of space that the profile does not have; PeTTa's raise
it, and catch answers it as an Error of two fields, as HE's has:

  (parse X) -> (catch (parse X))
  (new-space KIND ...) -> (catch (new-space KIND ...))

Explicit interpretation of held syntax in the current space:

  (metta BODY %Undefined% &self) -> (eval BODY)
  (metta BODY %Undefined% (context-space)) -> (eval BODY)
  (metta BODY %Undefined% SPACE_VARIABLE) -> (evalc BODY SPACE_VARIABLE)

This is HE's full interpreter, not its one-step eval.  PeTTa's eval
activates the held body after its pattern bindings have been installed.
The zero-argument context-space instruction selects that same current
invocation context. An explicit space variable or named space uses evalc.
Computed space expressions and other expected types are not covered.

HE's one step of a call or a variable where the result is computed next
(a binding's value, a body, a branch, a scrutinee):

  (eval X) -> X

PeTTa computes X there once, from values it does not evaluate again; its
eval would compute X's elements too, and a list's elements are data.  An
eval in an argument stays: it is a computation handed over as it is.

A value handed to a native as it is:

  (: N (-> Atom ... Atom))
  (: F (-> ... Atom))
  (= (F ARGS...) (function (chain (eval (N ARGS...)) $r (return $r))))

HE computes F's arguments and hands them to the native N; N's declared
Atom parameters take them as they are, and the declared Atom results keep
HE from interpreting a result again.  PeTTa never evaluates a value again,
so its spelling is the call itself (petta: CALL).  Prime passes an
argument as a delayed computation, which case forces before the native
runs (prime: (function (case CALL (($r (return $r)))))).  In both, the
declarations of F and N are dropped: they state HE's contract, and in
these dialects an Atom type would keep an argument or a body from being
computed.

A datum handed to a native as written:

  (: F (-> ... Atom ... Atom))

An Atom parameter of F is the datum itself, unevaluated, and PeTTa and
Prime read an Atom parameter exactly as HE does.  The spelling therefore
keeps F's parameter types.  Only its result becomes %Undefined%: there an
Atom result would keep the body from running, and neither dialect
interprets the native's answer again.

An argument that HE computes in the call of a native:

  (: F (-> ... T ...))
  (= (F ARGS...) (N ARGS...))        N has no declaration

HE hands F's Atom argument on as it is written, and N's call computes it.
PeTTa computes an argument in the call where it is written and never again,
so its spelling drops F's declaration.  An argument that the body quotes for
N is a datum, and stays an Atom parameter.

A library that imports a generated realization names the HE one, relative
to its own file, as HE resolves imports; the PeTTa spelling names the
PeTTa realization from the top-level directory, as PeTTa resolves them:

  !(import! &self ../langdef/he/generated/NAME.metta)
      -> !(import! &self ../../langdef/petta/generated/NAME.metta)

HE's map-atom and foldl-atom, written out by their definitions at a call
(as a library that forwards its caller's variable and template writes
them, so that Prime reads them as data rather than as a literal template),
are PeTTa's map-atom and foldl-atom (the PeTTa spelling):

  (function (eval (_minimal-map-atom L V T))) -> (map-atom L V T)
  (function (chain (context-space) $s
     (eval (_minimal-foldl-atom L I A X O $s)))) -> (foldl-atom L I A X O)
Bare library identifiers in shared library sources declare standard-library
dependencies. PeTTa spells these explicitly as (library NAME); paths retain
their existing resolution and user programs are not rewritten by this tool.

The output file is generated: it carries no comments, and a gate compares
it with this transformation of its source.
"""

from __future__ import annotations

import sys
import re
from pathlib import Path

HE_REALIZATIONS = "../langdef/he/generated/"
PETTA_REALIZATIONS = "langdef/petta/generated/"
DIALECTS = ("petta", "prime", "relay")


def read_vocabulary(path: Path) -> tuple[set, set]:
    """Real PeTTa's functions and forms, and the heads lib_he defines."""
    core, lib_he, section = set(), set(), None
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("["):
            section = line
            continue
        (lib_he if section == "[lib_he]" else core).add(line)
    return core, lib_he

# ---------------------------------------------------------------- reader --


class Symbol(str):
    """A symbol token, distinct from a string literal."""


def read_forms(text: str) -> list:
    """The top-level forms of a MeTTa source; comments are dropped."""
    forms = []
    i = 0
    n = len(text)

    def read(i: int):
        while True:
            while i < n and text[i] in " \t\r\n":
                i += 1
            if i < n and text[i] == ";":
                while i < n and text[i] != "\n":
                    i += 1
                continue
            break
        if i >= n:
            return None, i
        c = text[i]
        if c == "!" and i + 1 < n and text[i + 1] == "(":
            form, j = read(i + 1)
            return ("!", form), j
        if c == "(":
            items = []
            i += 1
            while True:
                while i < n and text[i] in " \t\r\n":
                    i += 1
                if i < n and text[i] == ";":
                    while i < n and text[i] != "\n":
                        i += 1
                    continue
                if i >= n:
                    raise ValueError("unterminated form")
                if text[i] == ")":
                    return items, i + 1
                item, i = read(i)
                items.append(item)
        if c == ")":
            raise ValueError("unexpected )")
        if c == '"':
            j = i + 1
            out = ['"']
            while j < n:
                if text[j] == "\\":
                    out.append(text[j:j + 2])
                    j += 2
                    continue
                out.append(text[j])
                if text[j] == '"':
                    return out and "".join(out), j + 1
                j += 1
            raise ValueError("unterminated string")
        j = i
        while j < n and text[j] not in " \t\r\n()":
            j += 1
        return Symbol(text[i:j]), j

    while True:
        form, i = read(i)
        if form is None:
            break
        forms.append(form)
    return forms


def show(form) -> str:
    if isinstance(form, tuple):
        return "!" + show(form[1])
    if isinstance(form, list):
        return "(" + " ".join(show(item) for item in form) + ")"
    return str(form)


# ------------------------------------------------------------ transform --


def is_variable(form) -> bool:
    return isinstance(form, Symbol) and form.startswith("$")


def is_return_of(form, var) -> bool:
    return (isinstance(form, list) and len(form) == 2 and form[0] == "return"
            and form[1] == var)


def unwrap_function(form, handler=False):
    """The two sealed-result wrapper shapes, or None."""
    if not (isinstance(form, list) and len(form) == 2 and form[0] == "function"):
        return None
    case = form[1]
    if (handler and isinstance(case, list) and len(case) == 2 and case[0] == Symbol("return")):
        return case[1] if not unsealed_return(case[1]) else None
    if (isinstance(case, list) and len(case) == 3 and case[0] == Symbol("let*")
            and isinstance(case[1], list)):
        body = case[2]
        for binding in reversed(case[1]):
            if not (isinstance(binding, list) and len(binding) == 2
                    and is_variable(binding[0]) and not unsealed_return(binding[1])):
                return None
            body = [Symbol("let"), binding[0], binding[1], body]
        return unwrap_function([Symbol("function"), body], handler=handler)
    if (isinstance(case, list) and len(case) == 4 and case[0] == Symbol("let")
            and is_variable(case[1]) and not unsealed_return(case[2])):
        body = unwrap_function([Symbol("function"), case[3]], handler=handler)
        return ([Symbol("let"), case[1], case[2], body]
                if body is not None else None)
    if not (isinstance(case, list) and len(case) == 3 and case[0] == "case"):
        return None
    call, branches = case[1], case[2]
    if not isinstance(branches, list):
        return None
    if (len(branches) == 1 and isinstance(branches[0], list) and len(branches[0]) == 2
            and is_variable(branches[0][0])
            and is_return_of(branches[0][1], branches[0][0])):
        return call
    new_branches = []
    for branch in branches:
        if not (isinstance(branch, list) and len(branch) == 2):
            return None
        pattern, body = branch
        unwrapped = unwrap_function([Symbol("function"), body], handler=True)
        if unwrapped is None:
            return None
        new_branches.append([pattern, unwrapped])
    # HE Error values are ordinary case scrutinees. PeTTa raises them until
    # an explicit catch; preserve the scope of this authored error handler.
    if any(isinstance(branch[0], list) and branch[0]
           and branch[0][0] == Symbol("Error") for branch in new_branches):
        call = [Symbol("catch"), call]
    if len(new_branches) == 1:
        pattern, body = new_branches[0]
        return [Symbol("let"), pattern, call, body]
    return [Symbol("case"), call, new_branches]


def value_handoff_call(form):
    """A sealed native handoff, optionally preceded by value bindings."""
    if not (isinstance(form, list) and len(form) == 2 and form[0] == "function"):
        return None
    chain = form[1]
    while (isinstance(chain, list) and len(chain) == 4 and chain[0] == "let"
           and isinstance(chain[0], Symbol) and is_variable(chain[1])):
        if unsealed_return(chain[2]):
            return None
        chain = chain[3]
    if not (isinstance(chain, list) and len(chain) == 4 and chain[0] == "chain"):
        return None
    evaluated, var, body = chain[1], chain[2], chain[3]
    if not (isinstance(evaluated, list) and len(evaluated) == 2
            and evaluated[0] == "eval" and is_variable(var)
            and is_return_of(body, var)):
        return None
    return evaluated[1]


def unsealed_return(form):
    """Explicit control belonging to an enclosing function is not a value binding."""
    if isinstance(form, list):
        if form and form[0] == Symbol("function") and isinstance(form[0], Symbol):
            return False
        return any(unsealed_return(item) for item in form)
    return isinstance(form, Symbol) and form == "return"


def value_handoff_bindings(form):
    """Administrative value bindings preceding a recognized native handoff."""
    bindings = []
    body = form[1]
    while (isinstance(body, list) and len(body) == 4 and body[0] == "let"
           and isinstance(body[0], Symbol) and is_variable(body[1])):
        bindings.append((body[1], body[2]))
        body = body[3]
    return bindings


def sealed_native_case_call(form):
    """CALL of the legacy native return-envelope handoff, or None.

    This recognizes declaration semantics only; the two case branches keep
    their existing dialect spelling and still unwrap the native envelope.
    """
    if not (isinstance(form, list) and len(form) == 2 and form[0] == "function"
            and isinstance(form[0], Symbol)):
        return None
    case = form[1]
    if not (isinstance(case, list) and len(case) == 3 and case[0] == "case"
            and isinstance(case[0], Symbol)):
        return None
    call, branches = case[1], case[2]
    if not (isinstance(call, list) and call and isinstance(call[0], Symbol)
            and call[0].startswith("__cetta_lib_")
            and isinstance(branches, list) and len(branches) == 2):
        return None
    wrapped, plain = branches
    if not (isinstance(wrapped, list) and len(wrapped) == 2
            and isinstance(wrapped[0], list) and len(wrapped[0]) == 2
            and wrapped[0][0] == "return" and isinstance(wrapped[0][0], Symbol)
            and is_variable(wrapped[0][1])
            and is_return_of(wrapped[1], wrapped[0][1])
            and isinstance(wrapped[1][0], Symbol)
            and isinstance(plain, list) and len(plain) == 2
            and is_variable(plain[0]) and is_return_of(plain[1], plain[0])
            and isinstance(plain[1][0], Symbol)):
        return None
    return call


def spell_value_handoff(call, dialect: str):
    if dialect in ("petta", "relay"):
        return call
    result = Symbol("$result")
    return [Symbol("function"),
            [Symbol("case"), call, [[result, [Symbol("return"), result]]]]]


def written_out_iteration(form):
    """(map-atom L V T) or (foldl-atom L I A X O) of HE's definition of
    map-atom or foldl-atom written out at a call, or None."""
    if not (isinstance(form, list) and len(form) == 2 and form[0] == "function"):
        return None
    inner = form[1]
    if (isinstance(inner, list) and len(inner) == 2 and inner[0] == "eval"
            and isinstance(inner[1], list) and len(inner[1]) == 4
            and inner[1][0] == "_minimal-map-atom"):
        return [Symbol("map-atom")] + inner[1][1:]
    if (isinstance(inner, list) and len(inner) == 4 and inner[0] == "chain"
            and inner[1] == [Symbol("context-space")] and is_variable(inner[2])
            and isinstance(inner[3], list) and len(inner[3]) == 2
            and inner[3][0] == "eval" and isinstance(inner[3][1], list)
            and len(inner[3][1]) == 7 and inner[3][1][0] == "_minimal-foldl-atom"
            and inner[3][1][6] == inner[2]):
        return [Symbol("foldl-atom")] + inner[3][1][1:6]
    return None


def realization_import(form):
    """The PeTTa spelling of an import of a generated HE realization."""
    if (isinstance(form, list) and len(form) == 3 and form[0] == "import!"
            and isinstance(form[2], Symbol) and form[2].startswith(HE_REALIZATIONS)):
        return [form[0], form[1],
                Symbol("../../" + PETTA_REALIZATIONS + form[2][len(HE_REALIZATIONS):])]
    if (isinstance(form, list) and len(form)==3 and form[0]==Symbol("import!")
            and isinstance(form[2],Symbol) and re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*',form[2])):
        return [form[0],form[1],[Symbol("library"),form[2]]]
    return None


# The positions of a form whose result is computed next.
COMPUTED_POSITIONS = {"let": (2, 3), "chain": (1, 3), "if": (1, 2, 3), "=": (2,)}


def one_step(form):
    """X of (eval X) with X a call or a variable, or None."""
    if (isinstance(form, list) and len(form) == 2 and form[0] == "eval"
            and (isinstance(form[1], list) and form[1] or is_variable(form[1]))):
        return form[1]
    return None


def computed_positions(form):
    """The form with HE's one step dropped where its result is computed next,
    or None when there is none to drop."""
    if not (isinstance(form, list) and form and isinstance(form[0], Symbol)):
        return None
    positions = COMPUTED_POSITIONS.get(str(form[0]), ())
    if form[0] == "case" and len(form) == 3 and isinstance(form[2], list):
        new = list(form)
        changed = False
        if one_step(form[1]) is not None:
            new[1] = one_step(form[1])
            changed = True
        branches = []
        for branch in form[2]:
            if (isinstance(branch, list) and len(branch) == 2
                    and one_step(branch[1]) is not None):
                branches.append([branch[0], one_step(branch[1])])
                changed = True
            else:
                branches.append(branch)
        new[2] = branches
        return new if changed else None
    if not positions or len(form) <= max(positions):
        return None
    new = list(form)
    changed = False
    for position in positions:
        inner = one_step(form[position])
        if inner is not None:
            new[position] = inner
            changed = True
    return new if changed else None


def sealed_native_envelope(body):
    """The sealed case of a native's data handed over by instructions, or None."""
    def form(x, name, size):
        return (isinstance(x, list) and len(x) == size
                and isinstance(x[0], Symbol) and x[0] == name)

    if not form(body, "function", 2) or not form(body[1], "chain", 4):
        return None
    _, evaluated, answer, choice = body[1]
    if not (form(evaluated, "eval", 2) and is_variable(answer) and form(choice, "unify", 5)):
        return None
    _, scrutinee, wrapped, value, other = choice
    if not (scrutinee == answer and form(wrapped, "return", 2) and is_variable(wrapped[1])
            and wrapped[1] != answer and is_return_of(value, wrapped[1])
            and is_return_of(other, answer)):
        return None
    case = [Symbol("function"), [Symbol("case"), evaluated[1],
                                 [[wrapped, value], [answer, other]]]]
    return case if sealed_native_case_call(case) is not None else None


def minimal_handoff(body):
    """Recognize a private context used for exactly one full evaluation.

    Only transparent projections and native handoffs have a corresponding
    case or value binding. A captured context, another demand, or arbitrary
    control inside the continuation must retain its instructions.
    """
    def instruction(x, name, size):
        return (isinstance(x, list) and len(x) == size and
                isinstance(x[0], Symbol) and x[0] == name)

    sealed = sealed_native_envelope(body)
    if sealed is not None:
        return sealed
    if not instruction(body, "function", 2) or not instruction(body[1], "chain", 4):
        return body
    _, source, context, step = body[1]
    if not (instruction(source, "context-space", 1) and is_variable(context)
            and instruction(step, "chain", 4) and instruction(step[1], "metta", 4)):
        return body
    _, value, demand, target = step[1]
    binder, continuation = step[2:]
    if not (isinstance(demand, Symbol) and demand == "%Undefined%" and is_variable(binder)
            and is_variable(target) and target == context and context != binder):
        return body

    def mentions(term):
        if isinstance(term, list):
            return any(mentions(x) for x in term)
        return isinstance(term, Symbol) and term == context

    if mentions(value) or mentions(continuation):
        return body
    if instruction(continuation, "return", 2) and is_return_of(continuation, binder):
        if instruction(value, "case", 3) and isinstance(value[2], list):
            branches = value[2]
            if not all(isinstance(row, list) and len(row) == 2 for row in branches):
                return body
            wrapped = [[pat, [Symbol("return"), answer]] for pat, answer in branches]
            case = [Symbol("function"), [value[0], value[1], wrapped]]
            if structural_projection(case) or sealed_native_case_call(case) is not None:
                return case
    nested = [Symbol("function"), continuation]
    call = value_handoff_call(nested)
    if (isinstance(call, list) and call and isinstance(call[0], Symbol)
            and call[0].startswith("__cetta_lib_") and not unsealed_return(value)):
        return [body[0], [Symbol("let"), binder, value, continuation]]
    return body


def transform(form, dialect: str):
    if isinstance(form, tuple):
        return ("!", transform(form[1], dialect))
    if isinstance(form, list):
        if (len(form) == 2 and form[0] == "langdef:quote-syntax"
                and isinstance(form[0], Symbol)):
            return form
        handoff = value_handoff_call(form)
        if handoff is not None:
            spelled = spell_value_handoff(transform(handoff, dialect), dialect)
            for binder, value in reversed(value_handoff_bindings(form)):
                spelled = [Symbol("let"), binder, transform(value, dialect), spelled]
            return spelled
        if dialect == "petta":
            # HE module names designate MeTTa libraries. PeTTa also imports
            # Python modules by bare name (notably math and io), so preserve
            # the library identity explicitly rather than choosing Python.
            if (len(form) == 3 and form[0] == Symbol("import!")
                    and isinstance(form[2], Symbol)
                    and "/" not in form[2] and "." not in form[2]):
                return [form[0], form[1], [Symbol("library"), form[2]]]
            if (len(form) == 4 and form[0] == "metta"
                    and isinstance(form[0], Symbol)
                    and form[2] == Symbol("%Undefined%")
                    and isinstance(form[2], Symbol)
                    and ((form[3] == Symbol("&self")
                          and isinstance(form[3], Symbol))
                         or (isinstance(form[3], list)
                             and len(form[3]) == 1
                             and form[3][0] == Symbol("context-space")
                             and isinstance(form[3][0], Symbol)))):
                return [Symbol("eval"), transform(form[1], dialect)]
            if (len(form) == 4 and form[0] == Symbol("metta")
                    and isinstance(form[0], Symbol)
                    and form[2] == Symbol("%Undefined%")
                    and isinstance(form[2], Symbol)
                    and isinstance(form[3], Symbol)
                    and form[3].startswith(("$", "&"))):
                return [Symbol("evalc"), transform(form[1], dialect), transform(form[3], dialect)]
            if len(form) == 5 and form[0] == "unify":
                left, right, then, otherwise = (transform(item, dialect)
                                                for item in form[1:])
                return [Symbol("if"), [Symbol("="), left, right], then, otherwise]
            iteration = written_out_iteration(form)
            if iteration is not None:
                return transform(iteration, dialect)
            if (len(form) > 1 and isinstance(form[0], Symbol)
                    and (form[0] == "new-space"
                         or form[0] == "parse" and len(form) == 2)):
                return [Symbol("catch"),
                        [form[0]] + [transform(item, dialect) for item in form[1:]]]
            unwrapped = unwrap_function(form)
            if unwrapped is not None:
                return transform(unwrapped, dialect)
            stepped = computed_positions(form)
            if stepped is not None:
                return [transform(item, dialect) for item in stepped]
            rewritten = realization_import(form)
            if rewritten is not None:
                return rewritten
        return [transform(item, dialect) for item in form]
    return form


def uses(form, name: str) -> bool:
    if isinstance(form, tuple):
        return uses(form[1], name)
    if isinstance(form, list):
        return any(uses(item, name) for item in form)
    return form == name and isinstance(form, Symbol)


def handoff_heads(forms):
    """The heads whose declarations state HE's handoff contract: every
    operation all of whose equations hand a value to a native, and every
    native so called (its HE interface), as two sets."""
    handoff, other, natives = set(), set(), set()
    projection_interfaces = {}
    for declaration in forms:
        if (isinstance(declaration, list) and len(declaration) == 3 and declaration[0] == ":"
                and isinstance(declaration[1], Symbol)):
            arrow = declaration[2]
            transparent = (isinstance(arrow, list) and len(arrow) >= 3 and arrow[0] == Symbol("->")
                           and arrow[-1] == Symbol("Atom")
                           and all(parameter in (Symbol("Atom"), Symbol("%Undefined%"))
                                   for parameter in arrow[1:-1]))
            head = declaration[1]
            projection_interfaces[head] = projection_interfaces.get(head, True) and transparent
    for form in forms:
        if not (isinstance(form, list) and len(form) == 3 and form[0] == "="
                and isinstance(form[1], list) and form[1]
                and isinstance(form[1][0], Symbol)):
            continue
        head = form[1][0]
        call = value_handoff_call(form[2])
        if call is None:
            call = sealed_native_case_call(form[2])
        if (call is None and isinstance(form[2], list) and len(form[2]) == 3
                and form[2][0] == Symbol("case") and isinstance(form[2][0], Symbol)
                and isinstance(form[2][2], list) and len(form[2][2]) == 2
                and all(isinstance(row, list) and len(row) == 2 for row in form[2][2])):
            case = form[2]
            branches = [[pat, [Symbol("return"), answer]] for pat, answer in case[2]]
            call = sealed_native_case_call([Symbol("function"), [case[0], case[1], branches]])
        if call is None:
            if structural_projection(form[2]) and projection_interfaces.get(head, True):
                handoff.add(head)
                continue
            other.add(head)
            continue
        handoff.add(head)
        if isinstance(call, list) and call and isinstance(call[0], Symbol):
            natives.add(call[0])
    return handoff - other, natives


def structural_projection(body):
    """A forcing case that returns exactly one field, without computation.

    HE's Atom result protects the projected data from re-interpretation.
    PeTTa instead needs its case body to run; Prime retains the forcing case.
    This rule does not erase declarations of arbitrary case computations.
    """
    if not (isinstance(body, list) and len(body) == 2 and body[0] == Symbol("function")):
        return False
    case = body[1]
    if not (isinstance(case, list) and len(case) == 3 and case[0] == Symbol("case")
            and is_variable(case[1]) and isinstance(case[2], list) and len(case[2]) == 1):
        return False
    branch = case[2][0]
    if not (isinstance(branch, list) and len(branch) == 2
            and isinstance(branch[0], list) and len(branch[0]) == 2
            and isinstance(branch[0][0], Symbol) and not is_variable(branch[0][0])
            and is_variable(branch[0][1])):
        return False
    return is_return_of(branch[1], branch[0][1])


def is_declaration_of(form, heads: set) -> bool:
    return (isinstance(form, list) and len(form) == 3 and form[0] == ":"
            and isinstance(form[1], Symbol) and form[1] in heads)


def computed_by_natives(forms):
    """The operations with a declared parameter that only call natives without
    a declaration, each with the positions of the arguments they quote."""
    declared = {form[1]: False for form in forms
                if isinstance(form, list) and len(form) == 3 and form[0] == ":"
                and isinstance(form[1], Symbol)}
    for form in forms:
        if is_declaration_of(form, declared) and isinstance(form[2], list):
            declared[form[1]] |= any(parameter != "%Undefined%"
                                     for parameter in form[2][1:-1])
    quoted, other = {}, set()
    for form in forms:
        if not (isinstance(form, list) and len(form) == 3 and form[0] == "="
                and isinstance(form[1], list) and form[1]
                and isinstance(form[1][0], Symbol)):
            continue
        head, *parameters = form[1]
        call = form[2]
        if not (isinstance(call, list) and call and isinstance(call[0], Symbol)
                and (call[0] == head or (call[0].startswith("__cetta_lib_")
                                         and call[0] not in declared))):
            other.add(head)
            continue
        quoted.setdefault(head, set()).update(
            position for position, parameter in enumerate(parameters)
            if [Symbol("quote"), parameter] in call[1:])
    return {head: positions for head, positions in quoted.items()
            if head not in other and declared.get(head)}


def computed_argument_declaration(form, quoted):
    """The declaration of an operation that takes the arguments at QUOTED as
    data and all others computed; None when it takes none as data."""
    arrow = form[2]
    parameters = arrow[1:-1] if isinstance(arrow, list) else []
    if not any(position < len(parameters) for position in quoted):
        return None
    return [form[0], form[1],
            [arrow[0], *(Symbol("Atom" if position in quoted else "%Undefined%")
                         for position in range(len(parameters))),
             Symbol("%Undefined%")]]


def datum_handoff_declaration(form):
    """An operation's declaration with an Atom parameter, its result made
    %Undefined%; None when no parameter is Atom."""
    arrow = form[2]
    if not (isinstance(arrow, list) and len(arrow) >= 3 and arrow[0] == "->"
            and isinstance(arrow[0], Symbol)):
        return None
    parameters = arrow[1:-1]
    if not any(parameter == "Atom" and isinstance(parameter, Symbol)
               for parameter in parameters):
        return None
    return [form[0], form[1], [arrow[0], *parameters, Symbol("%Undefined%")]]


def raw_syntax_reification(form):
    """PeTTa's implementation of the unary raw-syntax library operation."""
    declaration = [Symbol(":"), Symbol("langdef:quote-syntax"),
                   [Symbol("->"), Symbol("Atom"), Symbol("Atom")]]
    if form != declaration or not isinstance(form, list):
        return None
    if not (isinstance(form[0], Symbol) and isinstance(form[1], Symbol)
            and all(isinstance(word, Symbol) for word in form[2])):
        return None
    name, value = form[1], Symbol("$syntax")
    definition = [Symbol("="), [name, value],
                  [Symbol("quote"), [Symbol("quote"), value]]]
    return [datum_handoff_declaration(form), definition]


def guest_result(form):
    """Preserve an unhandled guest operation at its public PeTTa head."""
    if not (isinstance(form, list) and len(form) == 3 and form[0] == "="
            and isinstance(form[1], list) and form[1]
            and form[1][0] in ("tcalc:node", "tcalc:infer", "tcalc:declare",
                               "tcalc:inspect", "tcalc:begin", "tcalc:reg-infer")
            and isinstance(form[2], list) and form[2]):
        return form
    public = form[1][0]
    native = Symbol("__cetta_lib_tcalc_guest_" + public.split(":")[1].replace("-", "_"))
    if form[2][0] != native:
        return form
    result, op, args = map(Symbol, ("$reply", "$head", "$rest"))
    branch = [Symbol("if"), [Symbol("=="), op, native], [Symbol("cons-atom"), public, args], result]
    cases = [[[Symbol("cons"), op, args], branch], [Symbol("$other"), Symbol("$other")]]
    return [form[0], form[1], [Symbol("let"), result, form[2], [Symbol("case"), result, cases]]]


def spelling(source: str, dialect: str) -> str:
    forms = read_forms(source)
    for form in forms:
        if (isinstance(form, list) and len(form) == 3 and
                isinstance(form[0], Symbol) and form[0] == "="):
            body = minimal_handoff(form[2])
            # A one-field projection consumes a value in Relay. The
            # projected slot is already a value, even if it is code.
            if dialect == "relay" and structural_projection(body):
                source, branches = body[1][1:]
                pattern = branches[0][0]
                body = [Symbol("let"), pattern, source, pattern[1]]
            form[2] = body
    operations, natives = handoff_heads(forms)
    dropped = operations | natives
    computed = computed_by_natives(forms) if dialect == "petta" else {}
    description = {
        "relay": "Relay spelling passes values directly. Quote program data explicitly.",
        "petta": "PeTTa spelling of the library: the same program with the\n"
                 "; HE-only native wrappers spelled as PeTTa calls.",
        "prime": "Prime spelling of the library: the same program with each\n"
                 "; value handoff spelled as a forcing case.",
    }[dialect]
    out = ["; Generated by tools/library_spelling.py from the shared source;",
           "; do not edit.  The " + description, ""]
    spelled = []
    for form in forms:
        reification = raw_syntax_reification(form) if dialect == "petta" else None
        if reification is not None:
            spelled.extend(reification)
        elif is_declaration_of(form, computed):
            declaration = computed_argument_declaration(form, computed[form[1]])
            if declaration is not None:
                spelled.append(declaration)
        elif not is_declaration_of(form, dropped):
            item = transform(form, dialect)
            spelled.append(guest_result(item) if dialect == "petta" else item)
        elif dialect != "relay" and is_declaration_of(form, operations):
            declaration = datum_handoff_declaration(form)
            if declaration is not None:
                spelled.append(declaration)
    if dialect == "petta" and any(uses(form, name) for form in spelled
                                  for name in lib_he_names()):
        out.append("!(import! &self lib_he)")
    out.extend(show(form) for form in spelled)
    return "\n".join(out) + "\n"


def lib_he_names() -> set:
    """Use the reference interface even when CeTTa implements a head natively."""
    source = (Path(__file__).resolve().parent.parent /
              "tests" / "support" / "petta_reference_vocabulary_v1.txt")
    return read_vocabulary(source)[1]


def main(argv: list[str]) -> int:
    args = [arg for arg in argv[1:] if not arg.startswith("--")]
    options = [arg for arg in argv[1:] if arg.startswith("--")]
    dialect = "petta"
    for option in options:
        if option.startswith("--dialect="):
            dialect = option.split("=", 1)[1]
        elif option != "--check":
            print(f"unknown option {option}", file=sys.stderr)
            return 2
    if len(args) != 2 or dialect not in DIALECTS:
        print("usage: library_spelling.py SOURCE OUTPUT [--dialect=petta|prime|relay] [--check]",
              file=sys.stderr)
        return 2
    source = Path(args[0]).read_text(encoding="utf-8")
    output = Path(args[1])
    text = spelling(source, dialect)
    if "--check" in options:
        current = output.read_text(encoding="utf-8") if output.exists() else ""
        if current != text:
            print(f"{output} is out of date with {args[0]}", file=sys.stderr)
            return 1
        print(f"{output} is up to date")
        return 0
    output.write_text(text, encoding="utf-8")
    print(f"wrote {output}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
