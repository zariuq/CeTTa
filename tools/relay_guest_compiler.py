"""Build the closed, in-memory entry points of the shared scoped GSLT compiler.

Keep every equation for a selected head, including overloads. Follow names
also in argument position: many binding traversals take handlers. The
boundary module supplies a pure index, parser and explicit import policy.
"""
import argparse
import json
from pathlib import Path
from collections import defaultdict

from library_spelling import Symbol, read_forms, show


LIB = Path(__file__).resolve().parents[1] / "lib"
OUT = LIB / "relay" / "gslt_source.metta"
ROOTS = ("builder:imports", "builder:catalog", "builder:select",
         "gslt:decode-document", "gslt:theories-of", "gslt:entry-in",
         "gslt:program-presentation", "article:table", "article:proof-interface",
         "gslt:compile-declarations", "gslt:checked-declarations", "undeclared:marks-in",
         "gslt:transform-with-proofs", "places:projection",
         "stage:target", "history:compile", "history:discover", "history:verify",
         "gslt:module-syntax", "gslt:grammar-entry", "written:with-rows", "written:read-block",
         "concrete:alternatives", "concrete:named-rules", "concrete:answer",
         "concrete:read-row", "concrete:ways-in", "concrete:names-in-ways")
BOUNDARY = {
    "builder:dependency",
    "gslt:import-path", "gslt:parse-module-file", "gslt:category-reader",
    "gslt:grammar-document", "gslt:grammar-cached", "lbnf:read-text", "lbnf:lower-document",
    "concrete:rules", "concrete:trees-from", "concrete:row-readings", "concrete:part-ways",
    "concrete:part-names",
    "gslt:open-prepared-language", "gslt:finish-prepared-language",
    "gslt:ref-rules-of", "gslt:ref-all-terms", "ast-internal:sym->str",
}


def symbols(f):
    if isinstance(f, Symbol):
        yield f
    elif isinstance(f, list):
        for x in f:
            yield from symbols(x)


def head_pattern(head):
    """Identify a clause head up to renaming, retaining repeated variables."""
    slots = {}

    def shape(term):
        if isinstance(term, Symbol) and term.startswith("$"):
            return slots.setdefault(term, len(slots))
        if isinstance(term, list):
            return tuple(map(shape, term))
        return term

    return shape(head)


def check_heads(entries):
    # Preserve alternatives from an overloaded definition. An identical
    # equation or two files defining the very same pattern can multiply
    # every recursive use, including local binder traversal.
    owners, definitions = {}, set()
    for path, form in entries:
        previous = owners.setdefault(head_pattern(form[1]), path)
        if previous != path:
            raise ValueError(f"{path}: {show(form[1])} also defined in {previous}")
        text = show(form)
        if text in definitions:
            raise ValueError(f"{path}: repeated equation for {show(form[1])}")
        definitions.add(text)


def equations():
    heads = defaultdict(list)
    seen = set()

    def visit(path):
        if path in seen:
            return
        seen.add(path)
        for f in read_forms((LIB / path).read_text()):
            if isinstance(f, tuple):
                arg = f[1][-1]
                if f[1][0] == "import!" and isinstance(arg, str) and arg.endswith('.metta"'):
                    target = (LIB / path).parent / arg[1:-1]
                    visit(target.resolve().relative_to(LIB).as_posix())
            elif f and f[0] == "=" and isinstance(f[1], list) and f[1]:
                heads[f[1][0]].append((path, f))

    visit("tcalc_gslt_proofs.metta")
    visit("gslt/interpretation/checker_signatures.metta")
    visit("gslt/interpretation/articles.metta")
    visit("gslt/interpretation/path_requests.metta")
    visit("gslt/interpretation/place_observations.metta")
    visit("gslt/interpretation/recorded_paths.metta")
    visit("lib_ast.metta")
    keep = set()
    todo = list(ROOTS)
    while todo:
        op = todo.pop()
        if op in keep or op in BOUNDARY:
            continue
        if not heads[op]:
            raise ValueError(f"missing compiler entry {op}")
        keep.add(op)
        for _, f in heads[op]:
            todo.extend(x for x in symbols(f[2]) if x in heads)
    entries = [(path, f) for op, group in heads.items() if op in keep for path, f in group]
    check_heads(entries)
    return entries


def relay(expr):
    if not isinstance(expr, list) or not expr:
        return expr
    head = expr[0]
    # Relay lets a wildcard case arm catch the empty observation.
    # A missing formation supplies no alternative. Bind each actual
    # value first and leave explicit Empty observations untouched.
    if (head == "case" and len(expr) == 3 and isinstance(expr[1], list)
            and expr[1] and expr[1][0] == "literal:formation"
            and not any(arm[0] == "Empty" for arm in expr[2])):
        key = "$formation"
        names = set(symbols(expr))
        while key in names:
            key += "_"
        slot = Symbol(key)
        return ["let", slot, relay(expr[1]), ["case", slot, relay(expr[2])]]
    # This bracket forces all answers before closing a mutable index.
    # An immutable index has no finalizer: stream these answers directly.
    if head == "gslt:finish-prepared-language" and len(expr) == 3 and expr[2][0] == "collapse":
        return relay(expr[2][1])
    if head == "eval" and expr[1][0] == "cons-atom":
        return relay(expr[1])
    # A single immediate return closes a PeTTa function frame. Relay
    # already returns the value of the final expression.
    if (head == "function" and len(expr) == 2 and isinstance(expr[1], list)
            and len(expr[1]) == 2 and expr[1][0] == "return"):
        return relay(expr[1][1])
    # The value parser returns the complete trees and their span. The
    # grammar reader consumes only the projected document. Neither
    # manufactures a file identity or an authored parse receipt.
    if head == "LangDef:AuthoredParseAccepted" and len(expr) == 5:
        return ["ParserAcceptedV1", relay(expr[4]), "$_span"]
    if head == "LbnfReadValueV1" and expr[1:3] == ["$_", "$_2"]:
        return ["SourceGrammar", relay(expr[3])]
    if head == "collapse":
        return ["answers:values", ["reify", relay(expr[1])]]
    renames = {"get-type": "compiler:type", "langdef:host-value?": "compiler:is",
               "list:sort-numbers": "sort-atom", "tcalc:token-automaton": "token-automaton",
               "langdef:parse-authored-text": "langdef:parser-parse-text",
               "langdef:words-as-names": "compiler:soft-words",
               "lbnf:read-text": "compiler:document"}
    if isinstance(head, Symbol) and head in renames:
        return [renames[head], *map(relay, expr[1:])]
    return list(map(relay, expr))


def grammar(expr):
    if expr == ["$seen", ["new-space"]]:
        return [expr[0], Symbol("LNil")]
    if expr == ["note:injections", "$injections", ["new-space"]]:
        return [*expr[:2], Symbol("LNil")]
    return [grammar(t) for t in expr] if isinstance(expr, list) else expr


def generate():
    text = (LIB.parent / "langdef/parsers/module_v1.cf").read_text()
    lines = ["; Generated by tools/relay_guest_compiler.py from the shared GSLT equations.",
             '!(import! &self langdef)', '!(import-as! &self lib_lbnf lbnf)',
             '!(import! &self tcalc (token-automaton))', '!(import-as! &self lib_module module)',
             f'(= (compiler:module-grammar) {json.dumps(text, ensure_ascii=False)})']
    last = None
    for origin, f in equations():
        if origin != last:
            lines.append("; " + origin)
            last = origin
        # The parser hands back complete trees. Immutable tables carry
        # the pending category work and need no mutable memo cells.
        if f[1][0] in ("concrete:grammar-with", "concrete:tables"):
            f = grammar(f)
        if f[1] == ["concrete:asked", "$t", "$question"]:
            f = [f[0], f[1], [Symbol("concrete:answer"), *f[1][1:]]]
        code = relay(f)
        for token in symbols(code):
            if token.startswith("module:") and token not in {"module:assemble", "module:core"}:
                raise ValueError(f"{origin}: review module operation {token} in {f[1][0]}")
            if token.startswith(("fs:", "system:", "__cetta_", "&")) or token in {
                "bind!", "run", "eval", "new-space", "add-atom", "remove-atom", "match", "import!"}:
                raise ValueError(f"{origin}: review operation {token} in {f[1][0]}")
        lines.append(show(code))
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    text = generate()
    if args.check:
        if OUT.read_text() != text:
            raise SystemExit("refresh the Relay GSLT equations with tools/relay_guest_compiler.py")
    else:
        OUT.write_text(text)


if __name__ == "__main__":
    main()
