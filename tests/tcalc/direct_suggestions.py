"""Offer well-typed instances of parameters left open by a request during discovery.

Every original alternative stays in the program. The receiving proof
projection has no specialization and must check the actual returned term.
"""
from dataclasses import replace
import json

from guest_transform import NO_RUN, render, run
from transform_program import trees


def base(sort):
    return sort[0] if isinstance(sort, list) and len(sort) == 1 else sort


def parameter(hint, types):
    """A suggested projection has its lexical variable's declared type."""
    body, names = hint, []
    for _ in types:
        if not isinstance(body, list) or len(body) != 2 or not body[0].endswith("."):
            raise ValueError(f"a suggestion needs {len(types)} lexical binders")
        names.append(body[0][:-1])
        body = body[1]
    if body in names:
        return types[names.index(body)]
    return None


def opened(hint, context, scoped):
    if not scoped:
        if context:
            raise ValueError("the request has no lexical environment for a suggested argument")
        return render(hint)
    if not context:
        return f"(env. {render(hint)})"
    # The source inference added one binder for each fresh name and one
    # for the proof of each hypothesis. Project only the former.
    arguments = []
    for index, field in enumerate(context):
        if field[0] == "binding":
            select = f"v{index}"
            for i in reversed(range(len(context))):
                select = f"(v{i}. {select})"
            arguments.append(f"(@apply env (outer. {select}) (bound))")
    return f'(env. (@apply {render(hint)} {" ".join(arguments)}))'


def binder_domains(hint, used=()):
    tail, names = hint, []
    while isinstance(tail, list) and len(tail) == 2 and isinstance(tail[0], str) and tail[0].endswith("."):
        slot = f"$domain{len(names)}"
        while slot in used:
            slot += "_"
        names.append(slot)
        tail = tail[1]
    return names


def implicit_scope(probe, formation, hint, target):
    """Infer the opening of a hint for an inference under a fresh binder.

    The elimination projection determines possible domains from the uses
    of the variables. Formation checks each closed candidate again.
    """
    names = binder_domains(hint)
    if not names or isinstance(target, list) and target[0] in ("Arrow", "Pi"):
        return []
    for name in reversed(names):
        target = ["Arrow", name, target]
    request = (f"(well (e. empty) (e. {render(target)}) (e. {render(hint)}) "
               f"(@ (answer {render(names)})))")
    answer = run(probe.binary, formation, request, probe.budget, first=True, limit=probe.limit)
    if answer.fault == NO_RUN:
        return None
    if answer.fault:
        raise ValueError(f"unresolved suggestion domains {answer.fault}")
    [domains] = trees(answer.answer)
    if len(domains) != len(names) or any(t.startswith(("?", "$")) for t in flatten(domains)):
        return None
    return [["binding", f"@{i}", domain] for i, domain in enumerate(domains)]


def offered(term, name):
    """Find a bounded search request for this source parameter."""
    if not isinstance(term, list):
        return None
    if (len(term) == 6 and isinstance(term[0], str) and term[0].startswith("operand_")
            and term[2] == json.dumps(name[1:]) and name in set(flatten(term[4]))):
        return term[:3]
    for child in term:
        found = offered(child, name)
        if found:
            return found
    return None


def comparison_target(term, name, inputs):
    """Find a requested endpoint compared directly with the supplied operand."""
    if not isinstance(term, list):
        return None
    if len(term) == 5 and term[0] == "join-at":
        _, _, left, right, _ = term
        if (isinstance(left, list) and len(left) == 2 and isinstance(left[0], str)
                and left[0].endswith(".") and left[1] == ["@apply", name, left[0][:-1]]
                and all(v in inputs for v in flatten(right) if v.startswith("$"))):
            return right
    for part in term:
        found = comparison_target(part, name, inputs)
        if found is not None:
            return found
    return None


def guided(probe, program, formation, hints, context=(), *, bounded=False):
    """Add an alternative with a unification guard at each matching slot."""
    sorts = [item[2] for item in context if item[0] == "binding"]
    origins = dict(probe.inventory.origins)
    tested = {}
    terms = trees(program)
    result, proposals = [], []
    for rule in terms:
        if rule[0] == "transform":
            label = json.loads(rule[1])
            slots = probe.inventory.locals.get(label, [])
            scoped = rule[2][1][0] == "under"
            tokens = set(flatten(rule[3:]))
            for name, template in slots:
                if name not in tokens:
                    continue
                gate = offered(rule[3:], name)
                # In a ranked recorder the compiler has already distinguished
                # missing inputs from fields supplied by previous premises.
                if bounded and not gate:
                    continue
                for hint in hints:
                    dependent = isinstance(template, str) and template.startswith("$")
                    actual = (parameter(hint, sorts) or template) if dependent else template
                    if any(value.startswith("$") for value in flatten(actual)):
                        # Infer a dependent codomain together with the
                        # domains of any implicit lexical binders.
                        names = list(dict.fromkeys(t for t in flatten(actual) if t.startswith("$")))
                        inputs = binder_domains(hint, names) if dependent and not context else sorts
                        domain = actual
                        for item in reversed(inputs):
                            domain = ["Arrow", base(item), domain]
                        requested = [*names, *(v for v in inputs if isinstance(v, str) and v.startswith("$"))]
                        request = (f"(well (e. empty) (e. {render(domain)}) (e. {render(hint)}) "
                                   f"(@ (answer {render(requested)})))")
                        reading = run(probe.binary, formation, request, probe.budget,
                                      first=True, limit=probe.limit)
                        if reading.fault == NO_RUN:
                            continue
                        if reading.fault:
                            raise ValueError(f"unresolved parameter types {reading.fault}")
                        [values] = trees(reading.answer)
                        if any(t.startswith(("?", "$")) for t in flatten(values)):
                            continue
                        table = dict(zip(requested, values, strict=True))

                        def fill(term):
                            return list(map(fill, term)) if isinstance(term, list) else table.get(term, term)

                        actual = fill(actual)
                    target = base(actual)
                    opened_at = context or implicit_scope(probe, formation, hint, target)
                    if opened_at is None:
                        continue
                    for sort in reversed([c[2] for c in opened_at if c[0] == "binding"]):
                        target = ["Arrow", base(sort), target]
                    request = render(["formation", target, hint])
                    if request not in tested:
                        check = run(probe.binary, formation, request, probe.budget,
                                    first=True, limit=probe.limit)
                        if check.fault != NO_RUN and (check.fault or check.answer != "formed"):
                            raise ValueError(f"unresolved suggestion {request}: {check}")
                        tested[request] = bool(check.answer)
                    if not tested[request]:
                        continue
                    candidate = opened(hint, opened_at, scoped)
                    guards = [["tell", ["=", name, candidate]]]
                    if dependent:
                        domain = f"(env. {render(actual)})" if scoped else render(actual)
                        guards.append(["tell", ["=", template, domain]])
                    # Do not keep suggesting the same intermediate as its
                    # own next subgoal. The ordinary clause remains below.
                    if not gate and not opened_at:
                        target = comparison_target(rule[3:], name, set(flatten(rule[2])))
                        if target is not None:
                            guards.append(["check", ["/=", target, candidate]])
                    site = "suggestion." + str(len(proposals)) + "." + label
                    if site in origins:
                        raise ValueError("suggestion label collides with an authored clause")
                    origins[site] = label
                    proposals.append(site)
                    if gate:
                        # The finite stream stays in the program. A supplied
                        # suggestion is a separate choice at the same port.
                        port = [*gate, ["e.", actual], "$candidate", "$resume"]
                        result.append(["transform", json.dumps(site), ["take", port],
                                       ["tell", ["=", "$candidate", candidate]], ["make", ["*", "$resume"]]])
                    else:
                        result.append(["transform", json.dumps(site), rule[2], *guards, *rule[3:]])
        result.append(rule)
    if not proposals:
        raise ValueError(f"no declared open parameter accepted a suggestion: {tested}")
    probe = replace(probe, inventory=replace(probe.inventory, origins=origins))
    return probe, "\n".join(map(render, result)) + "\n"


def flatten(term):
    if isinstance(term, str):
        yield term
    else:
        for part in term:
            yield from flatten(part)
