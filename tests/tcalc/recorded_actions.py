"""Inspect the actual rule choices and proof trees returned by a stage."""

import json

from transform_program import trees


def occurrences(data, key):
    if isinstance(data, list):
        if data and data[0] == key:
            yield data
        for child in data:
            yield from occurrences(child, key)


def words(data):
    [packet] = trees(data)
    for _, steps in occurrences(packet, "recorded"):
        assert steps[0] == "steps", steps
        for row in steps[1:]:
            assert len(row) in (2, 3) and row[0].isdigit(), row
            assert len(row) == 2 or row[2].isdigit(), row
        yield [json.loads(row[1]) for row in steps[1:]]


def moves(data):
    """Read each redex adjacent to its movement request, in proof order."""
    for word in words(data):
        for i, site in enumerate(word):
            if site == "stage.move":
                yield word[i+1]


def sequence(data, *labels):
    return sum(word[i:i+len(labels)] == list(labels)
               for word in words(data) for i in range(len(word)))


def empty_path(data):
    return list(words(data)) == [["stage.enter", "stage.accept"]]


def mapped_copy(data):
    [packet] = trees(data)
    [(_, (_, claim), (_, proof))] = list(occurrences(packet, "derivation"))
    assert claim[0].strip('"') == "copyScoped" and claim[1][0] == '"Bind"', claim
    binder, body = claim[1][1]
    assert binder == "lam" or binder.endswith("."), binder
    assert body == ['"Step"', ['"Step"', ['"Nil"']]], body
    child = ['"proof:ScopeTerm"', ['"proof:NatStep"', ['"proof:NatStep"', ['"proof:NatNil"']]]]
    assert proof == ['"proof:CopyScope"', child, child], proof

def boxed_bound(data, name):
    """Match the same local at the body of a spelled or positional binder."""
    target = json.dumps(name)
    for _, body in occurrences(trees(data), '"Box"'):
        if len(body) != 2 or not isinstance(body[0], str):
            continue
        slot, use = body
        if slot == "lam" or slot.endswith("."):
            if use == [target, "^0"] or slot.endswith(".") and use == [target, slot[:-1]]:
                return True
    return False
