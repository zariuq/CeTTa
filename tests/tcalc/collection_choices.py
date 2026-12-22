"""Enumerate the choices a pattern has inside a bag, set or vector.

A place in a proof records them as `(choose i j ...)`. Each number counts from
zero among the options left at that point, and a single option is not written.
This works from the written pattern and its members alone. The matcher under
test plays no part.
"""

from itertools import combinations, product


def subsets(items):
    return [part for n in range(len(items) + 1) for part in combinations(items, n)]


def numbered(options):
    """Prefix each option with its position, unless there is nothing to choose."""
    return [((i,) if len(options) > 1 else (), option) for i, option in enumerate(options)]


def one_member(kind, live):
    """A bag loses the member it matches. A set may also retain it, and a vector gives its first."""
    if kind == "vec":
        return [(live[:1], live[1:])] if live else []
    return [((x,), rest) for x in live
            for rest in [tuple(y for y in live if y != x), *([live] if kind == "set" else [])]]


def subcollection(kind, live):
    """Every way to give a slot some of the members, with the digits naming it."""
    if kind == "vec":
        return [(digits, (live[:i], live[i:])) for digits, i in numbered(range(len(live) + 1))]
    # One digit for each member. The slot leaves it, takes it, or in a set does both.
    return [(digits, (tuple(x for x, d in zip(live, digits) if d != 0),
                      tuple(x for x, d in zip(live, digits) if d != 1)))
            for digits in product(range(3 if kind == "set" else 2), repeat=len(live))]


def slot(kind, live, pattern):
    """A nested pattern lists the single members before the other subcollections."""
    single = one_member(kind, live)
    if pattern == "member":
        return numbered(single)
    if pattern == "nested" and len(single) > 1:
        return [((i,), split) for i, split in enumerate(single)] + [
            ((len(single), *digits), split) for digits, split in subcollection(kind, live) if split not in single]
    return subcollection(kind, live)


def fill(kind, live, patterns):
    if not patterns:
        return [((), ())] if not live else []
    first, *later = patterns
    # Two occurrences and two rigid slots leave one for each.
    if first == "nested" and kind != "set" and len(live) == len(patterns) and set(later) <= {"member"}:
        first = "member"
    return [(digits + more, (picked, *others))
            for digits, (picked, rest) in slot(kind, live, first)
            for more, others in fill(kind, rest, later)]


def matches(kind, size, patterns):
    """Divide every member among the slots: (digits, positions in each slot)."""
    return fill(kind, tuple(range(size)), patterns)


def reordered(kind, size, patterns, order):
    """Follow each choice when the members change places. `order` lists the old positions."""
    place = {old: new for new, old in enumerate(order)}
    later = {tuple(map(frozenset, slots)): digits for digits, slots in matches(kind, size, patterns)}
    return {digits: later[tuple(frozenset(place[x] for x in slot) for slot in slots)]
            for digits, slots in matches(kind, size, patterns)}


def rule_in_context(kind, members, ports):
    """Match a sequence of members with a remainder, possibly inside a larger collection.

    Give the place of each match and the old members it leaves. `ports` lists the
    members by position. In a set the context, the remainder or both may hold on to
    a member, and one matched again is kept until its last use.
    """
    everything = tuple(range(members))
    found = []
    for inside in subsets(everything):
        if not set(ports) <= set(inside) or kind == "bag" and len(inside) < 2:
            continue
        for shared in subsets(inside) if kind == "set" else [()]:
            for more in subsets(tuple(x for x in inside if x in ports)) if kind == "set" else [()]:
                remainder = {x for x in inside if x not in ports} | set(more)
                places = tuple(("keep", str(x)) if x in shared else str(x) for x in inside)
                if inside == everything and not shared:
                    cut = ()
                elif len(inside) > 1:
                    cut = (("cut", *places),)
                elif inside == everything:
                    cut = (("in", ('"Members"', ('"A"',))), ("keep", "0"))
                else:
                    cut = places
                live, digits = list(inside), []
                for i, x in enumerate(ports):
                    kept = x in ports[i + 1:] or x in remainder
                    if kind == "set":
                        # Members no longer needed have left before this slot.
                        digits.append(str(2 * live.index(x) + kept))
                    elif len(live) > 1:
                        digits.append(str(live.index(x)))
                    if kind == "bag" or not kept:
                        live.remove(x)
                left = (set(everything) - set(inside)) | set(shared) | remainder
                found.append((("at", *cut, ("choose", *digits)), tuple(sorted(left))))
    return found
