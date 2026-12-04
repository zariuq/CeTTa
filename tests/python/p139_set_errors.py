# a set's errors: unhashable members, a missing member, an empty pop
for make in (lambda: {[1], 2}, lambda: set([{}]), lambda: {1}.remove(2), lambda: set().pop(),
             lambda: frozenset([[]]), lambda: {1} - [1], lambda: {1}.issubset(5), lambda: hash({1})):
    try:
        make()
    except (TypeError, KeyError) as e:
        print(type(e).__name__, e)
s = {1, 2, 3}
s.remove(4)
