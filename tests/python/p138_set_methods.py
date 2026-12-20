a = {"apple", "banana", "cherry", "date"}
b = {"cherry", "date", "elderberry", "fig", "grape"}
print(a | b, a & b, a - b, b - a, a ^ b)
print(a.union(b, ["kiwi"]), a.intersection(b), a.difference(b, {"apple"}), a.symmetric_difference(b))
print(a <= b, a < a | b, a | b > a, a >= a, a.issubset(a | b), a.issuperset({"apple"}), a.isdisjoint(b))
c = set(a); c |= b; print(c)
c = set(a); c &= b; print(c)
c = set(a); c -= b; print(c)
c = set(a); c ^= b; print(c)
c = set(a); c.update(["x", "y"], "z"); print(c)
c = set(range(20)); c.difference_update(range(0, 20, 3)); print(c)
c = set(range(20)); c.intersection_update(range(5, 50)); print(c)
c = set(a); c.symmetric_difference_update(["apple", "kiwi"]); print(c)
c = set(a); c.discard("apple"); c.discard("nope"); c.remove("banana"); print(c, len(c))
try:
    c.remove("nope")
except KeyError as e:
    print("KeyError", e)
f = frozenset(a)
print(f, frozenset(), f | b, b | f, f & b, type(f - b).__name__, type(b - f).__name__)
print(f == a, a == f, f != a, hash(frozenset({1, 2, 3})), hash(frozenset()), hash(frozenset(["a"])))
print({f: 1}[frozenset(a)], f in {f}, {1, 2} in {frozenset({1, 2})}, f.copy() is f)
d = {frozenset({1}): "one", frozenset({1, 2}): "two"}
print(d[frozenset([2, 1])], sorted(map(sorted, d)))
p = set(range(100)); q = {5, 6}
print(p - q == set(range(100)) - {5, 6}, len(q - p), q & p)
print(set("abracadabra") - set("alacazam"))
s = {3, 1, 2}
print(s.pop(), s.pop(), s, s.clear(), s)
try:
    {1} | [2]
except TypeError as e:
    print(e)
try:
    {1} < [2]
except TypeError as e:
    print(e)
print(dict.fromkeys("abc"), dict.fromkeys([1, 2], 0))
