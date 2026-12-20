# the operator protocol: number slots of both operands before a sequence's
# concatenation or repetition; in-place operators' own symbols
def t(f):
    try:
        print(f())
    except Exception as e:
        print(type(e).__name__, e)

class X:
    def __radd__(self, o):
        return "radd"
    def __rmul__(self, o):
        return "rmul"
class L(list):
    pass
class N(list):
    def __add__(self, o):
        return NotImplemented
class I:
    def __index__(self):
        return 2
l = [1]
l += X()
print(l)
print("a" + X(), [1] + X(), (1,) + X(), b"x" + X(), "a" * X(), [1] * X(), bytearray(b"z") * X())
for f in (lambda: [1] * "x", lambda: b"x" * b"y", lambda: "a" * "b", lambda: (1,) * 2.0, lambda: L([1]) * "x",
          lambda: [1] * I(), lambda: I() * (1,), lambda: L([1]) + 1, lambda: [1] + (1,), lambda: (1,) + [1],
          lambda: 2.0 * (1,), lambda: True * [1], lambda: N([1]) + [2], lambda: N([1]) + 3, lambda: L([1]) + [2],
          lambda: type(L([1]) * 2).__name__, lambda: "ab" * I(), lambda: 1 + "a", lambda: [] - [], lambda: 1 @ 2):
    t(f)
def ip(a, b, op):
    g = {"a": a, "b": b}
    exec("a " + op + "= b", g)
    return g["a"]
for op in ("+", "-", "*", "**", "@", "//", "%", "<<", "&"):
    t(lambda: ip(1, "a", op))
for a, b, op in (([1], "a", "*"), ({}, [1], "*"), ((1,), 5, "+"), ("a", 5, "+"), (2.0, (1,), "*"), (5, [1], "*"),
                 ([1], X(), "+"), (L([1]), [2], "+"), ([1], I(), "*"), ((1,), I(), "*"), ("a", 3, "*"), ([1, 2], (3,), "+")):
    t(lambda: ip(a, b, op))
class P:
    pass
for f in (lambda: setattr([], "append", 1),
          lambda: delattr([], "append"), lambda: setattr([], "zz", 1), lambda: delattr([], "zz"),
          lambda: setattr(slice(1), "start", 1), lambda: delattr(slice(1), "start"), lambda: setattr(range(1), "start", 1),
          lambda: delattr(P(), "q"), lambda: setattr(1, "x", 2), lambda: range(1, 9, 2).start, lambda: range.start):
    t(f)
