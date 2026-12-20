# __slots__ and the layout of bases (type_new's slots, solid_base, best_base)
def t(f):
    try:
        print(f())
    except Exception as e:
        print(type(e).__name__, e)

class S:
    __slots__ = ("b", "a")
s = S()
t(lambda: s.a)
s.a = 1
s.b = 2
print(s.a, s.b, type(S.__dict__["a"]).__name__, repr(S.__dict__["a"]), "__dict__" in dir(s), S.__slots__)
t(lambda: setattr(s, "c", 3))
t(lambda: s.__dict__)
del s.a
t(lambda: s.a)
t(lambda: delattr(s, "a"))
t(lambda: vars(s))
print([k for k in S.__dict__ if not k.startswith("__")])

class One:
    __slots__ = "x"
o = One()
o.x = 5
print(o.x, One.__slots__)

class WithDict:
    __slots__ = ("p", "__dict__")
w = WithDict()
w.p = 1
w.q = 2
print(w.p, w.q, w.__dict__)

class Sub(S):
    pass
u = Sub()
u.z = 9
u.a = 1
print(u.z, u.a, u.__dict__)

class Private:
    __slots__ = ("__hidden",)
    def set(self, v):
        self.__hidden = v
        return self.__hidden
print(Private().set(7), [k for k in Private.__dict__ if "hidden" in k])

for f in (lambda: type("B1", (), {"__slots__": (1,)}), lambda: type("B2", (), {"__slots__": ("a b",)}),
          lambda: type("B3", (), {"__slots__": ("a",), "a": 1}), lambda: type("B4", (int,), {"__slots__": ("a",)}),
          lambda: type("B5", (WithDict,), {"__slots__": ("__dict__",)}), lambda: type("B6", (), {"__slots__": ("__dict__", "__dict__")}),
          lambda: type("B7", (int,), {"__slots__": ()}).__name__, lambda: type("B8", (tuple,), {"__slots__": ("__dict__",)})(),
          lambda: type("Bad", (int, str), {}), lambda: type("Bad2", (list, dict), {}),
          lambda: type("Bad3", (S, One), {}), lambda: type("Ok", (S, object), {}).__base__.__name__):
    t(f)

class Mixin:
    pass
class ML(Mixin, list):
    pass
class LM(list, Mixin):
    pass
print(ML.__base__.__name__, LM.__base__.__name__, ML.__bases__ == (Mixin, list), ML([1, 2]))
class E(Exception, Mixin):
    pass
print(E.__base__.__name__, bool.__base__.__name__)
t(lambda: object.__new__(ML))
t(lambda: object.__new__(LM))
class N:
    def __new__(cls):
        return object.__new__(cls)
class NN(N):
    pass
print(type(NN()).__name__, type(object.__new__(NN)).__name__)
t(lambda: object.__new__(int))
t(lambda: list.__new__(dict))
