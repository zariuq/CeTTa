def ann(tag):
    print("ann", tag)
    return int
def dv(tag):
    print("default", tag)
    return 0
def g(a: int, /, b: str, *args: float, c: bytes, **kw: dict) -> None:
    pass
print(list(g.__annotations__))
def h(a: ann("a") = dv("a"), *, b: ann("b") = dv("b")) -> ann("r"):
    pass
print(h.__annotations__)
def plain(x):
    return x
print(plain.__annotations__, plain.__annotations__ is plain.__annotations__)
plain.__annotations__ = {"x": 1}
print(plain.__annotations__)
plain.__annotations__ = None
print(plain.__annotations__)
try:
    plain.__annotations__ = 5
except TypeError as e:
    print(e)
print((lambda y: y).__annotations__)
x: ann("x") = dv("x")
(y): ann("y") = 3
class O:
    pass
o = O()
o.attr: ann("attr") = 5
d = {}
d["k"]: ann("k")
if True:
    z: float = 1.5
w: int
print(__annotations__, "w" in globals(), o.attr)
class P:
    """doc"""
    __p: int
    q: str = "q"
    print(__annotations__)
class R(P):
    pass
print(P.__doc__, P.__annotations__, R.__annotations__)
def inner():
    local: ann("local") = 1
    unbound: Undefined
    return local
print(inner())
try:
    int.__annotations__
except AttributeError as e:
    print(e)
print(hasattr(int, "__annotations__"), hasattr(P, "__annotations__"))
