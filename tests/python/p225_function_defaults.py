def foo(p1, p2=0, *, k1, k2=0):
    return p1 + p2 + k1 + k2
print(foo.__kwdefaults__, foo.__defaults__)
foo.__kwdefaults__ = {"k1": 0}
try:
    print(foo(1, k1=10))
except TypeError as e:
    print("TypeError", e)
print(foo(1, k1=10, k2=5))
foo.__defaults__ = (7,)
print(foo(1, k1=1, k2=1))
foo.__defaults__ = None
try:
    foo(1, k1=1, k2=1)
except TypeError as e:
    print("TypeError", e)
foo.__kwdefaults__ = None
print(foo.__kwdefaults__)
class X:
    def f(self, *, __a=42):
        return __a
print(X().f(), X.f.__kwdefaults__)
def foo(*, k1=1, k2=2):
    return (k1, k2)
d = foo.__kwdefaults__
print(d is foo.__kwdefaults__, d)
d["k2"] = 20
print(foo())
class D(dict):
    pass
foo.__kwdefaults__ = D(k1=7)
print(type(foo.__kwdefaults__).__name__, foo(k2=3))
class T(tuple):
    pass
def g(a=1, b=2):
    return a, b
g.__defaults__ = T((5, 6))
print(type(g.__defaults__).__name__, g())
for bad in ([1], "x"):
    try:
        g.__defaults__ = bad
    except TypeError as e:
        print("TypeError", e)
    try:
        foo.__kwdefaults__ = bad
    except TypeError as e:
        print("TypeError", e)
class C:
    def m[T](self, *, __b=3):
        return __b
print(C().m(), C.m.__kwdefaults__)
