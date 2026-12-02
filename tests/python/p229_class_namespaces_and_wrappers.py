import sys

# a class body's namespace from __prepare__: every store and read through it
class Recording(dict):
    def __setitem__(self, key, value):
        print("set", key)
        super().__setitem__(key, value)
    def __getitem__(self, key):
        print("get", key)
        return super().__getitem__(key)
    def __delitem__(self, key):
        print("del", key)
        super().__delitem__(key)
class M(type):
    @classmethod
    def __prepare__(metacls, name, bases, **kwds):
        return Recording()
class A(metaclass=M):
    x = 1
    y = x + 1
    del x
    def f(self):
        return 2
print(A.y, hasattr(A, "x"), A().f())

class Plain(dict):
    pass
class P(type):
    @classmethod
    def __prepare__(metacls, name, bases):
        return Plain()
class B(metaclass=P):
    z = 3
print(B.z)

class Unique(dict):
    def __setitem__(self, key, value):
        if key in self and not key.startswith("__"):
            raise TypeError("reused key " + repr(key))
        dict.__setitem__(self, key, value)
class U(type):
    @classmethod
    def __prepare__(metacls, name, bases):
        return Unique()
try:
    class C(metaclass=U):
        a = 1
        a = 2
except TypeError as e:
    print("TypeError", e)

class Missing(dict):
    def __delitem__(self, key):
        raise KeyError(key)
class MM(type):
    @classmethod
    def __prepare__(metacls, name, bases):
        return Missing()
try:
    class D(metaclass=MM):
        q = 1
        del q
except NameError as e:
    print("NameError", e, type(e.__context__).__name__)

# direct subclasses and the method resolution order
class Base:
    pass
class Left(Base):
    pass
class Right(Base):
    pass
class Both(Left, Right):
    pass
print(Base.__subclasses__(), Left.__subclasses__(), Both.mro(), type.mro(Right))
# a metaclass reaches type.__subclasses__ through its own MRO, unbound: call it on type
print(type.__subclasses__(M), A.__subclasses__())

# staticmethod and classmethod as CPython 3.15 makes them
def g(a):
    "doc of g"
    return a * 2
sm, cm = staticmethod(g), classmethod(g)
print(sm.__func__ is g, sm.__wrapped__ is g, cm.__func__ is g, sm.__isabstractmethod__, sm(4))
print(sm.__name__, sm.__qualname__, sm.__doc__, sm.__module__, cm.__name__, sorted(sm.__dict__))
print(repr(sm).startswith("<staticmethod(<function g at 0x"), repr(cm).startswith("<classmethod(<function g at"))
class K:
    @staticmethod
    def s():
        return "s"
    @classmethod
    def c(cls):
        return cls.__name__
print(K.s(), K.c(), K().s(), K.__dict__["s"].__func__.__name__, staticmethod[int])

# sys.intern
print(sys.intern("abc") == "abc")
class S(str):
    pass
for x in (S("a"), 5):
    try:
        sys.intern(x)
    except TypeError as e:
        print("TypeError", e)
