# generic attribute lookup: where each kind of class attribute meets the instance's own
def t(f):
    try:
        print(f())
    except Exception as e:
        print(type(e).__name__, e)

class C:
    x = 1
    def m(self):
        return "m"
    @property
    def p(self):
        return "prop"
    @classmethod
    def cm(cls):
        return cls.__name__
    @staticmethod
    def sm():
        return "sm"
    class Inner:
        pass
o = C()
print(o.x, o.m(), o.p, o.cm(), o.sm(), o.Inner.__name__, type(o.m).__name__, o.m.__self__ is o)
o.m = 5
o.x = 2
o.__dict__["p"] = "shadow"
print(o.m, o.x, C.x, o.p, o.__dict__)
del o.m
print(o.m())
o.f = lambda: "own function, not bound"
print(o.f())
C.x = 10
q = C()
print(q.x)
C.x = 11
print(q.x, o.x)
t(lambda: q.nothing)
try:
    q.nothing
except AttributeError as e:
    print(e.name, e.obj is q)
print(q.__class__.__name__, type(q.__init__).__name__, type(q.__eq__).__name__, q.__eq__(q), q.__ne__(1))

class G:
    a = 1
    def __getattr__(self, name):
        return "missing " + name
g = G()
print(g.a, g.b, getattr(g, "c"))

class GA:
    def __getattribute__(self, name):
        if name == "special":
            return "intercepted"
        return object.__getattribute__(self, name)
ga = GA()
ga.y = 3
print(ga.special, ga.y)
t(lambda: ga.zz)

class Desc:
    def __get__(self, obj, tp=None):
        return ("get", obj is None)
    def __set__(self, obj, value):
        obj.__dict__["_d"] = value * 2
class NonData:
    def __get__(self, obj, tp=None):
        return "nondata"
class D:
    d = Desc()
    n = NonData()
dd = D()
dd.d = 21
dd.__dict__["d"] = "shadow ignored"
print(dd.d, dd._d, dd.n, D.d)
dd.n = "own wins"
print(dd.n)

class Base:
    def hello(self):
        return "base hello " + type(self).__name__
class Sub(Base):
    pass
print(Sub().hello())

class Slots:
    __slots__ = ()
class P:
    @property
    def v(self):
        return self._v
    @v.setter
    def v(self, value):
        self._v = value + 1
pp = P()
pp.v = 1
print(pp.v)
t(lambda: setattr(P, "w", property(lambda s: 1)) or setattr(pp, "w", 2))

class S:
    def __setattr__(self, name, value):
        object.__setattr__(self, name, "set:" + str(value))
ss = S()
ss.k = 1
print(ss.k)

class MyDict(dict):
    pass
md = C()
md.__dict__ = MyDict(z=7)
print(md.z, type(md.__dict__).__name__)
C.len = len
print(C().len([1, 2]))
