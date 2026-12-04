# Attribute reads and writes through a class's data descriptors: properties
# and __slots__ members read by plans, kept right when classes change.

class File:
    def __init__(self, fd):
        self._fd = fd

    @property
    def closed(self):
        return self._fd < 0

    @property
    def fd(self):
        return self._fd


def read_closed(f, n):
    return [f.closed for _ in range(n)]


f = File(3)
print(read_closed(f, 3), f.fd)
f._fd = -1
print(read_closed(f, 2))

# a data descriptor comes before the instance's own entry
f.__dict__["closed"] = "own"
print(f.closed, f.__dict__["closed"])


class Sub(File):
    @property
    def closed(self):
        return "sub:" + str(self._fd)


class Plain(File):
    closed = "class value"


class Meth(File):
    def closed(self):
        return "method"


for o in (File(1), Sub(2), Plain(3), Meth(4)):
    c = o.closed
    print(type(o).__name__, c if not callable(c) else c())

# replaced at run time, after the reads were planned
g = File(5)
print(read_closed(g, 2))
File.closed = property(lambda self: "replaced")
print(read_closed(g, 2))
del File.closed
try:
    g.closed
except AttributeError as e:
    print("AttributeError:", e)
File.closed = property(lambda self: self._fd * 10)
print(read_closed(g, 1))

# a property with no getter, a setter, a deleter
class Box:
    def __init__(self):
        self._v = 0
    def _set(self, v):
        self._v = v * 2
    def _del(self):
        self._v = None
    v = property(None, _set, _del)
    w = property(lambda self: self._v, _set, _del)

b = Box()
try:
    b.v
except AttributeError as e:
    print("AttributeError:", e)
b.w = 4
print(b.w)
del b.w
print(b.w)

# property.__init__ run again changes the getter
p = property(lambda self: "first")
class Q:
    x = p
q = Q()
print([q.x for _ in range(2)])
p.__init__(lambda self: "second")
print([q.x for _ in range(2)])

# a getter that raises AttributeError falls back to __getattr__
class Lazy:
    @property
    def value(self):
        raise AttributeError("no value yet")
    def __getattr__(self, name):
        return "fallback:" + name

lz = Lazy()
print(lz.value, lz.other, [lz.value for _ in range(2)])

# a subclass of property with its own __get__
class logged(property):
    def __get__(self, obj, tp=None):
        return ("logged", super().__get__(obj, tp))

class L:
    @logged
    def x(self):
        return 7

print(L().x, [L().x for _ in range(2)])


# __slots__ members: read, written, deleted, unset
class Point:
    __slots__ = ("x", "y")
    def __init__(self, x):
        self.x = x

def touch(pt, n):
    out = []
    for i in range(n):
        pt.x = pt.x + i
        out.append(pt.x)
    return out

pt = Point(1)
print(touch(pt, 4))
try:
    pt.y
except AttributeError as e:
    print("AttributeError:", e)
pt.y = 9
print(pt.y)
del pt.y
try:
    del pt.y
except AttributeError as e:
    print("AttributeError:", e)
try:
    pt.z = 1
except AttributeError as e:
    print("AttributeError:", e)


class Point3(Point):
    __slots__ = ("z",)

p3 = Point3(2)
p3.z = 3
print(touch(p3, 2), p3.z)


class WithDict(Point):
    pass

wd = WithDict(4)
wd.extra = 5
print(touch(wd, 2), wd.extra, sorted(wd.__dict__))

# a member descriptor put on a class it does not belong to
class Other:
    pass
Other.x = Point.__dict__["x"]
try:
    Other().x
except TypeError as e:
    print("TypeError:", e)

# the same reads in a generator (the machine) and in exec'd code
def gen(o):
    yield o.closed
    yield o.fd
    yield pt.x

print(list(gen(File(8))))
ns = {"File": File, "pt": pt}
exec("r = [File(6).closed, pt.x]\npt.x = 100\nr.append(pt.x)", ns)
print(ns["r"])
