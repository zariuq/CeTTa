class Point:
    """A point."""
    dims = 2
    def __init__(self, x, y):
        self.x = x
        self.y = y
    def norm1(self):
        return abs(self.x) + abs(self.y)
    def __repr__(self):
        return "Point(" + str(self.x) + ", " + str(self.y) + ")"
p = Point(3, -4)
print(p, p.norm1(), p.dims, Point.dims, p.x)
p.x = 10
print(p, Point.__name__, Point.__doc__, type(p).__name__)
class Point3(Point):
    dims = 3
    def __init__(self, x, y, z):
        super(Point3, self).__init__(x, y)
        self.z = z
    def __repr__(self):
        return "Point3(" + str(self.x) + ", " + str(self.y) + ", " + str(self.z) + ")"
q = Point3(1, 2, 3)
print(q, q.norm1(), q.dims, isinstance(q, Point), issubclass(Point3, Point), Point3.__mro__)
class Util:
    @staticmethod
    def add(a, b):
        return a + b
    @classmethod
    def make(cls):
        return cls.__name__
print(Util.add(2, 3), Util().add(4, 5), Util.make(), Util().make())
class Lazy:
    def __getattr__(self, name):
        return "computed " + name
lz = Lazy()
lz.real = 1
print(lz.real, lz.other, hasattr(lz, "anything"), getattr(p, "missing", "dflt"))
setattr(p, "y", 99)
print(p.y, p.__class__ is Point, sorted(p.__dict__))
class MyError(ValueError):
    pass
try:
    raise MyError("custom", 7)
except ValueError as e:
    print(type(e).__name__, e.args, e, isinstance(e, MyError))
class Shout:
    def __str__(self):
        return "LOUD"
print(Shout(), str(Shout()), [Point(0, 1)])
