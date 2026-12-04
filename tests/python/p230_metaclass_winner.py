class Meta(type):
    def __new__(mcls, name, bases, ns, **kw):
        print("Meta.__new__", name, sorted(kw))
        return super().__new__(mcls, name, bases, ns)
    def __init__(cls, name, bases, ns, **kw):
        print("Meta.__init__", name, sorted(kw))
class Base(metaclass=Meta):
    def __init_subclass__(cls, **kw):
        print("init_subclass", cls.__name__, sorted(kw))
C = type("C", (Base,), {"x": 1}, flag=1)
print(type(C).__name__, C.x, C.__mro__[1].__name__)

class Quiet(type):
    pass
class QB(metaclass=Quiet):
    pass
D = type("D", (QB,), {})
print(type(D).__name__, D.__bases__[0].__name__)

class Entries:
    def __mro_entries__(self, bases):
        return (object,)
try:
    type("E", (Entries(),), {})
except TypeError as e:
    print("TypeError", e)

class M1(type):
    pass
class M2(type):
    pass
class A1(metaclass=M1):
    pass
class A2(metaclass=M2):
    pass
try:
    type("F", (A1, A2), {})
except TypeError as e:
    print("TypeError", e)
G = type("G", (), {})
print(G.__bases__, type(G).__name__)
