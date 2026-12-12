class M(type):
    def __instancecheck__(cls, x):
        print("instancecheck", cls.__name__, x)
        return x == 1

    def __subclasscheck__(cls, c):
        print("subclasscheck", cls.__name__, c.__name__)
        return c is int


class C(metaclass=M):
    pass


class H:
    def __instancecheck__(self, x):
        return "yes"

    def __subclasscheck__(self, c):
        return 0


print(isinstance(1, C), isinstance(2, C), isinstance(C(), C), issubclass(int, C), issubclass(str, C), issubclass(C, C))
print(isinstance(1, (str, C)), isinstance(1, H()), issubclass(int, H()), isinstance(1, int | C))
for bad in (lambda: isinstance(1, 5), lambda: issubclass(int, 5), lambda: isinstance(1, list[int])):
    try:
        bad()
    except TypeError as e:
        print("TypeError", e)
match 1:
    case C():
        print("matched C")
match 2:
    case C():
        print("matched C again")
    case _:
        print("not C")


class E(Exception, metaclass=type("EM", (type,), {"__subclasscheck__": lambda cls, c: print("never") or True})):
    pass


try:
    raise ValueError("v")
except E:
    print("caught as E")
except ValueError as e:
    print("caught", type(e).__name__)
