# Builtin functions called directly (len, isinstance) and builtin names read
# from the builtins module's namespace, which a program may change.
import builtins


def lens(xs):
    return [len(x) for x in xs]


class Sized:
    def __len__(self):
        return 3

class Neg:
    def __len__(self):
        return -1

class StrSub(str):
    def __len__(self):
        return 99

print(lens(["", "abc", "żółw", "\U0001f600x", [], [1, 2], (), (1, 2, 3), {}, {1: 2}, b"", b"ab",
            bytearray(b"xyz"), range(10), range(10, 0, -3), range(5, 5), range(-5, 5, 2), {1, 2},
            frozenset(), Sized(), StrSub("ab"), "a" * 1000]))
print(len(range(0, 2 ** 70, 2 ** 60)))
for bad in (5, None, 1.5, len, Neg()):
    try:
        len(bad)
    except (TypeError, ValueError) as e:
        print(type(e).__name__ + ":", e)
try:
    len()
except TypeError as e:
    print("TypeError:", e)
try:
    len("a", "b")
except TypeError as e:
    print("TypeError:", e)
try:
    len(range(2 ** 64))
except OverflowError as e:
    print("OverflowError:", e)


class Meta(type):
    def __instancecheck__(cls, x):
        return x == "magic"

class Magic(metaclass=Meta):
    pass

class Base:
    pass

class Derived(Base):
    pass


def checks(x):
    return [isinstance(x, str), isinstance(x, int), isinstance(x, (bytes, list)), isinstance(x, object),
            isinstance(x, bool), isinstance(x, Base), isinstance(x, Magic), isinstance(x, ((float,), type(None)))]


for x in ("s", 1, True, 2 ** 80, 1.5, None, b"b", [1], (), {}, Derived(), Base(), StrSub("q"), "magic", Magic()):
    print(repr(x)[:12], checks(x))
for bad in (1, (int, 2), "str"):
    try:
        isinstance(1, bad)
    except TypeError as e:
        print("TypeError:", e)

# a global of a builtin's name shadows it, in the module and in functions
def f(s):
    return len(s), isinstance(s, str)

print(f("abc"))
len = lambda x: "global len"
print(f("abc"), len("x"))
del len
print(f("abc"))

# the builtins module's namespace changed: assigned, deleted, restored
old_len, old_isinstance = builtins.len, builtins.isinstance
builtins.len = lambda x: 42
print(f("abc"), len("abcd"), "abc".zfill(5), lens(["xy"]))
del builtins.isinstance
try:
    f("abc")
except NameError as e:
    print("NameError:", e)
builtins.isinstance = lambda a, b: "mine"
print(f("abc"))
builtins.len, builtins.isinstance = old_len, old_isinstance
print(f("abc"), lens(["xy", [1]]))

# a new builtin name, and one the module shadows
builtins.answer = 41
def g():
    return answer + 1
print(g())
answer = 0
print(g())
del answer
del builtins.answer
try:
    g()
except NameError as e:
    print("NameError:", e)
print("len" in dir(builtins), builtins.len is len, sorted(vars(builtins))[:3])


# the same in a generator (the machine) and in exec'd code
def gen(xs):
    for x in xs:
        yield len(x), isinstance(x, (list, tuple))

print(list(gen(["ab", [1, 2, 3], (4,)])))
ns = {}
exec("r = [len('abc'), isinstance(3, int)]", ns)
print(ns["r"])
exec("r = len('abc')", {"len": lambda x: "theirs"}, ns)
print(ns["r"])
