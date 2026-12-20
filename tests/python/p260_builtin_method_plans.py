# Method calls on builtin receivers resolve through plans kept per call site:
# each case below runs in a loop (lowered code keeps a plan after the first
# call), in a generator (run by the machine) and in exec'd code.

class S(str):
    def zfill(self, width):
        return "S:" + str.zfill(self, width)

class L(list):
    def append(self, x):
        list.append(self, x * 10)

class D(dict):
    def get(self, k, d=None):
        return ("D", dict.get(self, k, d))

def run_overrides():
    out = []
    for s in ("ab", S("ab"), "cd", S("cd")):
        out.append(s.zfill(4))
    lst = L()
    for i in range(3):
        lst.append(i)
    out.append(lst)
    for d in ({"a": 1}, D(a=1)):
        out.append(d.get("a"))
    return out

# a method assigned on a subclass after its calls were planned
class T(str):
    pass

def late(xs):
    return [x.center(5, "*") for x in xs]

def run_late():
    t = T("q")
    first = late([t, "q", t])
    T.center = lambda self, w, f=" ": "late:" + str(self)
    second = late([t, "q", t])
    del T.center
    third = late([t, "q", t])
    return first, second, third

# __getattribute__ and __getattr__ on subclasses
class G(str):
    def __getattribute__(self, name):
        if name == "upper":
            return lambda: "intercepted"
        return str.__getattribute__(self, name)

class H(str):
    def __getattr__(self, name):
        return lambda *a: "missing:" + name

def run_hooks():
    out = []
    for s in (G("x"), "x", H("y"), G("z")):
        out.append(s.upper())
        out.append(s.lower())
    out.append(H("y").no_such_method(1))
    return out

# super() into builtin methods
class U(str):
    def split(self, sep=None):
        return ["U"] + super().split(sep)
    def title(self):
        return super().title() + "!"

class M(dict):
    def __setitem__(self, k, v):
        super().__setitem__(k, v * 2)
    def keys(self):
        return sorted(super().keys())

def run_super():
    u = U("a b c")
    m = M()
    for i in range(3):
        m[i] = i
    return u.split(), u.title(), m, m.keys(), [U("x y").split() for _ in range(2)]

# unbound calls through the type
def run_unbound():
    out = []
    for s in ("abc", S("abc"), "Xy"):
        out.append(str.upper(s))
        out.append(str.zfill(s, 5))
        out.append(str.__len__(s))
    out.append(list.copy([1, 2]))
    out.append(dict.get({"k": 3}, "k"))
    out.append(int.bit_length(255))
    out.append(bytes.zfill(b"7", 3))
    try:
        str.upper(5)
    except TypeError as e:
        out.append(str(e))
    return out

# the other builtin forms
def run_forms():
    out = []
    for v in (5, -3, True, 2.5, (1, 2, 1), [3, 1], {"a": 1}, {1, 2}, frozenset([4]), b"ab", 3 + 4j, range(3), slice(1, 5)):
        if isinstance(v, bool):
            out.append(v.bit_length())
        elif isinstance(v, int):
            out.append((v.bit_length(), v.conjugate(), v.__index__()))
        elif isinstance(v, float):
            out.append((v.is_integer(), v.hex()))
        elif isinstance(v, tuple):
            out.append((v.count(1), v.index(2)))
        elif isinstance(v, list):
            w = v.copy()
            w.sort()
            out.append(w)
        elif isinstance(v, dict):
            out.append(list(v.items()))
        elif isinstance(v, (set, frozenset)):
            out.append(sorted(v.union({9})))
        elif isinstance(v, bytes):
            out.append((v.hex(), v.upper(), v.zfill(5)))
        elif isinstance(v, complex):
            out.append(v.conjugate())
        elif isinstance(v, range):
            out.append(v.__len__())
        else:
            out.append(v.indices(3))
    return out

def gen_all():
    yield run_overrides()
    yield run_late()
    yield run_hooks()
    yield run_super()
    yield run_unbound()
    yield run_forms()

for r in (run_overrides(), run_late(), run_hooks(), run_super(), run_unbound(), run_forms()):
    print(r)
print(list(gen_all()) == [run_overrides(), run_late(), run_hooks(), run_super(), run_unbound(), run_forms()])

# the same in exec'd code (the machine's, or lowered once it pays)
src = """
class E(str):
    def zfill(self, w):
        return "E:" + super().zfill(w)
def f(xs):
    return [x.zfill(3) + x.upper() for x in xs]
r = [f(["a", E("b")]) for _ in range(3)]
E.upper = lambda self: "patched"
r.append(f(["a", E("b")]))
"""
g = {}
for _ in range(3):
    exec(src, g)
    print(g["r"])
print(eval("'ab'.zfill(4) + str.upper('cd')"))

# errors keep CPython's words
for bad in (lambda: "x".nosuch(), lambda: (5).nosuch, lambda: str.zfill(5, 3), lambda: [].nosuch()):
    try:
        bad()
    except (AttributeError, TypeError) as e:
        print(type(e).__name__, e)

# every method's and slot wrapper's refusal of its arguments, in CPython's
# words (by the parser CPython's member has: METH_NOARGS, METH_O, Argument
# Clinic's positional or keyword parser, a slot wrapper)
def refusal(f):
    try:
        f()
        return "-"
    except Exception as e:
        return type(e).__name__ + ": " + str(e)

for mk in (lambda: 5, lambda: 1.5, lambda: 1j, lambda: [1, 2], lambda: (1, 2), lambda: {1: 2}, lambda: {1},
           lambda: frozenset({1}), lambda: range(3), lambda: True, lambda: "s", lambda: b"b"):
    t = type(mk())
    for name in sorted(t.__dict__):
        if name in ("__init__", "__new__", "__sizeof__", "__getnewargs__", "__init_subclass__", "__subclasshook__",
                    "__class_getitem__", "__reduce_ex__", "__getstate__"):
            continue
        if not callable(getattr(mk(), name, None)) or (t is bool and name == "__invert__"):
            continue
        if (t.__name__, name) in (("list", "__reversed__"), ("dict", "__reversed__"), ("range", "__reversed__"),
                                  ("set", "__reduce__"), ("frozenset", "__reduce__"), ("bytes", "__bytes__"),
                                  ("float", "__getformat__")):
            continue
        out = [refusal(lambda: getattr(mk(), name)(*a)) for a in ((), (1, 2, 3, 4, 5, 6))]
        out.append(refusal(lambda: getattr(mk(), name)(zz=1)))
        print(t.__name__, name, "|", " | ".join(out))
