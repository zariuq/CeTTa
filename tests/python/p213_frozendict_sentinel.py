fd = frozendict({"a": 1, "b": 2})
print(fd, type(fd).__mro__, hash(fd) == hash(frozendict(b=2, a=1)), fd == {"a": 1, "b": 2}, fd | {"c": 3})
print(repr(frozendict()), frozendict(a=1)["a"], len(fd), list(fd), "a" in fd, fd.get("z", 0))
print(type(fd.keys()).__name__, fd.keys(), fd.items(), list(reversed(fd)))
print(type({} | fd).__name__, type(fd | {}).__name__, type(fd | fd).__name__, {"x": 0} | fd)
print(fd.copy() is fd, frozendict(fd) is fd, isinstance(fd, dict), dict(fd), {**fd})
for code in ["frozendict(1)", "fd < fd", "fd.clear()", "frozendict([1])", "frozendict({}, {})", "hash(frozendict(a=[]))", "fd['zz']"]:
    try:
        print(code, "->", eval(code))
    except Exception as e:
        print(code, "->", type(e).__name__, e, getattr(e, "__notes__", None))
try:
    fd["x"] = 1
except TypeError as e:
    print(e)
try:
    del fd["a"]
except TypeError as e:
    print(e)
class F(frozendict): pass
f2 = F(x=1)
print(repr(f2), type(f2.copy()).__name__, F.fromkeys("a"), frozendict[str, int], fd.__getnewargs__())
S = sentinel("S")
print(repr(S), type(S).__name__, S is S, bool(S), type(S).__mro__, S.__module__, S.__name__, S.__reduce__())
print(S | int, int | S, repr(sentinel("A", repr="<A>")))
for code in ["sentinel('X', 1)", "sentinel(1)", "sentinel()"]:
    try:
        eval(code)
    except TypeError as e:
        print(code, "->", e)
try:
    S.__name__ = "y"
except AttributeError as e:
    print(e)
try:
    class T(sentinel): pass
except TypeError as e:
    print(e)
try:
    dict([1])
except TypeError as e:
    print(repr(e), e.__notes__)
try:
    {}.update([(1, 2, 3)])
except ValueError as e:
    print(e)
x = frozendict(a=1)
x.update({})
