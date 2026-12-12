# The stringlib: the methods str, bytes and bytearray share (Objects/stringlib), each family over
# the same texts: results, the types of the results, and every refusal's message.
def show(f, *a, **k):
    try:
        r = f(*a, **k)
        print(repr(r))
    except Exception as e:
        print(type(e).__name__ + ":", e)

for mk in (str, lambda s: s.encode("latin-1"), lambda s: bytearray(s.encode("latin-1"))):
    T = lambda s: mk(s)
    for s in ["", "  a b\tc \x0b\x1c ", "a,b,,c", "Hello World", "x\ny\r\nz\rw\x0c\x1cq\x85r", "ab\tcd\te", "+12", "-x",
              "ÉcOLE été", "\xe9a\xe9B", "aaaa", "Title Case", "ǅx"]:
        try:
            t = T(s)
        except Exception:
            continue
        sp, c = T(" "), T(",")
        for name in ("strip", "lstrip", "rstrip", "split", "rsplit", "splitlines", "upper", "lower", "swapcase",
                     "title", "capitalize", "isalpha", "isalnum", "isdigit", "isspace", "islower", "isupper",
                     "istitle", "isascii", "expandtabs"):
            show(getattr(t, name))
        show(t.strip, c); show(t.lstrip, T("a ")); show(t.split, c); show(t.rsplit, c, 1); show(t.split, None, 1)
        show(t.rsplit, None, 1); show(t.split, c, maxsplit=0); show(t.splitlines, True); show(t.splitlines, keepends=True)
        show(t.find, c); show(t.rfind, c); show(t.find, c, 2); show(t.find, c, -3, -1); show(t.index, c)
        show(t.rindex, T("z")); show(t.count, c); show(t.count, T("")); show(t.count, T(""), 2, 4); show(t.find, T(""), 99)
        show(t.partition, c); show(t.rpartition, c); show(t.partition, T(""))
        show(t.replace, c, sp); show(t.replace, T(""), T("-")); show(t.replace, T(""), T("-"), 2); show(t.replace, c, T(""), 1)
        show(t.replace, c, T(";"), count=2)
        show(t.startswith, sp); show(t.endswith, T(" ")); show(t.startswith, (c, T("H"))); show(t.startswith, T("e"), 1)
        show(t.endswith, T("o"), 0, 5); show(t.removeprefix, T("He")); show(t.removesuffix, T("ld")); show(t.removesuffix, T(""))
        show(t.center, 9); show(t.center, 10, T("*")); show(t.ljust, 8, T("-")); show(t.rjust, 8); show(t.zfill, 6)
        show(t.expandtabs, 4); show(t.expandtabs, 0)
        # refusals
        show(t.find, 1.5); show(t.split, 1.5); show(t.strip, 3); show(t.replace, 1, sp); show(t.replace, sp, 1)
        show(t.startswith, 3); show(t.startswith, (sp, 3)); show(t.removeprefix, 3); show(t.center, 5, T("ab"))
        show(t.center, 5, 3); show(t.partition, 3); show(t.split, T("")); show(t.index, T("@@")); show(t.find, 300)
        show(t.ljust, "x"); show(t.zfill, "x"); show(t.split, c, "1")
show(b"abc".find, 98); show(bytearray(b"abc").count, 97); show(b"abc".index, 256); show(b"abc".find, -1)
show(b"a b".split, bytearray(b" ")); show(bytearray(b"a b").partition, memoryview(b" "))
print(type(bytearray(b"a b").split()[0]), type(b"x".upper()), type(bytearray(b"x").center(3)))
class S(str): pass
class B(bytes): pass
print(type(S("a b").split()[0]), type(B(b"a").upper()), S("ab").center(4, S("*")), B(b"ab").zfill(4))
print(str.upper.__name__, bytes.split.__qualname__, bytearray.strip, str.find)
# the refusals of each method's arguments
for n in ("find", "rfind", "index", "rindex", "count", "partition", "rpartition"):
    show(getattr("abc", n), 3)
for n in ("center", "ljust", "rjust"):
    show(getattr(b"abc", n), 5, b"xy"); show(getattr(b"abc", n), 5, 3); show(getattr(b"abc", n), 5, "x"); show(getattr(bytearray(b"a"), n), 5, bytearray(b""))
    show(getattr("abc", n), 5, "xy"); show(getattr("abc", n), 5, 3)
show(b"abc".find, "x"); show(b"abc".count, 1.5); show(b"abc".startswith, "a"); show(b"abc".startswith, (b"a", "a")); show(b"abc".startswith, ("a", b"a"))
show(b"abc".strip, "a"); show(b"abc".split, "a"); show(b"abc".partition, "a"); show(b"abc".replace, "a", b"b"); show(b"abc".removeprefix, "a")
show("abc".split, 3); show("abc".strip, 3); show("abc".rstrip, 3); show("abc".replace, 3, "b"); show("abc".replace, "a", 3)
show("abc".startswith, 3); show("abc".endswith, ("a", 3)); show("abc".removesuffix, 3); show("abc".expandtabs, "x")

# each method's refusal of its arguments, in CPython's words (its parser's)
def refusal(f):
    try:
        f()
        return "-"
    except TypeError as e:
        return str(e)

for mk in (str, bytes, bytearray):
    for name in ("find", "rfind", "index", "rindex", "count", "partition", "rpartition", "split", "rsplit",
                 "splitlines", "strip", "lstrip", "rstrip", "replace", "startswith", "endswith", "removeprefix",
                 "removesuffix", "center", "ljust", "rjust", "zfill", "expandtabs", "upper", "lower", "swapcase",
                 "title", "capitalize", "isalnum", "isalpha", "isdigit", "isspace", "istitle", "isascii", "join",
                 "translate", "maketrans"):
        m = getattr(mk(b"ab" if mk is not str else "ab"), name, None)
        if m is None:
            continue
        print(mk.__name__, name, "|", refusal(lambda: m()), "|", refusal(lambda: m(1, 2, 3, 4, 5, 6)), "|",
              refusal(lambda: m(zz=1)))
