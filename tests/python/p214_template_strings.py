from string.templatelib import Template, Interpolation, convert

name = "World"
t = t"Hello {name}! {name!r:>9} {1+1=}"
print(t)
print(t.strings)
print(t.interpolations)
print(t.values)
print(type(t), type(t).__module__, Template.__name__, Template.__qualname__)
print(list(t))
print(list(t"{name}{name}"))
print(t"{name}{name}".strings)
print(t"".strings, t"".interpolations, list(t""))
w = 6
x = 3.14159
print(t"{x:{w}.{2}f}".interpolations)
print(t"{x=}", t"{x=!s}", t"{x=:>8}")
print(t"{x!a}".interpolations[0].conversion)


def f(n):
    print("eval", n)
    return n


print(t"{f(1)}{f(2):{f(3)}}{f(4)!r}".values)
y = 1
print(t"{y}{(y := 2)}{y}".values)
print(rt"\n{y}".strings)
print(t"""a
{y}
b""".strings)

a = t"a{1}" + t"b{2}"
print(a)
for bad in ("s", 1, None):
    try:
        t"x" + bad
    except TypeError as e:
        print("TypeError", e)
try:
    "s" + t"x"
except TypeError as e:
    print("TypeError", e)


class R:
    def __radd__(self, o):
        return "radd " + type(o).__name__


print(t"a" + R())
s = t"a{1}"
s += t"{2}b"
print(s)
try:
    t"x" * 2
except TypeError as e:
    print("TypeError", e)
try:
    len(t"x")
except TypeError as e:
    print("TypeError", e)
try:
    t"x"[0]
except TypeError as e:
    print("TypeError", e)

print(Template("a", Interpolation(1, "x"), "b", "c"))
print(Template())
print(Template(Interpolation(1), Interpolation(2)))
try:
    Template(1)
except TypeError as e:
    print("TypeError", e)
try:
    Template("a", x=1)
except TypeError as e:
    print("TypeError", e)
print(Template("a", "b", Interpolation(0), Interpolation(1), "c"))
print(Interpolation(5))
print(Interpolation(5, "e", "r", "x"))
print(Interpolation(value=5, expression="e", conversion=None, format_spec="s"))
for args, kw in (((), {}), ((1, 2), {}), ((1, "e", "q"), {}), ((1, "e", 7), {}),
                 ((1, "e", None, 3), {}), ((1, "e", None, "", 9), {}), ((1,), {"z": 2}),
                 ((1, "e", "rr"), {})):
    try:
        print(Interpolation(*args, **kw))
    except (TypeError, ValueError) as e:
        print(type(e).__name__, e)
print(Interpolation.__match_args__)
match t"{name!r:>3}".interpolations[0]:
    case Interpolation(v, e, c, s):
        print("matched", v, e, c, s)
for attr in ("strings", "values"):
    try:
        setattr(t, attr, ())
    except AttributeError as e:
        print("AttributeError", e)
try:
    t.interpolations[0].value = 1
except AttributeError as e:
    print("AttributeError", e)
try:
    class X(Template):
        pass
except TypeError as e:
    print("TypeError", e)
try:
    class Y(Interpolation):
        pass
except TypeError as e:
    print("TypeError", e)
print(Template[int], Interpolation[str])
print(t"{1}".__reduce__()[1], Interpolation(1, "x").__reduce__())
print(t"{1}" == t"{1}", Interpolation(1) == Interpolation(1))
print(isinstance(t, Template), str(t"{1}") == repr(t"{1}"), format(t"a"))
print(type(iter(t)).__name__, type(iter(t)).__module__, iter(iter(t)) is not None)
for c in (None, "r", "s", "a"):
    print(convert("é", c))
try:
    convert(1, "x")
except ValueError as e:
    print("ValueError", e)


def gen():
    r = t"{(yield 1)}"
    print(r.values)


g = gen()
next(g)
try:
    g.send("sent")
except StopIteration:
    pass
lam = lambda: t"{name}"
print(lam().values)
print([t"{i}".values for i in range(3)])
