# Exec'd and eval'd text is tiered by its text (lowered once its calls pay
# for its compile, and from then on read back from the cache): the same text
# exec'd again, other globals, compile() kept as a code object, a traceback
# through exec'd code, and a text whose function is called often enough to be
# lowered during the run.
import sys

src = """
def f(a, b=2):
    return a * b + base
class K:
    def m(self, x):
        return f(x) + 1
r = [f(i) for i in range(3)] + [K().m(4)]
"""
for base in (1, 10):
    g = {"base": base}
    exec(src, g)
    print(g["r"], sorted(k for k in g if not k.startswith("__")))

co = compile(src, "<kept>", "exec")
for base in (5, 6):
    g = {"base": base}
    exec(co, g)
    print(g["r"], co.co_filename)

print(eval("[x * 2 for x in range(n)]", {"n": 4}))
print(eval(compile("n + 1", "<e>", "eval"), {"n": 41}))

# a traceback through exec'd code keeps its file and lines
bad = """
def g(x):
    if x > 1:
        raise ValueError("too big: %d" % x)
    return x
out = [g(i) for i in range(3)]
"""
try:
    exec(bad, {})
except ValueError as e:
    tb = e.__traceback__
    lines = []
    while tb is not None:
        lines.append((tb.tb_frame.f_code.co_filename, tb.tb_lineno, tb.tb_frame.f_code.co_name))
        tb = tb.tb_next
    print(e, lines[1:])

# locals as a mapping other than a dict
class NS(dict):
    def __missing__(self, k):
        return "missing:" + k
ns = NS()
exec("x = 1\ny = x + 1\nz = undefined_name", {}, ns)
print(sorted(ns.items()))

# a hot exec'd function: its calls pay for its text's compile during the run
hot = """
def step(i, acc):
    if i % 3 == 0:
        return acc + i
    return acc - 1
def run(n):
    acc = 0
    for i in range(n):
        acc = step(i, acc)
    return acc
"""
g = {}
exec(hot, g)
print(g["run"](30000))
exec(hot, g)
print(g["run"](300), g["step"](3, 4))

# a text with a warning is compiled each time (its warning shown each time)
import warnings
with warnings.catch_warnings(record=True) as w:
    warnings.simplefilter("always")
    for _ in range(2):
        exec("x = 1 is 1", {})
    print([str(m.message) for m in w])
