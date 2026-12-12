import sys
sys.path.insert(0, __file__.rpartition("/")[0] + "/_modules")
lazy import lzmod
lazy from lzmod import X
lazy import lzpkg.sub
lazy import lzbroken
mine = ("lzmod", "lzmod.X", "lzpkg", "lzpkg.sub", "lzbroken")
print("declared", "lzmod" in sys.modules, sorted(n for n in sys.lazy_modules if n in mine))
g = globals()
print(type(g["lzmod"]).__name__, repr(g["lzmod"]), repr(g["X"]), repr(g["lzpkg"]))
print(X)
print("lzmod" in sys.modules, type(g["lzmod"]).__name__, repr(g["X"]))
print(lzmod.X, type(g["lzmod"]).__name__)
print(lzpkg.sub.Y)
try:
    g["lzbroken"].nope
except AttributeError as e:
    print("AttributeError", e)
try:
    lzbroken
except ValueError as e:
    print("ValueError", e, "| cause:", type(e.__cause__).__name__, e.__cause__)
print(type(g["lzbroken"]).__name__, sys.get_lazy_imports(), sys.get_lazy_imports_filter())
print(g["lzbroken"].resolve.__name__)


def f():
    ns = {}
    try:
        exec("lazy import json", {}, ns)
    except SyntaxError as e:
        print("SyntaxError", e)


f()
for src in ("def h():\n    lazy import json\n", "lazy from json import *\n", "class C:\n    lazy import json\n"):
    try:
        compile(src, "<lz>", "exec")
    except SyntaxError as e:
        print("SyntaxError", e.msg, e.lineno)
