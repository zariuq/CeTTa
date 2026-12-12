import sys
sys.path.insert(0, __file__.rpartition("/")[0] + "/_modules")
__lazy_modules__ = ["lzmod2"]
import lzmod2
print("after", "lzmod2" in sys.modules, type(globals()["lzmod2"]).__name__)
print(lzmod2.V)
seen = []


def flt(importer, name, fromlist):
    seen.append((importer, name, fromlist))
    return name != "lzeager"


sys.set_lazy_imports_filter(flt)
lazy import lzeager
print("lzeager" in sys.modules, type(globals()["lzeager"]).__name__)
print(seen)
sys.set_lazy_imports("all")
import lzall
print(type(globals()["lzall"]).__name__, sys.get_lazy_imports())


def g():
    import lzfunc
    return type(lzfunc).__name__


print(g())
try:
    import lztry
    print("try", type(globals()["lztry"]).__name__)
except ImportError:
    pass
sys.set_lazy_imports("normal")
sys.set_lazy_imports_filter(None)
print(sys.get_lazy_imports_filter(), seen[-1])
x = __lazy_import__("lzmod3")
print(repr(globals()["x"]), "lzmod3" in sys.modules)
print(globals()["x"].resolve().W, "lzmod3" in sys.modules, type(globals()["x"]).__name__)
print(x.W, type(globals()["x"]).__name__)
for bad in (1, "x"):
    try:
        sys.set_lazy_imports(bad)
    except (TypeError, ValueError) as e:
        print(type(e).__name__, e)
try:
    sys.set_lazy_imports_filter(5)
except ValueError as e:
    print("ValueError", e)
print(lzall.A)
