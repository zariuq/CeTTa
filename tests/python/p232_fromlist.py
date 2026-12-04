import sys
sys.path.insert(0, __file__.rpartition("/")[0] + "/_modules")
try:
    from flpkg import broken
except ModuleNotFoundError as e:
    print("ModuleNotFoundError", e, e.name)
try:
    from flpkg import nothere
except ImportError as e:
    print(type(e).__name__, str(e).split(" (")[0], e.name)
try:
    __import__("flpkg", fromlist=[1])
except TypeError as e:
    print("TypeError", e)
print(__import__("flpkg", fromlist=["x"]).x, "flpkg.broken" in sys.modules)
import flpkg
flpkg.__all__ = ["x", 2]
try:
    exec("from flpkg import *", {})
except TypeError as e:
    print("TypeError", e)
