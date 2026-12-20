import sys
sys.path.insert(0, __file__.rpartition("/")[0] + "/_modules")
import helper
import helper as h2
print(helper.VALUE, helper.twice(5), h2 is helper, helper.__name__, helper.__doc__)
from helper import twice, VALUE as V
print(twice(V))
from helper import *
print(sorted(k for k in globals() if not k.startswith("__")))
import pkg.sub
print(pkg.sub.NAME, pkg.hv(), pkg.util.helper_value(), pkg.sub.helper_value is pkg.util.helper_value)
import pkg.sub as ps
print(ps.NAME, "pkg" in sys.modules, "pkg.sub" in sys.modules, type(helper).__name__)
print(repr(sys.modules["helper"])[:18], __name__, sys.modules["__main__"].__name__)
try:
    import nosuchmodule
except ModuleNotFoundError as e:
    print(type(e).__name__, e)
try:
    from helper import missing
except ImportError as e:
    print(type(e).__name__, str(e).split(" (")[0])
try:
    import helper.x
except ModuleNotFoundError as e:
    print(e)
try:
    helper.nothing
except AttributeError as e:
    print(e)
print(sys.version_info[:2] >= (3, 8), sys.maxsize, sys.platform)
try:
    sys.exit(3)
except SystemExit as e:
    print("exit", e.code)
