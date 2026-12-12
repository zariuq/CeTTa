from . import common
from .sub import leaf4 as _leaf
VALUE = 14 + common.BASE + _leaf.X
def f(x):
    return x + VALUE
