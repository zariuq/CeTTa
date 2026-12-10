from . import common
from .sub import leaf3 as _leaf
VALUE = 23 + common.BASE + _leaf.X
def f(x):
    return x + VALUE
