from . import common
from .sub import leaf1 as _leaf
VALUE = 11 + common.BASE + _leaf.X
def f(x):
    return x + VALUE
