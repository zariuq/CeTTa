from . import common
from .sub import leaf1 as _leaf
VALUE = 21 + common.BASE + _leaf.X
def f(x):
    return x + VALUE
