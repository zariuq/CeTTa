from . import common
from .sub import leaf9 as _leaf
VALUE = 29 + common.BASE + _leaf.X
def f(x):
    return x + VALUE
