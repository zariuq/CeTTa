from . import common
from .sub import leaf2 as _leaf
VALUE = 22 + common.BASE + _leaf.X
def f(x):
    return x + VALUE
