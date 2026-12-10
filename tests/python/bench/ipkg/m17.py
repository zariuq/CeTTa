from . import common
from .sub import leaf7 as _leaf
VALUE = 17 + common.BASE + _leaf.X
def f(x):
    return x + VALUE
