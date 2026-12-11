from . import common
from .sub import leaf7 as _leaf
VALUE = 27 + common.BASE + _leaf.X
def f(x):
    return x + VALUE
