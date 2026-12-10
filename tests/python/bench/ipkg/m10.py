from . import common
from .sub import leaf0 as _leaf
VALUE = 10 + common.BASE + _leaf.X
def f(x):
    return x + VALUE
