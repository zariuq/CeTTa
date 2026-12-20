from . import common
from .sub import leaf5 as _leaf
VALUE = 15 + common.BASE + _leaf.X
def f(x):
    return x + VALUE
