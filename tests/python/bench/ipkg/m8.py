from . import common
from .sub import leaf8 as _leaf
VALUE = 8 + common.BASE + _leaf.X
def f(x):
    return x + VALUE
