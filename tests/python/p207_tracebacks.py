import sys
def inner(x):
    return 10 / x
def middle(x):
    y = inner(x) + 1
    return y
def outer():
    return middle(0)
try:
    outer()
except ZeroDivisionError as e:
    tb = e.__traceback__
    while tb is not None:
        print(tb.tb_frame.f_code.co_name, tb.tb_lineno, type(tb).__name__)
        tb = tb.tb_next
    print(e.with_traceback(None) is e, e.__traceback__)
def caller():
    return sys._getframe(1).f_code.co_name, sys._getframe().f_back.f_lineno
print(caller())
def f(a, b=1, *c, d, **e):
    x = 1
    def g(): return x
    return g
print(f.__code__.co_name, f.__code__.co_varnames, f.__code__.co_cellvars, f.__code__.co_argcount,
      f.__code__.co_kwonlyargcount, f.__code__.co_nlocals, f.__code__.co_firstlineno, f.__code__ is f.__code__)
g = f(1, d=2)
print(g.__code__.co_freevars, g.__code__.co_qualname)
print(sys.exc_info())
try:
    {}["k"]
except KeyError:
    t, v, tb = sys.exc_info()
    print(t.__name__, repr(v), tb.tb_lineno, tb.tb_frame.f_code.co_name)
try:
    sys._getframe(1000)
except ValueError as e:
    print(e)
def rec(n):
    return rec(n + 1) if n < 20 else 1 / 0
rec(0)
