def f(x):
    return 10 // x
try:
    f(0)
except ZeroDivisionError as e:
    print("caught", e, repr(e), type(e).__name__, e.args)
try:
    [][1]
except (KeyError, IndexError) as e:
    print("lookup", e)
try:
    {}["k"]
except LookupError as e:
    print("key", e, repr(e))
try:
    raise ValueError("bad", 2)
except ValueError as e:
    print(e, e.args)
try:
    raise TypeError
except TypeError as e:
    print(repr(e), str(e) == "")
try:
    try:
        1 // 0
    except ZeroDivisionError:
        raise KeyError("x")
except KeyError as e:
    print(repr(e.__context__), e.__cause__, e.__suppress_context__)
try:
    raise ValueError("v") from KeyError("k")
except ValueError as e:
    print(repr(e.__cause__), e.__suppress_context__)
def g():
    try:
        return "try"
    finally:
        print("finally runs")
print(g())
def h():
    for i in range(3):
        try:
            if i == 1:
                continue
            if i == 2:
                break
        finally:
            print("fin", i)
    return i
print(h())
try:
    pass
except Exception:
    print("no")
else:
    print("else runs")
finally:
    print("finally too")
x = 1
try:
    del x
    print(x)
except NameError as e:
    print("deleted:", e)
try:
    assert 1 == 2, "math"
except AssertionError as e:
    print("assert", e)
e = "outer"
try:
    raise ValueError
except ValueError as e:
    pass
try:
    print(e)
except NameError as err:
    print("e unbound:", err)
def bare():
    try:
        raise RuntimeError("inner")
    except RuntimeError:
        raise
try:
    bare()
except RuntimeError as r:
    print("reraised", r)
try:
    raise StopIteration(5)
except StopIteration as s:
    print(s.value)
lst = [1, 2, 3, 4, 5]
del lst[1], lst[1:3]
print(lst)
d = {"a": 1, "b": 2}
del d["a"]
print(d)
try:
    del d["zz"]
except KeyError as k:
    print("no key", k)
def finally_overrides():
    try:
        raise ValueError("lost")
    finally:
        return "finally wins"
print(finally_overrides())
