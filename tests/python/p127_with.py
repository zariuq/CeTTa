class CM:
    def __init__(self, name, suppress=False):
        self.name = name
        self.suppress = suppress
    def __enter__(self):
        print("enter", self.name)
        return self.name.upper()
    def __exit__(self, t, v, tb):
        print("exit", self.name, t.__name__ if t else None, v)
        return self.suppress
with CM("a") as x:
    print("body", x)
with CM("b", True):
    raise ValueError("boom")
print("after b")
try:
    with CM("c"):
        raise KeyError("k")
except KeyError as e:
    print("caught", repr(e))
def f():
    with CM("d"):
        return "ret"
print(f())
for i in range(3):
    with CM("loop" + str(i)):
        if i == 1:
            break
        continue
with CM("e") as a, CM("f") as b:
    print(a, b)
try:
    with 5:
        pass
except TypeError as e:
    print(e)
class NoExit:
    def __enter__(self):
        return 1
try:
    with NoExit():
        pass
except TypeError as e:
    print(e)
class BadExit:
    def __enter__(self):
        return self
    def __exit__(self, *a):
        raise RuntimeError("exit failed")
try:
    with BadExit():
        raise ValueError("inner")
except RuntimeError as e:
    print(repr(e), repr(e.__context__))
class Store:
    pass
st = Store()
with CM("h") as st.attr:
    pass
print(st.attr)
def g():
    with CM("gen"):
        yield 1
        yield 2
print(list(g()))
