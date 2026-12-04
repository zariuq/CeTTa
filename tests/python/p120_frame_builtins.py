x = 1
print(globals() is locals(), "x" in globals(), globals()["x"])
def f(a, b=2):
    c = a + b
    return locals()
print(f(1))
def g():
    v = 5
    def h():
        return v
    return locals(), h()
r = g()
print(sorted(r[0]), r[1])
class K:
    y = 3
    print(sorted(locals()))
print(vars(K)["y"])
class Obj:
    def __init__(self):
        self.p = 1
print(vars(Obj()))
try:
    vars(5)
except TypeError as e:
    print(e)
try:
    globals(1)
except TypeError as e:
    print(e)
try:
    vars(1, 2)
except TypeError as e:
    print(e)
try:
    locals(a=1)
except TypeError as e:
    print(e)
gl = globals
print(gl() is globals(), vars() is globals())
def snapshot():
    a = 1
    d = locals()
    a = 2
    return d, locals()
print(snapshot())
