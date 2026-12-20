# Calls of closures take the direct path: the call's cells made (a captured
# local, a captured parameter), the closure's cells in the free names' slots.

def counter(start):
    n = start
    def inc(step=1):
        nonlocal n
        n += step
        return n
    def get():
        return n
    return inc, get

inc, get = counter(10)
for i in range(5):
    inc()
inc(100)
print(get(), [inc(k) for k in range(3)])

def captured_param(p, q=2):
    def h(x):
        return p * x + q
    p += 1
    return [h(i) for i in range(4)]
print(captured_param(3), captured_param(1, q=5))

def nested(a):
    def mid(b):
        def inner(c):
            return a + b + c
        return [inner(c) for c in range(3)]
    return [mid(b) for b in range(2)]
print(nested(100))

def unbound_free():
    def h():
        return late
    out = []
    try:
        h()
    except NameError as e:
        out.append(str(e))
    late = "now"
    out.append(h())
    return out
print(unbound_free())

def unbound_cell():
    def h():
        return v
    try:
        print(v)
    except UnboundLocalError as e:
        print("UnboundLocalError", e)
    v = 1
    return h()
print(unbound_cell())

def fib_closure(n):
    memo = {}
    def fib(k):
        if k < 2:
            return k
        if k not in memo:
            memo[k] = fib(k - 1) + fib(k - 2)
        return memo[k]
    return fib(n)
print(fib_closure(60))

def makers():
    fs = [lambda x, i=i: x + i for i in range(3)]
    gs = []
    for i in range(3):
        def g(x):
            return x * i
        gs.append(g)
    return [f(10) for f in fs], [g(10) for g in gs]
print(makers())

class C:
    def method(self):
        def helper(x):
            return self.k + x
        return [helper(i) for i in range(3)]
    def __init__(self):
        self.k = 7
print(C().method())

def cls_cell():
    class K:
        def m(self):
            return __class__.__name__
    return [K().m() for _ in range(2)]
print(cls_cell())

def closure_info():
    x = 1
    def f():
        return x
    return f.__code__.co_freevars, len(f.__closure__), f.__closure__[0].cell_contents
print(closure_info())

def raises_inside():
    tag = "inner"
    def boom(n):
        if n == 2:
            raise ValueError(tag + str(n))
        return n
    out = []
    for i in range(4):
        try:
            out.append(boom(i))
        except ValueError as e:
            out.append(repr(e))
    return out
print(raises_inside())

# a closure called from a generator (the machine) and from exec'd code
def gen(k):
    base = k
    def add(x):
        return base + x
    for i in range(3):
        yield add(i)
print(list(gen(5)))
g = {}
exec("""
def mk(a):
    def f(b):
        return a * b
    return f
r = [mk(3)(i) for i in range(4)]
""", g)
print(g["r"])
