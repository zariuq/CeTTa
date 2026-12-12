# functools, CPython's own module: reduce, partial, wraps, lru_cache, cache,
# cached_property, total_ordering, cmp_to_key, singledispatch,
# partialmethod.
import functools
from functools import reduce, partial, wraps, lru_cache, cache, cached_property, total_ordering, cmp_to_key


print(reduce(lambda a, b: a * b, range(1, 6)), reduce(lambda a, b: a + b, [], 7))
p = partial(int, base=2)
print(p("101"), p.func, p.args, p.keywords, repr(partial(max, 1))[:20])


def deco(f):
    @wraps(f)
    def inner(*a, **k):
        "inner"
        return f(*a, **k) + 1
    return inner


@deco
def add(a, b):
    "add two numbers"
    return a + b


print(add(1, 2), add.__name__, add.__doc__, add.__wrapped__(1, 2))


@lru_cache(maxsize=2)
def sq(n):
    print("computing", n)
    return n * n


print(sq(2), sq(2), sq(3), sq(4), sq(2))
print(sq.cache_info())
sq.cache_clear()
print(sq.cache_info())


@cache
def fib(n):
    return n if n < 2 else fib(n - 1) + fib(n - 2)


print(fib(60))


class C:
    def __init__(self):
        self.calls = 0

    @cached_property
    def value(self):
        self.calls += 1
        return 42


c = C()
print(c.value, c.value, c.calls)


@total_ordering
class V:
    def __init__(self, n):
        self.n = n

    def __eq__(self, o):
        return self.n == o.n

    def __lt__(self, o):
        return self.n < o.n


print(V(1) <= V(2), V(3) > V(2), V(2) >= V(2))
print(sorted([3, 1, 2], key=cmp_to_key(lambda a, b: b - a)))


@functools.singledispatch
def kind(x):
    return "object"


@kind.register(int)
def _(x):
    return "int"


@kind.register(list)
def _(x):
    return "list"


print(kind(1), kind([]), kind("s"), kind(True))


class Cell:
    def set(self, v, scale):
        self.v = v * scale
    double = functools.partialmethod(set, scale=2)


cell = Cell()
cell.double(5)
print(cell.v)
print(functools.WRAPPER_ASSIGNMENTS)
