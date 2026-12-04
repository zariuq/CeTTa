def f(*a, **k):
    return (a, k)
def g(a, b=2, *rest, c, d=4, **kw):
    return (a, b, rest, c, d, kw)
print(f(1, *[2, 3], 4, *(5,)))
print(f(*"ab", x=1, **{"y": 2}, z=3))
print(g(1, c=3))
print(g(1, 2, 3, 4, c=5, e=6))
print([*range(3), 9, *[7]], (*"xy",), {*[1, 1, 2]})
print({**{"a": 1}, "b": 2, **{"a": 3}})
args = (10, 20)
print(g(*args, c=0))
print(*[1, 2], sep="-")
print(f(*range(2), *{}, **{}))
