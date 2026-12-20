xs = [1, 2, 3, 4]
print([x * 2 for x in xs])
print([x for x in xs if x % 2 if x > 1])
print(sorted({x % 3 for x in xs}))
print({x: x * x for x in xs})
print([(a, b) for a in range(3) for b in range(a)])
print([[c for c in row] for row in [[1, 2], [3]]])
x = 10
print([x for x in range(3)], x)
def f(n):
    y = 100
    r = [y + i for i in range(n)]
    fs = [lambda: i for i in range(3)]
    gs = [lambda i=i: i for i in range(3)]
    return r, [g() for g in fs], [g() for g in gs]
print(f(3))
g = "global"
class A:
    g = "class"
    y = [g for _ in range(2)]
    z = [w for w in range(2)]
print(A.y, A.z, hasattr(A, "w"))
def outer():
    v = "f-local"
    class B:
        v = "class"
        u = [v for _ in range(1)]
    return B.u
print(outer())
print([(lambda: k)() for k in "ab"])
try:
    [1 for _ in 5]
except TypeError as e:
    print(e)
print({k: v for k, v in [("a", 1), ("b", 2)]})
print([y := i * 2 for i in range(3)], y)
