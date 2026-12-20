# extended unpacking (PEP 3132): UNPACK_EX in assignments, for loops and nested targets
a, *b = [1, 2, 3]
*c, d = "xyz"
e, *f, g = range(6)
[h, *i] = (9,)
print(a, b, c, d, e, f, g, h, i)
for x, *rest in [(1, 2, 3), (4,), "ab"]:
    print(x, rest)
(p, *q), r = [1, 2, 3], 4
print(p, q, r)
first, *middle, last = iter([10, 20, 30, 40])
print(first, middle, last)
for bad in ([1], "", 5):
    try:
        u, *v, w = bad
    except (ValueError, TypeError) as exc:
        print(type(exc).__name__, exc)
t, *s = {"k": 1, "j": 2}
print(t, s)
y, *z = (1,)
print(y, z)
m, *n, o = [1]
