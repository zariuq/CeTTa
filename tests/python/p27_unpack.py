a, b = 1, 2
a, b = b, a
print(a, b)
(c, d), e = (3, 4), 5
[f, g] = "xy"
x = y = 7
print(c, d, e, f, g, x, y)
for k, v in {"one": 1, "two": 2}.items():
    print(k, v)
for i, (p, q) in enumerate([(1, 2), (3, 4)]):
    print(i, p + q)
xs = [0, 0]
xs[0], xs[1] = "a", "b"
print(xs)
