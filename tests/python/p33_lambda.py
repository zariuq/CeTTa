sq = lambda x: x * x
print(sq(7))
print((lambda a, b=10: a - b)(3))
fs = []
for i in range(3):
    fs.append(lambda y, i=i: y * i)
print(fs[0](5), fs[1](5), fs[2](5))
late = []
for i in range(3):
    late.append(lambda: i)
print(late[0](), late[2]())
print((lambda *a, **k: (a, k))(1, 2, z=3))
compose = lambda f, g: lambda x: f(g(x))
print(compose(sq, lambda x: x + 1)(3))
