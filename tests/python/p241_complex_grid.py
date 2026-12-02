# Complex arithmetic over special and ordinary values, every result printed with its repr or its
# exception: run under CeTTa and CPython, the outputs compared line for line.
inf = float("inf")
nan = float("nan")
parts = [0.0, -0.0, 1.0, -1.0, 2.5, -3.75, 1e-310, 1e300, -1e300, inf, -inf, nan, 0.1, 7.0]
reals = [0, 1, -2, True, 3.5, -0.0, inf, nan, 10 ** 20]
zs = []
for a in parts:
    for b in (0.0, -0.0, 1.0, -2.5, inf, nan, 1e-300, 3.0):
        zs.append(complex(a, b))


def show(f):
    try:
        r = f()
        return repr(r)
    except Exception as e:
        return type(e).__name__ + ": " + str(e)


n = 0
for i in range(0, len(zs), 3):
    z = zs[i]
    for j in range(0, len(zs), 7):
        w = zs[j]
        print(i, j, show(lambda: z + w), show(lambda: z - w), show(lambda: z * w), show(lambda: z / w))
        n += 1
    for r in reals:
        print(i, "r", show(lambda: z + r), show(lambda: r - z), show(lambda: z * r), show(lambda: r / z),
              show(lambda: z / r), show(lambda: z == r), show(lambda: r == z))
    print(i, show(lambda: -z), show(lambda: +z), show(lambda: abs(z)), show(lambda: bool(z)), show(lambda: hash(z) if z == z else 0),
          show(lambda: z.conjugate()), show(lambda: str(z)))
for z in [1 + 1j, 2j, -1 - 0j, 0.5 - 0.25j, 1e10j, complex(3, 4), 0j, complex(-0.0, 1.0)]:
    for e in [0, 1, 2, 3, -1, -2, 10, 0.5, -0.5, 1j, 2 + 1j, -1.5j, 100, 101, 2.0, complex(0, 0), True]:
        print(show(lambda: z ** e), show(lambda: e ** z if not isinstance(e, bool) else 0))
for a in [-1, -2.5, -0.5, -8]:
    for b in [0.5, 1.5, 1 / 3, -0.5, 2.5]:
        print(a, b, show(lambda: a ** b))
print(show(lambda: (-1e300) ** 1.5), show(lambda: (1e200 + 1e200j) ** 2), show(lambda: (1 + 1j) ** complex(inf, 0)))
