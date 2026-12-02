# complex arithmetic as CPython does it
a, b = 3 + 4j, 1 - 2j
print(a + b, a - b, a * b, a / b, -a, +a)
print(a + 1, 1 + a, a - 1.5, 2.5 - a, a * 2, 2 * a, a / 2, 2 / a, True + a)
print(a ** 2, a ** 0, a ** -1, a ** 0.5, (1j) ** 2, (1j) ** 3, 2 ** (1j), (-1) ** 0.5)
print(a ** b, (0j) ** 0, (0j) ** 2, (1 + 1j) ** 10, (2 + 0j) ** 0.5)
print(1j * 1j, (1 + 2j) * (3 - 4j), (1e300 + 1e300j) * 2, complex(1, 2) / complex(3, 4))
x = 1 + 1j
x += 2
x *= 1j
x -= 1j
x /= 2
print(x)
for op, args in (("truediv", (1j, 0)), ("truediv", (1, 0j)), ("pow", (0j, -1)), ("pow", (0j, 1j))):
    try:
        if op == "truediv":
            r = args[0] / args[1]
        else:
            r = args[0] ** args[1]
        print(r)
    except ZeroDivisionError as e:
        print("ZeroDivisionError:", e)
for expr in ("1j // 2", "1j % 2", "1j < 2j", "1j > 1", "divmod(1j, 1)", "1j & 1"):
    try:
        print(eval(expr))
    except TypeError as e:
        print("TypeError:", e)
print(sum([1j, 2, 3.5]), max(abs(1j), abs(3 + 4j)), round(abs(1 + 1j), 6))
print([z.real for z in (1j, 2 + 0j, -3 - 3j)], sorted([3 + 4j, 1j, 5], key=abs))
print((1 + 2j).real.is_integer(), (0.5j).imag.hex())
