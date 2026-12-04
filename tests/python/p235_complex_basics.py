# complex numbers: literals, repr and str, the parts, conversions
z = 2j
print(z, repr(z), type(z), type(z).__name__)
print(1 + 2j, 1 - 2j, -1 + 0j, 0j, -0j, (-0.0) + 0j, 3.5 + 1e-7j)
print(complex(1, 2), complex(), complex(2), complex(1.5), complex("1+2j"), complex(" -3.25j "))
print(complex("1e3-2.5e-2j"), complex("(4+5j)"), complex(True, False), complex(3j))
w = complex(3, -4)
print(w.real, w.imag, w.conjugate(), abs(w), abs(-2j), abs(complex(0, 0)))
print(str(1e20 + 1e-20j), repr(complex(1e16, 1)), complex(float("inf"), float("nan")))
print(complex(-float("inf"), 2), 1j * float("inf"))
print(bool(0j), bool(1j), bool(complex(0, -0.0)), bool(0.5 + 0j))
print(hash(1 + 0j) == hash(1), hash(2.5 + 0j) == hash(2.5), hash(1 + 2j), hash(-1 + 0j))
print(1 + 2j == complex(1, 2), 2 + 0j == 2, 2 + 0j == 2.0, 1j == 1, 1j != 1j, (1 + 1j) in [1 + 1j])
print(f"{1 + 2j}", f"{3j!r}", "%s" % (1 - 1j,), format(2 + 3j), str(5j))
print([complex(x, -x) for x in range(3)], {1j: "a", 1j + 0: "b"})
for bad in ("1+", "j1", "1 + 2j", "", "1+2jj"):
    try:
        complex(bad)
    except ValueError as e:
        print("ValueError:", e)
try:
    complex("1", 2)
except TypeError as e:
    print("TypeError:", e)
try:
    complex([1])
except TypeError as e:
    print("TypeError:", e)
for conv in (int, float):
    try:
        conv(1 + 2j)
    except TypeError as e:
        print("TypeError:", e)
print(isinstance(1j, complex), issubclass(complex, object), complex.__name__)
class C:
    def __complex__(self):
        return 7 - 1j
print(complex(C()), (2j).__complex__())
