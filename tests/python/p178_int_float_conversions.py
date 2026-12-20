for a in [("ff", 16), ("0x1f", 0), (" 12 ",), ("1_000",), ("0b_101", 0), ("-0o17", 8), ("010", 0), ("00", 0),
          ("1__0",), ("_1",), ("1_",), ("zz", 36), ("12", 1), ("12", 37), (5, 2), ("", 10), ("+ 5",), ("0x", 16),
          ("9" * 30,), (" -42\n",), (3.9,), (-3.9,), (True,), ("12", True)]:
    try: print(a, int(*a))
    except (ValueError, TypeError) as e: print(a, type(e).__name__, e)
print(int("12", base=8), int(x := "7"), int())
class N:
    def __int__(self): return 7
    def __float__(self): return 2.5
    def __index__(self): return 3
class J:
    def __index__(self): return 4
class T:
    def __trunc__(self): return 9
class BadInt:
    def __int__(self): return "x"
class S(str): pass
one_float = 1.0
class I(int): pass
class F(float): pass
print(int(N()), float(N()), [1, 2, 3, 4][N()], int(J()), float(J()), list(range(J())), int(S("12")), float(S("1.5")))
print(int(I(5)), type(int(I(5))).__name__, float(I(5)), int(F(2.7)), float(F(2.5)), type(float(F(2.5))).__name__)
for f in (lambda: int(BadInt()), lambda: int(object()), lambda: float(object()), lambda: [1][one_float], lambda: range(1.5), lambda: int(S("x1"))):
    try: print(f())
    except (ValueError, TypeError) as e: print(type(e).__name__, e)
