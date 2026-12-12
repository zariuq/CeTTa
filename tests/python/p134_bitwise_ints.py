print(5 << 2, 20 >> 1, -5 >> 1, 5 | 1, 6 & 3, 6 ^ 3, ~5, ~-1, 1 << 100, (1 << 100) >> 98, -1 & 0xff)
print(True & True, True | False, True ^ True, True & 3, type(True & False).__name__, ~True, ~False)
x = 7
x <<= 2
x |= 1
x ^= 0b100
x &= 0xff
print(x, bin(x), hex(-255), oct(64))
for a, b, op in [(1.5, 1, "<<"), (1, 2.0, "&"), ("a", 1, "|"), (1, 2, "@"), (1, 1.0, "/")]:
    try:
        print(eval("a " + op + " b") if False else (a << b if op == "<<" else a & b if op == "&" else a | b if op == "|" else a @ b if op == "@" else a / b))
    except TypeError as e:
        print(e)
try:
    1 << -1
except ValueError as e:
    print(e)
try:
    ~1.5
except TypeError as e:
    print(e)
