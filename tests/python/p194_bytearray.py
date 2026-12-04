# bytearray: errors, aliasing, iteration while growing, subclasses, buffers
def t(f):
    try:
        print(f())
    except Exception as e:
        print(type(e).__name__, e)

ba = bytearray(b"ab")
for f in (lambda: ba.append("x"), lambda: ba.append(300), lambda: bytearray().pop(), lambda: ba.pop(9),
          lambda: ba.remove(122), lambda: ba.extend("s"), lambda: ba.extend(5), lambda: ba["x"], lambda: ba[9],
          lambda: ba.__setitem__(0, 300), lambda: ba.__setitem__(slice(0, 1), 5), lambda: ba + "s", lambda: hash(ba),
          lambda: ba.index(b"z"), lambda: bytearray(encoding="x"), lambda: bytearray(errors="x"), lambda: bytearray("x"),
          lambda: bytearray(5, "x"), lambda: bytearray(1.5), lambda: bytearray(-1), lambda: bytearray([1, 300]),
          lambda: bytearray(["a"]), lambda: bytearray.__new__(int), lambda: bytearray(b"ab").pop("x"),
          lambda: bytearray(b"ab").insert(0, "x"), lambda: bytearray(b"a")[::0], lambda: ba.__setitem__(99, 300),
          lambda: ba * "x", lambda: {ba: 1}):
    t(f)
print(b"x" + bytearray(b"y"), type(b"x" + bytearray(b"y")).__name__, bytearray(b"y") + b"x", bytearray(b"ab") == b"ab",
      b"ab" == bytearray(b"ab"), bytearray(b"a") < b"b", b"a" < bytearray(b"b"), bytearray(b"ab") == "ab")
c = bytearray(b"hello")
c[1:3] = b"EY"
c[0] = 72
del c[-1]
print(c, c.copy(), c.count(b"l"), list(iter(bytearray(b"ab"))), type(iter(bytearray())).__name__, type(iter(b"")).__name__)
b = bytearray(b"abcd")
b[::2] = b""
print(b)
b = bytearray(b"abcd")
b[1:3] = []
print(b, bytearray(b"ab").__reduce__(), bytearray(b"ab").__reduce_ex__(4))
b = bytearray(b"abcdef")
b[::2] = b"XYZ"
b[5:1] = b"--"
print(b)
t(lambda: b.__setitem__(slice(None, None, 2), b"Q"))
b[:] = b
b[2:4] = b
print(b, len(b))
g = bytearray(b"ab")
seen = []
for x in g:
    seen.append(x)
    if x == 97:
        g.append(99)
print(seen, g)
class B(bytearray):
    pass
x = B(b"q")
print(repr(x), B(b"ab").upper(), type(B(b"ab").upper()).__name__, x.__reduce__(), isinstance(x, bytearray))
x.y = 1
print(x.__reduce__())
print(bytearray(b"a b  c").split(), bytearray(b"a,b").partition(b","), bytearray(b",").join([b"x", bytearray(b"y")]))
print(bytearray(b"%s-%d") % (b"x", 3), bytearray.fromhex("41 42"), B.fromhex("43"), type(B.fromhex("43")).__name__)
print(bytearray(b"abc").find(98), 98 in bytearray(b"abc"), b"bc" in bytearray(b"abc"), bytearray(b"bc") in b"abc")
ba3 = bytearray(b"xy")
ba3 += bytearray(b"z")
ba3 *= 2
print(ba3, bytearray(b"ab") * 0, 2 * bytearray(b"ab"), bytearray(3), bytearray(range(3)), bytearray("hé", "utf-8"))
print(bytes(bytearray(b"\x00\xff")), bytearray(b"\xff").decode("latin-1"), bytearray(b"AbC").swapcase(), bytearray(b"  x ").strip())
print(sorted(bytearray(b"cab")), sum(bytearray(b"\x01\x02")), max(bytearray(b"az")), str(bytearray(b"'")), bytearray(b'"\''))
