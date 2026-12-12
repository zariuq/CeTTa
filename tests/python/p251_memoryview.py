# memoryview over bytes and bytearray: slicing, live mutation, release,
# context management, buffer consumers, and error paths.
import re

b = b"abcdef"
m = memoryview(b)
print(len(m), m.nbytes, m.itemsize, m.ndim, m.shape, m.strides, m.suboffsets)
print(m.format, m.readonly, m.c_contiguous, m.f_contiguous, m.contiguous, m.obj is b)
print(m[0], m[-1], m[1:5].tobytes(), m[::2].tobytes(), m[::-1].tobytes(), m[4:1:-1].tobytes())
print(m[1:4].tolist(), m[1:4].hex(), m[1:4].hex(":"))
print(list(m[1:4]), bytes(m[2:5]), bytearray(m[2:5]))
print(b"X" + m[1:3], m[1:3] == b"bc", m[1:3] == bytearray(b"bc"), m[1:3] == memoryview(b"bc"))
print(m[1:3] != b"bc", m[1:3] == "bc", m[1:3] in b"zbcq")
print(hash(m) == hash(b), hash(m[1:4]) == hash(b"bcd"))
print(re.search(b"c.e", m).span(), re.findall(b"[bdf]", m))

ba = bytearray(b"01234567")
w = memoryview(ba)
print(w.readonly, w.c_contiguous, w.obj is ba)
w[1] = ord("X")
w[3:6] = b"ABC"
print(bytes(ba), w.tobytes())
sub = w[2:7:2]
print(sub.strides, sub.c_contiguous, sub.tobytes())
sub[0] = ord("Z")
sub[1:3] = b"PQ"
print(bytes(ba), sub.tobytes())
ro = w.toreadonly()
print(ro.readonly, ro == w, hash(m.toreadonly()) == hash(b))
try:
    hash(ro)
except TypeError as e:
    print("RO_HASH:", e)
try:
    ro[0] = 65
except TypeError as e:
    print("RO:", e)
try:
    hash(w)
except ValueError as e:
    print("HASH:", e)

with memoryview(ba) as cm:
    cm[0] = ord("!")
    print("IN_WITH:", cm[0], bytes(ba[:2]))
try:
    _ = cm[0]
except ValueError as e:
    print("AFTER_WITH:", e)
print("REL_EQ:", cm == cm, cm == b"x", cm != b"x")
cm.release()

w.release()
for fn in (
    lambda: len(w),
    lambda: w.tobytes(),
    lambda: w.tolist(),
    lambda: w.readonly,
    lambda: memoryview("text"),
    lambda: m[99],
    lambda: memoryview(ba)[1:3].__setitem__(slice(None), b"123"),
):
    try:
        fn()
    except Exception as e:
        print(type(e).__name__, e)
