# slice objects: construction, attributes, indices, repr, comparison, hashing
s = slice(1, 5, 2)
print(s, s.start, s.stop, s.step, slice(3), slice(None, "a"), repr(slice(1, 2)))
print(s.indices(10), slice(None).indices(3), slice(-100, 100, -3).indices(7), slice(None, None, -1).indices(4))
print(slice(1, 2) == slice(1, 2), slice(1, 2) == slice(1, 2, None), slice(1, 2) < slice(1, 3), hash(slice(1, 2)) == hash(slice(1, 2)))
print({slice(1, 2): "x"}[slice(1, 2)], type(s).__name__, s.__reduce__())
for f in (lambda: slice(), lambda: slice(1, 2, 3, 4), lambda: slice(1, stop=2), lambda: s.indices(-1),
          lambda: s.indices("x"), lambda: slice(1, 2, 0).indices(5), lambda: slice("a", 2).indices(5),
          lambda: setattr(s, "start", 3), lambda: [1, 2][::0], lambda: [1, 2]["a":], lambda: (1, 2)[slice(None, None, 0)]):
    try:
        print(f())
    except Exception as e:
        print(type(e).__name__, e)

class I:
    def __index__(self):
        return 2

# sequences sliced through __index__ bounds, ranges, extended slices
print([0, 1, 2, 3, 4][I():], (0, 1, 2, 3)[:I()], "abcdef"[I()::I()], b"abcdef"[::-2], range(10)[I():8:2])
print(range(10)[::-1], range(10)[3:], range(1, 20, 3)[1:4], range(10)[-100:100], range(5)[::-2], list(range(10)[::-1]))
print([0, 1, 2, 3, 4, 5][slice(-2, None, -2)], "hello"[10:], "hello"[-10:2], [1, 2, 3][1:-1])

# list slice assignment and deletion
l = [1, 2, 3, 4, 5]
l[1:3] = [9]
print(l)
l[::2] = [7, 7]
print(l)
l[1:1] = (5, 6)
print(l)
l[4:2] = "ab"
print(l)
l[::-1] = l
print(l)
l[len(l):] = range(2)
print(l)
del l[::2]
print(l)
del l[-1:0:-2]
print(l)
del l[I()]
print(l)
del l[:]
print(l)
m = [0, 1, 2, 3]
m[1:3] = m
print(m)
for f in (lambda: m.__setitem__(slice(None, None, 2), [1]), lambda: m.__setitem__(slice(0, 1), 5),
          lambda: m.__setitem__("x", 1), lambda: m.__setitem__(99, 1), lambda: m.__delitem__(99),
          lambda: m.__delitem__("x"), lambda: m.__setitem__(slice(None, None, 0), [])):
    try:
        f()
        print(m)
    except Exception as e:
        print(type(e).__name__, e)
