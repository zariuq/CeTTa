class A:
    pass


a = A()
t = (1, 2, 3, 2, a)
l = [1, 2, 3, 2, a]
for f in (lambda: t.index(2), lambda: t.index(2, 2), lambda: t.index(2, -2), lambda: t.index(2, 0, 1), lambda: t.index(9), lambda: t.count(2), lambda: l.index(2, 2), lambda: l.index(2, 0, 1), lambda: l.index(9), lambda: t.index(2, "x"), lambda: t.index(), lambda: t.count(), lambda: l.index(2, None), lambda: t.index(a), lambda: l.count(a), lambda: tuple.index(t, 3), lambda: t.index(2, -100, 100)):
    try:
        print(f())
    except (ValueError, TypeError) as e:
        print(type(e).__name__, e)
print(t.index, type(t.count).__name__)
