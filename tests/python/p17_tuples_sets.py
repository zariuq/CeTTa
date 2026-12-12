t = (1, 2, 3)
print(t, t[0], t[-1], t[1:], len(t), (1,) + (2,), (0,) * 2, () == ())
s = {3, 1, 2, 1}
s.add(4)
print(sorted(s), len(s), set(), set([1, 1, 2]) == {1, 2}, {1, True} == {1}, 4 in s if False else "skip")
a, b = 1, 2
