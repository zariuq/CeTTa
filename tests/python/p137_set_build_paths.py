# how a set is built decides the order it iterates in (PYTHONHASHSEED=0)
words = ["apple", "banana", "cherry", "date", "elderberry", "fig", "grape"]
print({"apple", "banana", "cherry", "date", "elderberry", "fig", "grape"})
print(set(words))
s = set(words)
print({*s}, {*words})
print({*s, "kiwi"}, {"kiwi", *s})
print(set(s), set(tuple(words)), set(iter(words)))
d = dict.fromkeys(words, 0)
print(set(d), {*d})
# a constant folds when the optimizer allows it: 2**200 does not
print({1, 2, 2**64 + 5, -3}, {1, 2, 2**200, -3}, {-1, -2, -3})
print({"a" * 3, "b" + "c", ("x", 1), -0.5, 1e300})
print({0, -0.0, 1, 1.0, True}, {(1, 2), (2, 1), (1, 2)})
# more than fifteen items
print({"k%d" % i for i in range(20)})
print({"x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "y0", "y1", "y2", "y3", "y4", "y5", "y6"})
big = set(range(0, 200, 7))
print(len(big), sum(big), list(big)[:10])
t = {i * 13 % 50 for i in range(40)}
print(t)
