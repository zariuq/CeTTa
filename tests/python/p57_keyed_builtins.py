print(sorted([(1, 'b'), (0, 'a'), (1, 'a')], key=lambda t: t[0], reverse=True))
print(sorted([3, 1, 2], reverse=1), sorted("bca"), sorted([5, -3, 2], key=abs))
print(max([(1, 'a'), (1, 'b')], key=lambda t: t[0]), min([(1, 'a'), (1, 'b')], key=lambda t: t[0]))
print(min([], default=7), max(3, 1, 2), min("hello"), max([1, 5, 3], key=lambda v: -v))
print(list(map(lambda a, b: a + b, [1, 2, 3], [10, 20])), list(filter(None, [0, 1, '', 'x'])))
words = ["pear", "fig", "banana"]
print(sorted(words, key=len), list(map(len, words)), list(filter(lambda w: 'a' in w, words)))
def shout(w):
    print("key", w)
    return w.upper()
print(sorted(words, key=shout))
print(sum(map(lambda v: v * v, range(5))))
