xs = [3, 1, 2]
xs.sort()
print(xs)
xs.sort(reverse=True)
print(xs)
pairs = [(2, 'b'), (1, 'z'), (2, 'a')]
pairs.sort(key=lambda p: p[0])
print(pairs)
words = ["Bb", "aa", "C"]
words.sort(key=str.lower) if False else words.sort(key=len)
print(words)
