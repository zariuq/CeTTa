class Countdown:
    def __init__(self, n):
        self.n = n
    def __iter__(self):
        return self
    def __next__(self):
        if self.n <= 0:
            raise StopIteration
        self.n -= 1
        return self.n + 1
for k in Countdown(3):
    print("tick", k)
print(list(Countdown(4)), sum(Countdown(5)), sorted(Countdown(3)))
class Squares:
    def __getitem__(self, i):
        if i >= 4:
            raise IndexError(i)
        return i * i
print(list(Squares()), 9 in Squares(), 5 in Squares())
class Box:
    def __init__(self):
        self.items = {}
    def __setitem__(self, k, v):
        self.items[k] = v
    def __getitem__(self, k):
        return self.items[k]
    def __delitem__(self, k):
        del self.items[k]
    def __len__(self):
        return len(self.items)
    def __contains__(self, k):
        return k in self.items
b = Box()
b["a"] = 1
b["b"] = 2
del b["a"]
print(len(b), "b" in b, "a" in b, b["b"], bool(b), bool(Box()))
class Acc:
    def __init__(self):
        self.total = 0
    def __iadd__(self, v):
        self.total += v
        return self
    def __call__(self, x):
        return x * 2
    def __neg__(self):
        return -self.total
a = Acc()
a += 5
a += 7
print(a.total, a(21), -a)
xs = [1]
ys = xs
xs += [2]
xs *= 2
print(xs, ys, xs is ys)
class Ver:
    def __init__(self, s):
        self.s = s
    def __lt__(self, other):
        return len(self.s) < len(other.s)
    def __repr__(self):
        return "Ver(" + repr(self.s) + ")"
    def __eq__(self, other):
        return isinstance(other, Ver) and self.s == other.s
    def __hash__(self):
        return hash(len(self.s))
print(sorted([Ver("ccc"), Ver("a"), Ver("bb")]), max([Ver("x"), Ver("yyy")]), Ver("q") == Ver("q"))
seen = {Ver("ab"): 1}
seen[Ver("ab")] = 2
seen[Ver("cd")] = 3
print(len(seen), seen[Ver("cd")], Ver("ab") in seen)
