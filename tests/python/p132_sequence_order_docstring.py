"""Module doc."""
print(__doc__)
print((1, 2) < (1, 3), (1, 2) < (1, 2, 0), [1, 2] > [1], (2,) >= (1, 9), [] <= [], ("a", 1) < ("a", 2), [[1], [2]] < [[1], [3]])
class V:
    def __init__(self, v):
        self.v = v
    def __lt__(self, o):
        print("lt", self.v, o.v)
        return self.v < o.v
    def __eq__(self, o):
        print("eq", self.v, o.v)
        return self.v == o.v
print([V(1), V(2)] < [V(1), V(3)])
try:
    (1, "a") < (1, 2)
except TypeError as e:
    print(e)
print(sorted([(2, "b"), (1, "z"), (2, "a")]), max([(1, 2), (1, 3)]), min(["b", "a"]))
