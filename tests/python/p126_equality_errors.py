def f(x):
    try:
        raise KeyError("k")
    except KeyError:
        raise ValueError("v")
try:
    raise TypeError("t")
except TypeError:
    try:
        sorted([1, 2], key=f)
    except ValueError as e:
        print(repr(e.__context__))
class Weird:
    def __eq__(self, other):
        raise ArithmeticError("eq")
try:
    raise TypeError("outer")
except TypeError:
    try:
        Weird() in [1]
    except ArithmeticError as e:
        print(repr(e.__context__))
class Loud:
    def __init__(self, n):
        self.n = n
    def __eq__(self, other):
        print("eq", self.n, other)
        return self.n == other
def gen():
    for i in range(5):
        print("gen", i)
        yield i
print(2 in gen())
print([Loud(1), Loud(2)].index(2))
print([Loud(1), Loud(2), Loud(2)].count(2))
print(Loud(3) in [1, 2, 3])
class Raiser:
    def __eq__(self, other):
        raise ValueError("no")
try:
    [1, Raiser()].index(5)
except ValueError as e:
    print("index:", e)
try:
    [Raiser()] == [1]
except ValueError as e:
    print("list eq:", e)
print([Raiser()] != [], (1, 2) == (1, 2), {1: [2]} == {1: [2]})
