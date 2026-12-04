class Point:
    __match_args__ = ("x", "y")
    def __init__(self, x, y):
        self.x = x
        self.y = y

class Color:
    RED = 1
    GREEN = 2

def describe(v):
    match v:
        case None:
            return "none"
        case True:
            return "true"
        case 0 | 1 | -1:
            return "small int " + str(v)
        case Color.GREEN:
            return "green"
        case "go" | "stop" as word:
            return "word " + word
        case []:
            return "empty list"
        case [x]:
            return "one " + repr(x)
        case [x, y] if x == y:
            return "pair of " + repr(x)
        case [first, *_, last]:
            return "first " + repr(first) + " last " + repr(last)
        case (a, b, *rest):
            return "never"
        case {"type": "circle", "r": r}:
            return "circle " + str(r)
        case {"type": t, **extra}:
            return "shape " + t + " " + repr(extra)
        case Point(0, 0):
            return "origin"
        case Point(x=0, y=yy):
            return "on y axis at " + str(yy)
        case Point(xx, yy) if xx == yy:
            return "diagonal " + str(xx)
        case Point():
            return "point"
        case int(n) if n > 100:
            return "big " + str(n)
        case str() | bytes():
            return "text"
        case float(f):
            return "float " + str(f)
        case _:
            return "other " + type(v).__name__

for v in [None, True, 0, 1, -1, 2, "go", "stop", [], [7], [3, 3], [3, 4], [1, 2, 3, 4], (5, 6, 7),
          {"type": "circle", "r": 2}, {"type": "square", "side": 3, "color": "red"}, {"r": 1},
          Point(0, 0), Point(0, 5), Point(4, 4), Point(1, 2), 1000, 50, "hi", 2.5, {1, 2}]:
    print(describe(v))

match [1, [2, 3], {"k": (4, 5)}]:
    case [a, [b, c], {"k": (d, e)}]:
        print(a, b, c, d, e)

y = 0
match 5:
    case y if y > 10:
        print("no")
    case _:
        print("guard failed, y bound to", y)

match (1, 2):
    case (1, x) | (x, 1):
        print("or bound", x)

def star(seq):
    match seq:
        case [*head, last]:
            return head, last
        case _:
            return None
print(star([1, 2, 3]), star((4,)), star([]))

class Pt2:
    __match_args__ = ("a",)
    def __init__(self):
        self.a = 1
try:
    match Pt2():
        case Pt2(1, 2):
            pass
except TypeError as e:
    print("TypeError", e)
try:
    match {"a": 1}:
        case {"a": 1, "b": 2}:
            pass
        case _:
            print("mapping missing key")
except Exception as e:
    print(type(e).__name__, e)
try:
    match 5:
        case int(1, 2):
            pass
except TypeError as e:
    print("TypeError", e)
