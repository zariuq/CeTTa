print(type(1), type(True), type("a"), type(None), type([]), type(len), type(type), int)
print(type(1) is int, isinstance(True, int), isinstance(1, (str, (bool, int))), issubclass(bool, int), issubclass(int, (str,)))
print(int.__name__, int.__mro__, bool.__bases__, bool.__base__, object.__base__, ZeroDivisionError.__mro__)
print(isinstance([], list), isinstance({}, dict), isinstance(map(abs, []), map), type(iter([])), type(range(3)))
print(int("12") + 1, str(5), list("ab"), type(3.5), type({}.keys()), IOError, IOError is OSError)
d = {int: "i", str: "s"}
print(d[type(7)], d[type("x")])
