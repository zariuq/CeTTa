class Box[T]:
    def __init__(self, item: T):
        self.item = item


print(Box.__type_params__, Box.__parameters__, Box.__orig_bases__, Box.__mro__)
print(type(Box[int]).__module__, type(Box[int]).__qualname__, repr(Box[int]))
print(Box[int] is Box[int], Box[int] == Box[int], Box[int].__origin__, Box[int].__args__)
b = Box[int](5)
print(b.item, b.__orig_class__)


class Pair[K, V](dict):
    pass


print(Pair.__mro__, Pair.__parameters__, Pair[str, int])
try:
    Box[int, str]
except TypeError as e:
    print("TypeError", e)


class Sub(Box[int]):
    pass


print(Sub.__orig_bases__, Sub.__parameters__, Sub.__mro__)


class Many[*Ts, **P]:
    pass


print(Many.__type_params__, Many[int, str, [bytes]])


def deco(c):
    print("decorating", c.__name__, c.__type_params__)
    return c


@deco
class D[T: int = bool]:
    x = T


print(D.x, D.x.__bound__, D.x.__default__)
