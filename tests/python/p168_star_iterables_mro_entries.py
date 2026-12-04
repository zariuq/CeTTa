class Count:
    def __init__(self, n):
        self.n = n
    def __iter__(self):
        return iter(range(self.n))
class Seq:
    def __getitem__(self, i):
        if i >= 3:
            raise IndexError(i)
        return i * 10
print([*Count(3)], [*Seq()], (*Count(2), 9))
def f(*args):
    return args
print(f(*Count(4)), f(*Seq()))
try:
    [*5]
except TypeError as e:
    print(e)
try:
    f(*None)
except TypeError as e:
    print(e)
class Entry:
    def __mro_entries__(self, bases):
        return (dict,)
class D(Entry(), list[int].__class__ and object):
    pass
print(D.__bases__, D.__orig_bases__[1] is object)
class E(list[str]):
    pass
print(E.__bases__, E.__orig_bases__)
print(hash(list) == hash(list), hash(int) != hash(str), {list: 1, int: 2}[int])
