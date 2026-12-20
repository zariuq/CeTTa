type Alias = list[int]
print(Alias, repr(Alias), type(Alias).__name__, Alias.__name__, Alias.__value__, Alias.__type_params__, Alias.__parameters__)
print(Alias.__module__, type(Alias).__module__, Alias.__value__ is Alias.__value__)
type Lazy = Undefined
print(Lazy.__name__)
try:
    Lazy.__value__
except NameError as e:
    print("NE", e)
Undefined = int | str
print(Lazy.__value__)
try:
    Alias[int]
except TypeError as e:
    print("TE", e)
print(Alias | None, (None | Alias).__args__)
def f():
    x = 5
    type Inner = list[x.__class__]
    return Inner
print(f().__value__)
class C:
    y = bytes
    type InC = dict[str, y]
print(C.InC.__value__, C.InC.__name__)
try:
    Alias.__name__ = "B"
except AttributeError as e:
    print("AE", e)
