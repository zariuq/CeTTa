def f[*Ts = *tuple[int]](): pass
print(f.__type_params__[0].__default__, f.__type_params__[0].has_default())
def lazy[T: undefined_name](): pass
print(lazy.__type_params__[0].__name__)
try:
    lazy.__type_params__[0].__bound__
except NameError as e:
    print("NE", e)
def outer():
    y = str
    def inner[T: y](x: T) -> T:
        return T
    return inner
inner = outer()
print(inner.__type_params__[0].__bound__, inner(1).__name__, inner.__qualname__)
class C:
    X = int
    def m[T](self, a: X) -> T:
        return a
print(C.m.__annotations__, C.m.__qualname__, C().m(4))
type A[T] = list[T]
print(A[int], type(A[int]).__name__, A.__parameters__)
def g(): pass
print(g.__type_params__)
try:
    g.__type_params__ = 5
except TypeError as e:
    print("TE", e)
g.__type_params__ = (1,)
print(g.__type_params__)
print(C.__type_params__, int.__type_params__)
def h[T, U = int, V = str](): pass
print([p.has_default() for p in h.__type_params__], h.__type_params__[2].__default__)
def k[**P = [int, str]](): pass
print(k.__type_params__[0].__default__)
@lambda f: (f, f.__type_params__)
def deco[T](): pass
print(deco[1], deco[0].__name__)
