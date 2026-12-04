def f[T](x: T) -> T:
    return x
print(f(3), f.__type_params__, f.__annotations__)
(T,) = f.__type_params__
print(type(T).__name__, type(T).__module__, repr(T), T.__name__, T.__bound__, T.__constraints__)
print(T.__covariant__, T.__contravariant__, T.__infer_variance__, T.has_default())
def g[T: int, U: (str, bytes), *Ts, **P](a, b=2, *, c=3) -> None:
    pass
T2, U2, Ts2, P2 = g.__type_params__
print(T2.__bound__, U2.__constraints__, U2.__bound__, repr(Ts2), repr(P2), type(Ts2).__name__, type(P2).__name__)
print(g.__defaults__, g.__kwdefaults__, g.__name__, g.__qualname__)
print(repr(P2.args), repr(P2.kwargs), type(P2.args).__name__)
def h[T = int, U = str](): pass
A, B = h.__type_params__
print(A.__default__, B.__default__, A.has_default(), T.__default__ is not None)
type Alias = list[int]
print(Alias, repr(Alias), type(Alias).__name__, Alias.__name__, Alias.__value__, Alias.__type_params__, Alias.__parameters__)
type Pair[K, V] = tuple[K, V]
print(Pair.__type_params__, Pair.__value__, Pair.__module__)
type Lazy = Undefined
print(Lazy.__name__)
try:
    Lazy.__value__
except NameError as e:
    print("NE", e)
class Box:
    def m[T](self, x: T) -> T:
        return x
print(Box().m(5), Box.m.__type_params__, Box.m.__qualname__)
async def af[T](x: T) -> T:
    return x
print(af.__type_params__, af.__qualname__)
try:
    Alias[int]
except TypeError as e:
    print("TE", e)
