from typing import Generic, TypeVar, TypeVarTuple, Unpack
import typing

T = TypeVar("T")
S = TypeVar("S")
Ts = TypeVarTuple("Ts")


class Old(Generic[T]):
    pass


print(Generic[T], Old[int], Old.__parameters__, Old.__orig_bases__, Old.__mro__)
print(type(Generic[T]).__module__, type(Generic[T]).__qualname__)
for bad in (lambda: Generic[int], lambda: Generic[T, T], lambda: Generic[()], lambda: Old[int, str]):
    try:
        print(bad())
    except TypeError as e:
        print("TypeError", e)
try:
    class Plain(Generic):
        pass
except TypeError as e:
    print("TypeError", e)
try:
    class Missing(Old[T], Generic[S]):
        pass
except TypeError as e:
    print("TypeError", e)


class Two(Generic[T, S]):
    pass


A = Two[int, T]
print(A, A.__parameters__, A[str], A[str] == Two[int, str], hash(A[str]) == hash(Two[int, str]))
print(Unpack[Ts], typing.Unpack, Generic[Unpack[Ts]])


class V(Generic[Unpack[Ts]]):
    pass


print(V[int, str, bytes], V.__parameters__)
x = Old[int]()
print(type(x).__name__, x.__orig_class__)
print(Old[int].__origin__ is Old, Old[int].__args__, Old[int].__name__, Old[int].__qualname__)
try:
    isinstance(1, Old[int])
except TypeError as e:
    print("TypeError", e)
print(sorted(n for n in typing.__all__ if n in ("Generic", "TypeVar", "Unpack")))
