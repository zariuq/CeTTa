from typing import TypeVar, ParamSpec, TypeVarTuple


def f[T, *Ts, **P]():
    pass


print([p.__module__ for p in f.__type_params__], TypeVar("X").__module__, ParamSpec("P").__module__, TypeVarTuple("Ts").__module__)
for args, kw in ((("T", int), {}), (("T",), {"covariant": True, "contravariant": True}), (("T",), {"covariant": 1, "infer_variance": True}), (("T", int, str), {"bound": int}), ((1,), {}), ((), {}), (("T",), {"bond": int})):
    try:
        print(repr(TypeVar(*args, **kw)))
    except (TypeError, ValueError) as e:
        print(type(e).__name__, e)
print(repr(TypeVar("T", int, str)), TypeVar("T", int, str).__constraints__, repr(TypeVar("T", covariant=True)), TypeVar("T", bound=None).__bound__, TypeVar("T", default=int).__default__, TypeVar("T", bound=int).__bound__)
print(repr(ParamSpec("P", contravariant=True)), repr(TypeVarTuple("Ts", default=int).__default__), repr(TypeVarTuple("Ts", covariant=True)), TypeVarTuple("Ts").__bound__)
try:
    ParamSpec("P", covariant=True, contravariant=True)
except ValueError as e:
    print("ValueError", e)
