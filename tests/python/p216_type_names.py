# a builtin type of another module than builtins is named MODULE.NAME in
# CPython's messages (its tp_name); its __name__ and __qualname__ stay bare
import sys


def generic[T]():
    pass



alias = list[int]
union = int | str
tv = generic.__type_params__[0]
ModuleType = type(sys)
MappingProxyType = type(int.__dict__)
for v in (alias, union, tv):
    t = type(v)
    print(t.__name__, t.__qualname__, t.__module__, repr(t))
    for attempt in (lambda: 1 + v, lambda: len(v), lambda: v.nope, lambda: setattr(t, "x", 1)):
        try:
            attempt()
        except (TypeError, AttributeError) as e:
            print(type(e).__name__, e)
try:
    type(alias).nope
except AttributeError as e:
    print("AttributeError", e)
try:
    object.__new__(type(alias))
except TypeError as e:
    print("TypeError", e)
try:
    int.__new__(5)
except TypeError as e:
    print("TypeError", e)
try:
    list.__new__(int)
except TypeError as e:
    print("TypeError", e)
try:
    str.join(5, [])
except TypeError as e:
    print("TypeError", e)
try:
    list.append()
except TypeError as e:
    print("TypeError", e)
print(list.append, str.__add__)


class Outer:
    class Inner:
        @property
        def p(self):
            return 1


try:
    Outer.Inner().p = 2
except AttributeError as e:
    print("AttributeError", e)
try:
    class Bad(int, str):
        pass
except TypeError as e:
    print("TypeError", e)
try:
    class C(int, int):
        pass
except TypeError as e:
    print("TypeError", e)
try:
    ModuleType()
except TypeError as e:
    print("TypeError", e)
try:
    ModuleType("m", "d", "x")
except TypeError as e:
    print("TypeError", e)
try:
    ModuleType("m", nam="x")
except TypeError as e:
    print("TypeError", e)
try:
    ModuleType("m", name="x")
except TypeError as e:
    print("TypeError", e)
try:
    ModuleType(1)
except TypeError as e:
    print("TypeError", e)
print(ModuleType("m", doc="d").__doc__)
try:
    MappingProxyType()
except TypeError as e:
    print("TypeError", e)
try:
    MappingProxyType(mapping=[])
except TypeError as e:
    print("TypeError", e)
print("{0[1]}{1.real}".format("ab", 5))
for bad in ("{0[}", "{0.}", "{0[]}", "{0[0]x}", "{99999999999999999999}"):
    try:
        print(bad.format("ab"))
    except (ValueError, IndexError) as e:
        print(type(e).__name__, e)
