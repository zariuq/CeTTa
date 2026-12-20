# struct sequences (sys.version_info, sys.flags, sys.float_info, ...): a
# tuple with named, read-only members, fields beyond the tuple, CPython's
# constructor and its messages; builtin types whose instances calling them
# does not make; __new__ bypassing a type's own; member descriptors' names
import sys

v = sys.version_info
print(repr(v), v.major, v[:2], v >= (3, 8), list(v), len(v))
print(type(v), type(v).__name__, type(v).__module__, isinstance(v, tuple))
print(v == (3, 15, 2, "final", 0), hash(v) == hash((3, 15, 2, "final", 0)))
print(repr(sys.float_info))
print(repr(sys.int_info))
print(repr(sys.hash_info))
# (safe_path is the oracle's -P, not the program's: left out)
print(repr(sys.flags).partition("safe_path")[0])
print(sys.flags.no_user_site, sys.flags.int_max_str_digits, sys.flags.utf8_mode, sys.flags.dev_mode)
print(sys.flags.gil, sys.flags.lazy_imports, len(sys.flags), sys.flags.__reduce__()[1][1])
print(type(sys.flags).n_fields, type(sys.flags).n_sequence_fields, type(sys.flags).n_unnamed_fields)
print(type(v).__match_args__)

fi = type(sys.float_info)
f = fi(range(11))
print(f.dig, f.max, f[3], f.__reduce__())
print(f.__replace__(dig=99).dig, f.dig)
print(fi(sequence=iter(range(11))).rounds)

m = type(v).major
print(repr(m), m.__doc__, m.__name__, m.__qualname__, m.__objclass__ is type(v))


class S:
    __slots__ = ("a",)


d = S.__dict__["a"]
print(d.__name__, d.__qualname__, d.__objclass__ is S, d.__doc__, d.__reduce__() == (getattr, (S, "a")))

for case in (lambda: type(v)((1,)),
             lambda: tuple.__new__(type(v), (1, 2, 3, 4, 5)),
             lambda: type(iter([]))(),
             lambda: object.__new__(type(iter([]))),
             lambda: int.__new__(bool, 1),
             lambda: fi(range(3)),
             lambda: fi(range(30)),
             lambda: fi(),
             lambda: fi(range(11), foo=1),
             lambda: fi(range(11), [1]),
             lambda: fi(5),
             lambda: f.__replace__(1),
             lambda: f.__replace__(bogus=1, dig=2),
             lambda: setattr(v, "major", 4),
             lambda: setattr(v, "foo", 4),
             lambda: m.__get__(5)):
    try:
        print(repr(case()))
    except Exception as e:
        print(type(e).__name__, e)

try:
    class X(fi):
        pass
except TypeError as e:
    print("TypeError", e)
