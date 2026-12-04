import _types
NS = _types.SimpleNamespace

a = NS(x=1, y="s")
print(repr(a), repr(NS()), a == NS(x=1, y="s"), a != NS(x=1), NS({"b": 2}, c=3), NS([("d", 4)]))
a.z = [1]
print(a, a.z, vars(a) == {"x": 1, "y": "s", "z": [1]})
del a.y
print(a)
class Sub(NS):
    pass
print(repr(Sub(z=1)), Sub(z=1) == NS(z=1), NS(z=1) == Sub(z=1), NS(z=1) == {"z": 1})
r = NS(); r.self = r; print(repr(r))
s = Sub(); s.me = s; print(repr(s))
a.__dict__[5] = 6; a.__dict__[""] = 7; print(repr(a))
for f in (lambda: hash(NS()), lambda: NS(1, 2), lambda: NS({1: 2}), lambda: NS(5), lambda: NS([("a",)]),
          lambda: NS() < NS(), lambda: Sub(1, 2), lambda: NS().__replace__(1)):
    try:
        print("ok", f())
    except Exception as e:
        print(type(e).__name__, e)
print(NS(q=1).__reduce__(), NS(q=1, w=2).__replace__(w=5), type(Sub(q=1).__replace__(q=2)).__name__)
print(repr(NS), NS.__module__, NS.__qualname__, NS.__name__)
print(_types.FunctionType, _types.ModuleType, _types.NoneType, _types.MethodType, _types.CodeType)
# FrameLocalsProxyType (PEP 667) is not held: f_locals is a snapshot dict here
print(sorted(n for n in dir(_types) if not n.startswith("__") and n != "FrameLocalsProxyType"))
