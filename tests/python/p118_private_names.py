class C:
    __x = 1
    def get(self):
        return self.__x
    def name(self):
        __y = 2
        return __y
    def set(self, v):
        self.__z = v
        return self._C__z
    def param(self, __a):
        return __a
    def __m(self):
        return "m"
    def callm(self):
        return self.__m()
    def drop(self):
        self.__z = 1
        del self.__z
        return hasattr(self, "_C__z")
    def nested(self):
        def f():
            return self.__x
        return f()
class _D__:
    __w = 3
class __E:
    __v = 4
    class Inner:
        __u = 5
def keys(c, f):
    r = []
    for k in c.__dict__:
        if f(k):
            r.append(k)
    return sorted(r)
print(C().get(), C().name(), C._C__x, C().set(5), C().param(6), C().callm(), C().drop(), C().nested())
print(keys(C, lambda k: not k.startswith("__")))
print(keys(_D__, lambda k: "w" in k), keys(__E, lambda k: "v" in k), keys(__E.Inner, lambda k: "u" in k))
print(C.__dict__["_C__m"].__name__, C.__dict__["_C__m"].__qualname__)
try:
    C().param(__a=1)
except TypeError as e:
    print(e)
print(C().param(_C__a=7), getattr(C, "__x", "unmangled lookups do not find it"))
