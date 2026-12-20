e = ModuleNotFoundError("x", name="y")
print(repr(e), e.name, e.msg, e.path, str(e))
f = ImportError("a", "b", path="p")
print(repr(f), f.msg, f.path, f.name, str(f))
g = ImportError("m", name=None)
print(repr(g), g.__reduce__())
print(repr(ImportError()), ImportError().__reduce__(), ImportError("k", name="n").__reduce__())
try:
    import no_such_mod_q
except ModuleNotFoundError as ex:
    print(ex.name, ex.msg, repr(ex))
