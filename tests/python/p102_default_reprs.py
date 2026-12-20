class L: pass
l = L()
print(repr(l)[:13], str(l) == repr(l), l == l, l != L())
print(L, object(), type(L), type(type))
