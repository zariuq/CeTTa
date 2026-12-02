class C:
    """d"""
    x: int
    if True:
        y: str = "s"
    def f(self): return __class__
    z: "fwd"
print(list(C.__dict__.keys()))
print(C.__annotate__.__qualname__, len(C.__annotate__.__closure__))
print(C.__annotations__)
print(list(C.__dict__.keys()))
print(C.__annotate__.__closure__[1].cell_contents if len(C.__annotate__.__closure__) > 1 else None)
class D(C): pass
print(D.__annotations__, D.__annotate__)
print(list(D.__dict__.keys()))
class E:
    a: int
print(len(E.__annotate__.__closure__), list(E.__dict__.keys()))
def outer():
    T = int
    class F:
        x: T
        if T: y: T
    return F
F = outer()
print(F.__annotate__.__qualname__, [c.cell_contents for c in F.__annotate__.__closure__][0], F.__annotations__)
print(int.__annotations__ if hasattr(int, '__annotations__') else 'no-ann')
try:
    int.__annotate__
except AttributeError as e:
    print(e)
class G:
    pass
print(G.__annotations__, G.__annotate__, list(G.__dict__.keys()))
