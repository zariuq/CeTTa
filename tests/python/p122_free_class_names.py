def f():
    x = 1
    class C:
        x = 2
        def m(self):
            return x
        def n(self):
            return [x for _ in range(1)]
    return C().m(), C.x, C().n()
print(f())
def g():
    items = []
    class D:
        items = ["class"]
        def add(self, v):
            items.append(v)
            return items
    return D().add(3), D.items
print(g())
