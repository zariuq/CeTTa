def f(a, b=2, c=3):
    return a + b * c
print(f(1), f(1, 5), f(1, 5, 7), f(1, c=10), f(c=1, b=1, a=1))
def g(x, items=[]):
    items.append(x)
    return items
print(g(1), g(2))
print(g(3, []))
def h(a, b=None):
    if b is None:
        b = a * 2
    return (a, b)
print(h(4), h(4, 0))
