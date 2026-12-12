def counter():
    n = 0
    def inc():
        nonlocal n
        n += 1
        return n
    return inc
c = counter()
d = counter()
print(c(), c(), c(), d())
def adder(k):
    return lambda x: x + k
add5 = adder(5)
print(add5(10), adder(1)(1))
def outer():
    x = 1
    def mid():
        def inner():
            return x
        return inner
    x = 2
    return mid()()
print(outer())
def make_pair():
    v = []
    def push(x):
        v.append(x)
        return len(v)
    def peek():
        return v[-1]
    return push, peek
push, peek = make_pair()
push("a"); push("b")
print(peek(), push("c"))
def param_cell(a):
    def get():
        return a
    a = a + 1
    return get()
print(param_cell(41))
