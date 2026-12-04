x = 0
def bump():
    global x
    x += 1
    return x
print(x, bump())
print(x + bump(), x)
def show(*a):
    return a
print(show(x, bump(), x))
L = [10, 20, 30]
i = 0
def inc_i():
    global i
    i += 1
    return 5
L[i] = inc_i()
print(L, i)
d = {}
k = "a"
def change_k():
    global k
    k = "b"
    return 1
d[k] = change_k()
print(d)
k = "a"
e = {k: change_k(), "c": k}
print(e)
a = 1
def rebind_a():
    global a
    a = 100
    return 2
print(a < rebind_a() < 3)
def mid():
    print("mid")
    return 2
print(1 < mid() < 3)
f = print
def rebind_f():
    global f
    f = len
    return "hello"
f(rebind_f())
s = [1, 2]
t = s
def rebind_s():
    global s
    s = [9]
    return 3
s.append(rebind_s())
print(s, t)
def deco(fn):
    return fn
def rebind_deco(v):
    global deco
    deco = None
    return v
@deco
def h(p=rebind_deco(1)):
    return p
print(h())
