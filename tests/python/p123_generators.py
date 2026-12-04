def count(n):
    i = 0
    while i < n:
        yield i
        i += 1
    return "done"
print(list(count(4)))
g = count(2)
print(next(g), next(g))
try:
    next(g)
except StopIteration as e:
    print("stop", e.value, repr(e))
print(next(g, "default"))
def echo():
    got = yield "ready"
    while True:
        got = yield got * 2
e = echo()
print(e.send(None), e.send(5), e.send(7))
print(sum(x * x for x in range(5)))
print(list(x for x in "abc" if x != "b"))
def inner():
    a = yield 1
    b = yield 2
    return a, b
def outer():
    r = yield from inner()
    print("inner returned", r)
    yield 3
o = outer()
print(next(o), o.send("A"), o.send("B"))
def fin():
    try:
        yield 1
        yield 2
    finally:
        print("finally ran")
f = fin()
print(next(f))
f.close()
print(f.gi_running, f.gi_suspended)
def thrower():
    try:
        yield 1
    except ValueError as err:
        yield "caught " + str(err)
t = thrower()
next(t)
print(t.throw(ValueError("boom")))
def bad():
    raise StopIteration
    yield
try:
    next(bad())
except RuntimeError as err:
    print(type(err).__name__, err, type(err.__cause__).__name__)
print(repr(count(1))[:24])
def fresh():
    yield 1
try:
    fresh().send(5)
except TypeError as err:
    print(err)
for i, v in enumerate(count(3)):
    print(i, v)
print(list(zip(count(3), "xyz")))
a, b = count(2)
print(a, b)
