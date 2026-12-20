def g1():
    try:
        raise KeyError("k")
    except KeyError:
        raise ValueError("v")
try:
    raise TypeError("t")
except TypeError:
    try:
        for x in g1():
            pass
    except ValueError as e:
        print("context kept:", repr(e.__context__))
def g2():
    try:
        raise ValueError("v")
    except ValueError:
        yield 1
it = g2()
next(it)
try:
    raise KeyError("k")
except KeyError as e:
    print("isolated:", repr(e.__context__))
def g3():
    yield from [1, 2]
    yield from range(3, 5)
    return "end"
print(list(g3()))
def sub():
    try:
        yield "s1"
        yield "s2"
    except ValueError as e:
        yield "sub caught " + str(e)
    finally:
        print("sub finally")
def deleg():
    r = yield from sub()
    yield ("after", r)
d = deleg()
print(next(d), d.gi_yieldfrom is not None)
print(d.throw(ValueError("x")))
print(next(d))
d2 = deleg()
next(d2)
d2.close()
print("closed", d2.gi_suspended)
def stubborn():
    try:
        yield 1
    except GeneratorExit:
        yield 2
s = stubborn()
next(s)
try:
    s.close()
except RuntimeError as e:
    print(e)
def returns_on_close():
    try:
        yield 1
    except GeneratorExit:
        return "bye"
r = returns_on_close()
next(r)
print(r.close())
def reent():
    yield next(rr)
rr = reent()
try:
    next(rr)
except ValueError as e:
    print(e)
class Box:
    def __init__(self, items):
        self.items = items
    def __iter__(self):
        for i in self.items:
            yield i * 10
print(list(Box([1, 2])), [v for v in Box([3])])
try:
    (x for x in 5)
except TypeError as e:
    print(e)
class C:
    xs = [1, 2]
    ys = list(x * 2 for x in xs)
print(C.ys)
x = 10
gx = (x + i for i in range(2))
x = 20
print(list(gx))
fin = (lambda: (yield 5))()
print(next(fin))
done = iter([1])
gq = (v for v in done)
print(list(gq), list(gq))
try:
    next(gq)
except StopIteration as e:
    print("again", repr(e))
try:
    gq.throw(KeyError)
except KeyError as e:
    print("thrown into finished", repr(e))
try:
    g3().throw(5)
except TypeError as e:
    print(e)
gen = g3()
print(gen.send(None), gen.throw(ValueError) if False else "skip")
def gfin():
    try:
        yield 1
    finally:
        return
print(list(gfin()))
