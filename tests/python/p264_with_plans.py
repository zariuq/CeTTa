# with statements entered and left by plans: managers whose __exit__
# suppresses or raises, a class changed during the with, locks.
import _thread


class M:
    def __init__(self, name, suppress=False):
        self.name = name
        self.suppress = suppress
        self.log = []

    def __enter__(self):
        self.log.append("enter")
        return self.name

    def __exit__(self, t, v, tb):
        self.log.append(("exit", t.__name__ if t else None, str(v) if v else None))
        return self.suppress


def run(m, fail=False):
    with m as x:
        if fail:
            raise ValueError("boom " + x)
        r = x.upper()
    return r


m = M("a")
print([run(m) for _ in range(3)], m.log[:2])
try:
    run(m, True)
except ValueError as e:
    print("ValueError:", e, m.log[-1])
s = M("b", suppress=True)
print(run(s), run(s, True) if False else "-")


def suppressed(m):
    with m:
        raise KeyError("k")
    return "after"

print(suppressed(M("c", suppress=1)), suppressed(M("d", suppress="yes")))


class Raising:
    def __enter__(self):
        return self
    def __exit__(self, *args):
        raise RuntimeError("from exit " + str(len(args)))

for fail in (False, True):
    try:
        with Raising():
            if fail:
                raise ValueError("body")
    except RuntimeError as e:
        print("RuntimeError:", e, type(e.__context__).__name__)


class EnterFails:
    def __enter__(self):
        raise LookupError("enter")
    def __exit__(self, *a):
        print("never")

try:
    with EnterFails():
        print("never")
except LookupError as e:
    print("LookupError:", e)


# return, break and continue through a with
def flow(m):
    out = []
    for i in range(4):
        with m:
            if i == 1:
                continue
            if i == 3:
                break
            out.append(i)
    with m:
        return out

fm = M("f")
print(flow(fm), len(fm.log))


# __exit__ replaced while the with runs: the one looked up on entry is called
class Swap:
    def __enter__(self):
        Swap.__exit__ = lambda self, *a: print("new exit")
        return self
    def __exit__(self, *a):
        print("old exit")

def swap():
    with Swap():
        pass

swap()
swap()


# an instance's own __enter__ is not looked up (the type's is)
class Own:
    def __enter__(self):
        return "type's"
    def __exit__(self, *a):
        return False

o = Own()
o.__enter__ = lambda: "instance's"
with o as v:
    print(v)

# missing methods
class NoExit:
    def __enter__(self):
        return self

class Async:
    async def __aenter__(self):
        pass
    async def __aexit__(self, *a):
        pass

for c in (NoExit, Async, int):
    try:
        with c():
            pass
    except TypeError as e:
        print("TypeError:", e)


# locks
lock = _thread.allocate_lock()
def locked(n):
    out = []
    for i in range(n):
        with lock:
            out.append(lock.locked())
    return out, lock.locked()

print(locked(3))
try:
    with lock:
        raise ValueError("inside")
except ValueError:
    print("released:", not lock.locked())

rl = _thread.RLock()
def reentrant(depth):
    with rl:
        if depth:
            return reentrant(depth - 1) + 1
        return rl._recursion_count()

print(reentrant(3), rl._recursion_count())


# a manager only the with keeps, while the body makes many objects
class Counted:
    count = 0
    def __enter__(self):
        return self
    def __exit__(self, *a):
        Counted.count += 1
        self.done = True

def churn():
    with Counted() as c:
        junk = [[i] for i in range(40000)]
        junk = None
    return c.done

print(churn(), Counted.count)


# with in a generator (the machine) and in exec'd code
def gen(m):
    with m as x:
        yield x
    yield m.log[-1]

print(list(gen(M("g"))))
ns = {"M": M}
exec("m = M('e')\nwith m as v:\n    r = v * 2\n", ns)
print(ns["r"], ns["m"].log)
