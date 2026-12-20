import _thread
import _weakref

# containers met again inside their own repr
l = [1]; l.append(l); print(l, str(l))
d = {"a": 1}; d["self"] = d; print(d)
t = ([],); t[0].append(t); print(t)
v = {}; v["v"] = v.values(); print(v)
class C:
    def __repr__(self):
        return "C(" + repr(self.x) + ")"
c = C(); c.x = [c]; print(repr(c))
nested = [[1, [2]], (3, [4])]; print(nested)
ll = []; ll.append(ll); ll.append(ll); print(ll)

# _thread on one thread
lock = _thread.allocate_lock()
print(type(lock).__name__, _thread.LockType is type(lock), repr(lock)[:24])
print(lock.acquire(), lock.locked(), repr(lock)[:22], lock.acquire(False), lock.acquire(timeout=0))
lock.release()
for f in (lock.release, lambda: _thread.RLock().release(), lambda: lock.acquire(False, 1), lambda: lock.acquire(timeout=-2)):
    try:
        f()
    except Exception as e:
        print(type(e).__name__, e)
with lock:
    print("held", lock.locked())
print("after", lock.locked())
r = _thread.RLock(); print(repr(r)[:50])
r.acquire(); r.acquire(); print(repr(r)[:28], r._is_owned(), r._recursion_count()); r.release(); r.release()
print(type(_thread.get_ident()).__name__, _thread._count(), _thread.TIMEOUT_MAX, _thread.error)

# weak references (the referents stay alive)
class A:
    pass
class S:
    __slots__ = ("x",)
class SW:
    __slots__ = ("x", "__weakref__")
a = A()
w = _weakref.ref(a)
print(w() is a, w is _weakref.ref(a), _weakref.getweakrefcount(a), w.__callback__)
cb = _weakref.ref(a, print)
print(cb is w, _weakref.getweakrefcount(a), cb.__callback__ is print, len(_weakref.getweakrefs(a)))
print(w == cb, hash(w) == hash(a), repr(w).startswith("<weakref at 0x"))
for x in (1, [], S(), "s", (1,), {}):
    try:
        _weakref.ref(x)
    except TypeError as e:
        print("TypeError", e)
sw = SW(); print(_weakref.ref(sw)() is sw)
def f():
    return 7
p = _weakref.proxy(f); print(p(), type(p).__name__)
s = {1, 2}; print(_weakref.ref(s)() is s)
print(_weakref.ref.__module__, _weakref.ref.__qualname__, repr(_weakref.ProxyType))
