class A:
    x = 1
    def f(self): self.y = 2
class B(A):
    def g(self): pass
b = B()
b.z = 3
print(dir(B) == sorted(set(dir(A)) | {"g"}), "g" in dir(B), "f" in dir(B))
print([n for n in dir(b) if not n.startswith("__")])
print([n for n in dir(A) if n.startswith("__")])
print(dir(list) == sorted(dir(list)), "append" in dir(list), "__len__" in dir([]))
print([n for n in dir(int) if not n.startswith("_")])
print([n for n in dir(str) if not n.startswith("_")])
print([n for n in dir(dict) if not n.startswith("_")])
print([n for n in dir(list) if not n.startswith("_")])
print([n for n in dir(object)])
class D:
    def __dir__(self): return ["b", "a", "c"]
print(dir(D()))
def f(p, q=1):
    r = 2
    return dir()
print(f(0))
try: dir(1, 2)
except TypeError as e: print("TE", e)
try: dir(x=1)
except TypeError as e: print("TE", e)
print(len(dir(b)) > 20, NotImplemented, ..., repr(NotImplemented))
class E:
    def m(self): pass
    def __repr__(self): return "E!"
print(E().m, A.f)
