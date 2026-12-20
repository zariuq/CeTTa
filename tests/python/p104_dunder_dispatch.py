class V:
    def __init__(self, v): self.v = v
    def __add__(self, o): return ("V.add", self.v, getattr(o, "v", o))
    def __radd__(self, o): return ("V.radd", self.v, getattr(o, "v", o))
    def __eq__(self, o): return isinstance(o, V) and self.v == o.v
    def __lt__(self, o): return self.v < o.v
    def __len__(self): return 3
    def __neg__(self): return "neg"
    def __hash__(self): return hash(self.v)
class W(V):
    def __radd__(self, o): return ("W.radd", self.v, getattr(o, "v", o))
class N:
    pass

try:
    print('V(1) + V(2)', "->", repr(V(1) + V(2)))
except Exception as e:
    print('V(1) + V(2)', "!!", type(e).__name__ + ":", e)
try:
    print('V(1) + 5', "->", repr(V(1) + 5))
except Exception as e:
    print('V(1) + 5', "!!", type(e).__name__ + ":", e)
try:
    print('5 + V(1)', "->", repr(5 + V(1)))
except Exception as e:
    print('5 + V(1)', "!!", type(e).__name__ + ":", e)
try:
    print('V(1) + W(2)', "->", repr(V(1) + W(2)))
except Exception as e:
    print('V(1) + W(2)', "!!", type(e).__name__ + ":", e)
try:
    print('W(1) + V(2)', "->", repr(W(1) + V(2)))
except Exception as e:
    print('W(1) + V(2)', "!!", type(e).__name__ + ":", e)
try:
    print('V(1) == V(1)', "->", repr(V(1) == V(1)))
except Exception as e:
    print('V(1) == V(1)', "!!", type(e).__name__ + ":", e)
try:
    print('V(1) != V(2)', "->", repr(V(1) != V(2)))
except Exception as e:
    print('V(1) != V(2)', "!!", type(e).__name__ + ":", e)
try:
    print('V(1) < V(2)', "->", repr(V(1) < V(2)))
except Exception as e:
    print('V(1) < V(2)', "!!", type(e).__name__ + ":", e)
try:
    print('V(2) > V(1)', "->", repr(V(2) > V(1)))
except Exception as e:
    print('V(2) > V(1)', "!!", type(e).__name__ + ":", e)
try:
    print('len(V(0))', "->", repr(len(V(0))))
except Exception as e:
    print('len(V(0))', "!!", type(e).__name__ + ":", e)
try:
    print('-V(0)', "->", repr(-V(0)))
except Exception as e:
    print('-V(0)', "!!", type(e).__name__ + ":", e)
try:
    print('bool(V(0))', "->", repr(bool(V(0))))
except Exception as e:
    print('bool(V(0))', "!!", type(e).__name__ + ":", e)
try:
    print('N() + N()', "->", repr(N() + N()))
except Exception as e:
    print('N() + N()', "!!", type(e).__name__ + ":", e)
try:
    print('N() < N()', "->", repr(N() < N()))
except Exception as e:
    print('N() < N()', "!!", type(e).__name__ + ":", e)
try:
    print('N() == N()', "->", repr(N() == N()))
except Exception as e:
    print('N() == N()', "!!", type(e).__name__ + ":", e)
try:
    print('-N()', "->", repr(-N()))
except Exception as e:
    print('-N()', "!!", type(e).__name__ + ":", e)
try:
    print("{V(1): 'a'}[V(1)]", "->", repr({V(1): 'a'}[V(1)]))
except Exception as e:
    print("{V(1): 'a'}[V(1)]", "!!", type(e).__name__ + ":", e)
try:
    print('V(1) in [V(0), V(1)]', "->", repr(V(1) in [V(0), V(1)]))
except Exception as e:
    print('V(1) in [V(0), V(1)]', "!!", type(e).__name__ + ":", e)
try:
    print('sorted([V(2), V(1)])[0].v', "->", repr(sorted([V(2), V(1)])[0].v))
except Exception as e:
    print('sorted([V(2), V(1)])[0].v', "!!", type(e).__name__ + ":", e)
try:
    print('abs(N())', "->", repr(abs(N())))
except Exception as e:
    print('abs(N())', "!!", type(e).__name__ + ":", e)
try:
    print('len(N())', "->", repr(len(N())))
except Exception as e:
    print('len(N())', "!!", type(e).__name__ + ":", e)
