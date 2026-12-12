class L(list):
    def total(self): return sum(self)
l = L([3, 1, 2])
l.append(4)
print(l, len(l), l[0], l[-1], l.total(), type(l).__name__, isinstance(l, list))
l.sort(); print(l, l[1:3], type(l[1:3]).__name__, 2 in l, list(reversed(l)))
l += [9]; print(l, type(l).__name__)
l2 = l + [0]; print(l2, type(l2).__name__)
l.x = "attr"; print(l.x, l == [1, 2, 3, 4, 9], [1, 2, 3, 4, 9] == l, bool(L()))
for i, v in enumerate(L("ab")): print(i, v)
class D(dict):
    def __missing__(self, k): return k * 2
d = D(a=1)
print(d, d["a"], d["zz"], "zz" in d, len(d), d.get("q"), sorted(d.keys()))
d["b"] = 2; print(d, list(d.items()), type(d).__name__)
class Counter(dict):
    def __missing__(self, k): return 0
c = Counter()
for ch in "abracadabra": c[ch] += 1
print(sorted(c.items()))
class S(str):
    def shout(self): return self.upper() + "!"
s = S("hi")
print(s, s.shout(), len(s), s + "x", type(s + "x").__name__, s == "hi", "hi" == s, s[0], repr(s), f"{s}")
print({s: 1}["hi"], "-".join([s, "a"]), s.upper(), type(s.upper()).__name__, isinstance(s, str))
class I(int):
    def __repr__(self): return "I(" + int.__repr__(self) + ")"
i = I(5)
print(i, repr(i), i + 1, type(i + 1).__name__, i * 2, i == 5, i < 6, -i, hash(i) == hash(5), list(range(i)))
print(str(i), f"{i}", "%d" % i, [10, 20, 30, 40, 50, 60][i], bool(I(0)), int(i), type(int(i)).__name__)
class T(tuple):
    def __new__(cls, a, b): return super().__new__(cls, (a, b))
    def first(self): return self[0]
t = T(1, 2)
print(t, t.first(), len(t), t[1], type(t).__name__, t == (1, 2), a := t[0], list(t))
x, y = t; print(x, y, hash(t) == hash((1, 2)))
class F(float): pass
f = F(1.5)
print(f, f + 1, type(f + 1).__name__, f * 2, round(f), F("2.5"), isinstance(f, float))
class St(set): pass
st = St([1, 2])
st.add(3); print(sorted(st), len(st), 2 in st, type(st).__name__)
class S2(str):
    def __new__(cls, v): return super().__new__(cls, v.upper())
print(S2("abc"), type(S2("abc")).__name__)
print(L.__mro__, D.__bases__)
