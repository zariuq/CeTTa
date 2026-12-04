# a NaN held in a list, set, dict, tuple, attribute or iterator is replaced and removed
# as any other value
n = float("nan")
l = [n, 2]
l[0] = 1
print("list set", l)
l2 = [n]
l2.pop()
print("list pop", l2)
s = {n, 1}
s.discard(n)
print("set discard", s)
d = {n: 1, 2: 3}
del d[n]
print("dict del", d)
class O: pass
o = O()
o.a = n
o.a = 5
print("attr", o.a)
g = {"k": n}
g["k"] = 7
print("dict set", g)
t = (n, 1)
print("dict items", list({1: n}.items()))
print("zip", list(zip([n], [1])))
for x in (n, 1.0, n):
    print(x, end=" ")
print()
