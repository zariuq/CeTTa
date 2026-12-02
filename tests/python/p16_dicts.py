d = {"b": 2, "a": 1}
d["c"] = 3
d["a"] = 10
print(d, len(d), d["a"], d.get("z"), d.get("z", 0))
print(list(d.keys()), list(d.values()), list(d.items()))
print(d.keys(), d.values(), d.items())
k = {1: "int", True: "bool", 1.0: "float", (1, 2): "tuple"}
print(k, len(k))
print(d.pop("b"), d, d.setdefault("q", 5), d)
for key in d:
    print(key, d[key])
e = d.copy()
e["new"] = 1
print(d == e, len(d), len(e), {} == {}, {1: 2} == {True: 2})
