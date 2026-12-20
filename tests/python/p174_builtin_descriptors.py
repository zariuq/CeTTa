l = [3, 1]
list.append(l, 2)
print(l, list.__len__(l), list.__getitem__(l, 0), str.upper("ab"), str.join(",", ["a", "b"]))
print(int.__add__(1, 2), int.__add__(1, 2.5), float.__add__(1.5, 1), int.__lt__(1, 2), int.__eq__(1, "a"))
d = {"k": 1}
print(dict.__getitem__(d, "k"), dict.get(d, "z", 9), dict.__contains__(d, "k"), dict.__len__(d))
print(repr(list.append), repr(int.__add__), type(list.append).__name__, type(int.__add__).__name__)
print(list.append.__name__, list.__hash__, hash in (None,), list.__iter__(l).__class__.__name__)
for f in (lambda: list.append(5, 1), lambda: list.append(), lambda: str.upper(5), lambda: int.__add__("a", 1)):
    try: print(f())
    except TypeError as e: print("TE", e)
print(sorted(n for n in ("append", "pop", "__len__", "__add__") if n in dir(list)))
print(list.__dict__["append"] is list.append, "append" in vars(list))
