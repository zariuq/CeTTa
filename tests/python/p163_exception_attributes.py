e = ValueError("x")
e.foo = 1
print(e.foo)
e.__notes__ = ["n"]
print(e.__notes__)
