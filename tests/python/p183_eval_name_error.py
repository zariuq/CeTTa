def f(n):
    return eval("n * k", {"k": 3}, {"n": n})
print(f(4), eval("abs(-2)"))
print(eval("undefined_name + 1"))
