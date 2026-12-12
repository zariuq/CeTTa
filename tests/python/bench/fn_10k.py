def f(x):
    return x + 1
s = 0
for i in range(10000):
    s += f(i)
print(s)
