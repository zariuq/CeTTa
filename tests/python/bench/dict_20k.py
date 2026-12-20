d = {}
for i in range(20000):
    d[i] = i * 2
s = 0
for i in range(20000):
    s += d[i]
print(s)
