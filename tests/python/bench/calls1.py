s = "pkg.sub.module_name"
n = 0
for i in range(5000):
    n += len(s.zfill(3))
print(n)
