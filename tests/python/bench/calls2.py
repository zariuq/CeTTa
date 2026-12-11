def zfill(s, width):
    if len(s) >= width:
        r = s
    elif s and (s[0] == "+" or s[0] == "-"):
        r = s[0] + "0" * (width - len(s)) + s[1:]
    else:
        r = "0" * (width - len(s)) + s
    return r
s = "pkg.sub.module_name"
n = 0
for i in range(5000):
    n += len(zfill(s, 3))
print(n)
