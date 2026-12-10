# the methods str, bytes and bytearray share, each family over the same texts
texts = ["  alpha beta\tgamma  ", "x,y,,z", "Hello World", "line1\nline2\r\nline3\r", "a" * 40, "MiXeD cAsE wOrDs"]
fams = [texts, [t.encode() for t in texts], [bytearray(t.encode()) for t in texts]]
acc = 0
for rnd in range(25):
    for ts in fams:
        sp = ts[0][:1]
        sp = " " if isinstance(sp, str) else b" "
        comma = "," if isinstance(sp, str) else b","
        for t in ts:
            acc += len(t.strip()) + len(t.lstrip()) + len(t.rstrip())
            acc += len(t.split()) + len(t.rsplit()) + len(t.split(comma)) + len(t.rsplit(comma, 1))
            acc += len(t.splitlines()) + len(t.splitlines(True))
            acc += t.find(comma) + t.rfind(comma) + t.count(comma) + t.count(sp)
            acc += len(t.partition(comma)[0]) + len(t.rpartition(comma)[2])
            acc += t.startswith(sp) + t.endswith(sp) + t.startswith((comma, sp))
            acc += len(t.replace(comma, sp)) + len(t.replace(sp, comma, 1))
            acc += len(t.center(30)) + len(t.ljust(30)) + len(t.rjust(30)) + len(t.zfill(30)) + len(t.expandtabs(4))
            acc += len(t.upper()) + len(t.lower()) + len(t.swapcase()) + len(t.title()) + len(t.capitalize())
            acc += t.isalpha() + t.isalnum() + t.isdigit() + t.isspace() + t.islower() + t.isupper() + t.istitle() + t.isascii()
            acc += len(t.removeprefix(sp)) + len(t.removesuffix(sp))
print(acc)
