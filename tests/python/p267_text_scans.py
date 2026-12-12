# len, index, slice and find over texts whose code points are 1 to 4 bytes of UTF-8 at every
# alignment (the host counts and locates code points eight bytes a step), and over long texts
units = ["a", "é", "€", "𝄞", "\x7f", "߿", "￿"]
acc = 0
rows = []
for n in range(0, 18):
    for k in range(len(units)):
        # N ASCII letters, then a wide unit, then a mix: every offset of a wide unit in a word
        s = "x" * n + units[k] + "yz" + units[(k + 3) % len(units)] * 2 + "w" * (n % 5)
        m = len(s)
        acc += m
        for i in range(m):
            c = s[i]
            acc += ord(c) % 97 + (s[-i - 1] == s[m - i - 1])
        for a in (0, 1, n, n + 1, m - 1, m, m + 3, -1, -3):
            for b in (0, n, n + 2, m, m + 1, -2):
                acc += len(s[a:b]) + (ord(s[a:b][0]) % 31 if s[a:b] else 0)
        acc += s.find(units[k]) + s.find("y", n) + s.rfind("z") + s.find("w", n + 2) + s.find(units[(k + 3) % len(units)], n + 2)
        rows.append((n, k, m, acc % 1000003))
print(len(rows), rows[::17])
print(acc)
try:
    "abc€"[4]
except IndexError as e:
    print("IndexError", e)
try:
    "abc€"[-5]
except IndexError as e:
    print("IndexError", e)

# long texts: a line reader's operations
line = "the quick brown fox, ünïcödé and 漢字, jumps\n"
t = line * 150
print(len(t), len(t.encode()), t.count("\n"), t[4000], t[-1] == "\n", t[2345:2360], t.find("漢", 4000), t.rfind("ü"))
ls = t.splitlines()
print(len(ls), ls[0] == line[:-1], ls[-1] == line[:-1], len(t.splitlines(True)[149]))
k = 0
for i in range(0, len(t), 7):
    k += ord(t[i])
print(k)
u = ("word other\tthird  x" * 60)
print(len(u.title()), u.title()[:25], len(u.split()), len(u.expandtabs(4)), len(list(u)), len(u.swapcase()))
b = t.encode()
print(len(b), b[4000], b[-3:], len(b.splitlines()), b.find(b"\xe6\xbc\xa2", 4000), len(b.decode()))
