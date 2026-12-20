# reading by lines: every newline mode, line reading mixed with read, seek, tell, write and truncate,
# size-limited readline, text and binary files, StringIO and BytesIO, bytes that are not UTF-8
import io

def show(tag, v):
    print(tag, repr(v))

TEXT = "one\ntwo\r\nthree\rfour\n\n\r\r\nlast"
name = "p266_work.txt"
with open(name, "w", newline="") as f:
    f.write(TEXT)

for nl in (None, "", "\n", "\r", "\r\n"):
    with open(name, newline=nl) as f:
        show("iter %r" % (nl,), list(f))
    with open(name, newline=nl) as f:
        out = []
        while True:
            l = f.readline()
            if not l:
                break
            # (under universal newlines tell is a cookie of the decoder's state: not printed)
            out.append((l, f.tell() if nl else None))
        show("readline+tell %r" % (nl,), out)
    with open(name, newline=nl) as f:
        show("readlines %r" % (nl,), f.readlines())
    with open(name, newline=nl) as f:
        show("limited %r" % (nl,), [f.readline(3), f.readline(0), f.readline(1), f.readline(100), f.readline(2), f.readline()])
    s = io.StringIO(TEXT, newline=nl)
    show("StringIO %r" % (nl,), [s.readline(), s.readline(2), s.read(3), s.readline(), list(s)])

# line reading mixed with the stream's other operations
with open(name, newline="") as f:
    a = f.readline()
    p = f.tell()
    b = f.read(5)
    c = f.readline()
    f.seek(p)
    d = f.readline()
    f.seek(0)
    e = f.readline()
    show("mixed", [a, p, b, c, d, e, f.read()])

s = io.StringIO()
s.write("a\nb\n")
s.seek(0)
show("sio1", s.readline())
s.write("X\n")
show("sio2", [s.readline(), s.getvalue()])
s.seek(0)
show("sio3", list(s))
s.seek(2)
s.truncate()
s.seek(0)
show("sio4", [s.readline(), s.readline(), s.readline()])
s.write("tail\nmore")
s.seek(0)
show("sio5", [s.readline(), s.readline(), s.readline(), s.readline()])
s.seek(0)
it = iter(s)
x = next(it)
s.seek(0, 2)
s.write("\nend\n")
s.seek(len(x))
show("sio6", list(it))

# a file opened for update: lines read, then written in place, then read on
with open(name, "w+") as f:
    f.write("l1\nl2\nl3\nl4\n")
    f.seek(0)
    r1 = f.readline()
    p = f.tell()
    f.seek(p)
    f.write("XX")
    r2 = f.readline()
    r3 = f.readline()
    f.seek(0)
    show("update", [r1, r2, r3, f.readlines()])

# binary lines
bname = "p266_work.bin"
with open(bname, "wb") as f:
    f.write(b"b1\nb2\r\nb3\rb3\n\n\xff\xfe\nend")
with open(bname, "rb") as f:
    show("bin iter", list(f))
with open(bname, "rb") as f:
    show("bin mixed", [f.readline(), f.tell(), f.read(2), f.readline(), f.readline(1), f.readline(), f.tell(), f.seek(3), f.readline(), f.readlines()])
with open(bname, "rb") as f:
    f.seek(100)
    show("bin past end", [f.readline(), f.tell()])
b = io.BytesIO(b"x\ny\nz")
show("bytesio", [b.readline(), b.readline(1), b.readline(), b.readline(), b.readline()])
b.seek(0)
b.write(b"Q")
show("bytesio2", [b.readline(), b.getvalue()])
b.seek(0, 2)
b.write(b"\nw\n")
b.seek(4)
show("bytesio3", list(b))

# bytes that are not UTF-8, decoded as they are read, a line across the 8192-byte chunks
# (the first chunk ends between the "\r" and the "\n" of the long line's terminator)
raw = (b"caf\xe9 line\n" * 3) + b"x" * 8161 + b"\r\n" + b"after\r" + b"y" * 60 + b"\n" + b"fin"
with open(bname, "wb") as f:
    f.write(raw)
for nl in (None, ""):
    with open(bname, errors="replace", newline=nl) as f:
        ls = []
        while True:
            l = f.readline()
            if not l:
                break
            ls.append((len(l), l[:6], l[-3:]))
        show("raw %r" % (nl,), ls)
for nl in ("", "\n"):
    with open(bname, errors="surrogateescape", newline=nl) as f:
        show("raw limited %r" % (nl,), [f.readline(4), len(f.readline()), f.readline(5), len(f.read(20)), len(f.readline()), [len(x) for x in f]])
try:
    with open(bname) as f:
        f.readline()
except UnicodeDecodeError as e:
    show("strict", str(e))

# many lines: the count and the content agree
with open(name, "w") as f:
    for i in range(300):
        f.write("row %d\n" % i)
n = 0
t = 0
with open(name) as f:
    for line in f:
        n += 1
        t += len(line)
show("many", [n, t])
with open(name, "rb") as f:
    show("many bin", sum(len(l) for l in f))
