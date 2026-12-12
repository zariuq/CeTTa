import io, sys
open("_io_t2.txt", "w").close()
with open("_io_t1.txt", "w") as f:
    print(f.write("alpha\n"), f.write("beta\r\ngamma"), f.tell())
    f.writelines(["\n", "delta\n"])
print(repr(open("_io_t1.txt").read()))
with open("_io_t1.txt") as f:
    print([line for line in f])
with open("_io_t1.txt", newline="") as f:
    print(repr(f.readline()), repr(f.readline()), repr(f.readline()), f.tell())
f = open("_io_t1.txt")
print(repr(f.read(3)), repr(f.readline()), f.readlines())
f.seek(0); print(repr(f.read(5)), f.tell()); f.close(); print(f.closed)
for g in (lambda: f.read(), lambda: open("_io_nope.txt"), lambda: open("_io_t1.txt", "x"), lambda: open(".", "r"),
          lambda: open("_io_t1.txt", "rw"), lambda: open("_io_t1.txt", "q"), lambda: open("_io_t1.txt", "t"),
          lambda: open("_io_t1.txt", newline="x"), lambda: open(5.5)):
    try: g()
    except Exception as e: print(type(e).__name__, e)
with open("_io_t2.txt", "a") as f:
    f.write("one\n")
with open("_io_t2.txt", "a") as f:
    f.write("two\n")
print(open("_io_t2.txt").read().splitlines())
r = open("_io_t1.txt")
try: r.write("x")
except io.UnsupportedOperation as e: print("unsupported", e, isinstance(e, OSError), isinstance(e, ValueError))
w = open("_io_t3.txt", "w")
try: w.read()
except io.UnsupportedOperation as e: print("unsupported", e)
w.write("never closed\n")
s = io.StringIO("hello\nworld\n")
print(s.readline(), end=""); print(s.read(), end=""); s.write("!"); print(repr(s.getvalue()), s.tell())
s2 = io.StringIO(); print("to string", 42, file=s2, sep="|"); print(repr(s2.getvalue()))
print("to stderr", file=sys.stderr)
old = sys.stdout; sys.stdout = io.StringIO(); print("captured"); cap = sys.stdout.getvalue(); sys.stdout = old; print(repr(cap))
print(repr(open("_io_t1.txt")), type(open("_io_t1.txt")).__name__, repr(io.StringIO())[:24], io.UnsupportedOperation.__mro__[1:3])
print(sys.stdout.write("direct\n"))
try: print("x", sep=5)
except TypeError as e: print("TE", e)
