# text and binary files: lines written and read back, seek/tell, appends, newline translation
import io
name = "fileio_work.txt"
with open(name, "w") as f:
    for i in range(3000):
        f.write("line %d of the file, with some text\n" % i)
n = 0
with open(name) as f:
    for line in f:
        n += len(line)
with open(name) as f:
    while True:
        l = f.readline()
        if not l:
            break
        n += 1
with open(name) as f:
    n += len(f.read(100)); p = f.tell(); f.read(500); f.seek(p); n += len(f.read(10))
with open(name, "a") as f:
    f.write("tail\r\n")
with open(name, newline="") as f:
    n += sum(1 for l in f if l.endswith("\r\n"))
with open("fileio_work.bin", "wb") as f:
    for i in range(2000):
        f.write(bytes([i % 256]) * 16)
with open("fileio_work.bin", "rb") as f:
    f.seek(1600); n += f.read(16)[0]; n += len(f.read())
s = io.StringIO()
for i in range(2000):
    s.write("x%d\n" % i)
n += len(s.getvalue().splitlines())
print(n)
