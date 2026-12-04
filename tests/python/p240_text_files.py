# files at the text boundary: a text holding a surrogate is written as the
# file's error handler encodes it; bytes that are not UTF-8 are read under the
# handler, the error a strict decode meets raised at the read, not at open
with open("_io_t4.txt", "w", errors="surrogateescape") as f:
    f.write("a\udcffb\udc80\n")
with open("_io_t4.txt", errors="surrogateescape") as f:
    print(ascii(f.read()))
with open("_io_t4.txt", errors="replace") as f:
    print(ascii(f.read()))
with open("_io_t4.txt", errors="backslashreplace") as f:
    print(ascii(f.readline()))
f = open("_io_t4.txt")
print("opened")
try:
    f.read()
except UnicodeDecodeError as e:
    print("UnicodeDecodeError:", e)
print(ascii(f.read()))
f.close()
with open("_io_t4.txt", "w", errors="surrogatepass") as f:
    f.write("x\ud800y")
with open("_io_t4.txt", errors="surrogatepass") as f:
    print(ascii(f.read()))
with open("_io_t4.txt") as f:
    try:
        f.read()
    except UnicodeDecodeError as e:
        print("UnicodeDecodeError:", e)
with open("_io_t4.txt", "w") as f:
    try:
        f.write("q\udcffr")
    except UnicodeEncodeError as e:
        print("UnicodeEncodeError:", e)
with open("_io_t4.txt") as f:
    print(ascii(f.read()))
