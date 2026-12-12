# the text boundary on input: the standard input decoded as UTF-8 under its
# error handler (UTF-8 mode: surrogateescape), and bytes.decode's UTF-8, in
# which a surrogate written in UTF-8's bit pattern is not UTF-8
import sys
print(sys.stdin.encoding, sys.stdin.errors)
line = sys.stdin.readline()
print(ascii(line), len(line))
print(ascii(input()))
rest = sys.stdin.read()
print(ascii(rest), len(rest))
print(ascii(sys.stdin.readline()))
for b in (b"\xed\xa0\x80", b"a\xed\xb3\xbfb", b"\xed\x9f\xbf", b"\xf0\x90\x80\x80", b"\xc3\xa9\xff"):
    for h in ("strict", "replace", "surrogateescape", "surrogatepass", "ignore", "backslashreplace"):
        try:
            print(h, ascii(b.decode("utf-8", h)))
        except UnicodeDecodeError as e:
            print(h, "UnicodeDecodeError:", e)
print(ascii(str(b"x\xed\xa0\x80y", "utf-8", "surrogateescape")))
