# a lone surrogate at the text boundary: the standard streams' error handlers
# (UTF-8 mode: stdout surrogateescape, stderr backslashreplace), surrogatepass,
# surrogateescape and strict
import sys
print(sys.flags.utf8_mode, sys.stdout.encoding, sys.stdout.errors, sys.stderr.errors)
print("a\udcffb")
try:
    print("x\ud800y")
except UnicodeEncodeError as e:
    print("UnicodeEncodeError:", e)
print("q\udcffr", file=sys.stderr)
print("\ud800".encode("utf-8", "surrogatepass"), b"\xed\xa0\x80".decode("utf-8", "surrogatepass") == "\ud800")
try:
    "\ud800".encode("utf-8")
except UnicodeEncodeError as e:
    print("strict:", e)
print("\udcff".encode("utf-8", "surrogateescape"), b"\xff".decode("utf-8", "surrogateescape") == "\udcff")
for t in ("x𐃿y", "\udcff\ud800", "é\udcfe"):
    for h in ("surrogateescape", "surrogatepass", "backslashreplace", "replace", "ignore"):
        try:
            print(h, t.encode("ascii" if "é" in t else "utf-8", h))
        except UnicodeEncodeError as e:
            print(h, "UnicodeEncodeError:", e)
try:
    b"\xed\xa0\x80\xff".decode("utf-8", "surrogatepass")
except UnicodeDecodeError as e:
    print("UnicodeDecodeError:", e)
print(ascii("\udcff"), repr("\ud83d"), len("x\udcff"), "x\udcff"[1] == "\udcff")
print("s\ud800t", file=sys.stderr)
