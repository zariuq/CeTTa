# Encoding texts and decoding byte strings under three codecs and seven error
# handlers, every result printed with its repr or its exception.
texts = ["", "abc", "caf\xe9", "€", "\U0001f600", "a\udc80b", "\ud800", "\udcff\udc41",
         "x\x00y", "Āÿ", "\x7f\x80", "\udfff\ud800z", "\U0010ffff"]
blobs = [b"", b"abc", b"caf\xc3\xa9", b"\xe2\x82\xac", b"\xf0\x9f\x98\x80", b"a\x80b", b"\xff\xfe",
         b"\xed\xa0\x80", b"\xc3", b"\xe2\x82", b"\xc0\xaf", b"x\xf4\x90\x80\x80y"]
codecs = ["utf-8", "ascii", "latin-1"]
handlers = ["strict", "ignore", "replace", "backslashreplace", "surrogateescape", "surrogatepass",
            "xmlcharrefreplace"]


def show(f):
    try:
        return repr(f())
    except Exception as e:
        return type(e).__name__ + ": " + str(e)


for codec in codecs:
    for handler in handlers:
        print(codec, handler)
        for t in texts:
            print("  ", repr(t), show(lambda: t.encode(codec, handler)))
        for b in blobs:
            print("  ", repr(b), show(lambda: b.decode(codec, handler)))
