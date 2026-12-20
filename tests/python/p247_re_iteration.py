# re's iteration over matches (findall, finditer, scanner), splitting and
# substitution, with CPython's rules for empty matches, replacement
# templates, functions and counts, on str and bytes.
import re


def show(f):
    try:
        print(repr(f()))
    except Exception as e:
        print(type(e).__name__ + ":", e)


show(lambda: re.findall(r"a+", "caaab a"))
show(lambda: re.findall(r"(a)(b)?", "ab a"))
show(lambda: re.findall(r"", "ab"))
show(lambda: re.findall(r"x*", "axxb"))
show(lambda: [m.span() for m in re.finditer(r"a", "banana")])
show(lambda: [m.span() for m in re.finditer(r"x*", "axxb")])
show(lambda: [m.group() for m in re.finditer(r"\w+", "one two  three", )])
show(lambda: [m.span() for m in re.compile(r"\w").finditer("abcde", 1, 4)])
show(lambda: type(re.finditer("a", "a")).__name__)
s = re.compile(r"\d").scanner("a1b2")
show(lambda: (s.search(), s.search(), s.search(), s.pattern.pattern))
show(lambda: re.split(r"[,;]\s*", "a, b;c,  d"))
show(lambda: re.split(r"(,)", "a,b,c"))
show(lambda: re.split(r"(,)|(;)", "a,b;c"))
show(lambda: re.split(r",", "a,b,c,d", maxsplit=2))
show(lambda: re.split(r"\b", "a b"))
show(lambda: re.split(r"x*", "axbc"))
show(lambda: re.split(r"", "abc"))
show(lambda: re.sub(r"(\d+)", r"<\1>", "a1b22c333"))
show(lambda: re.sub(r"x*", "-", "abxd"))
show(lambda: re.sub("", "-", "ab"))
show(lambda: re.sub(r"a", lambda m: m.group().upper(), "banana"))
show(lambda: re.subn(r"a", "o", "banana", count=2))
show(lambda: re.sub(r"(?P<w>\w)", r"\g<w>\g<w>", "ab"))
show(lambda: re.sub(r"(\w)(\w)?", r"[\2\1]", "abc"))
show(lambda: re.sub(r"a", r"\n", "bab"))
show(lambda: re.sub(r"a", "\\\\", "bab"))
show(lambda: re.sub(r"a", r"\3", "a"))
show(lambda: re.sub(r"a", lambda m: None, "bab"))
show(lambda: re.sub(r"a", lambda m: 5, "bab"))
show(lambda: re.sub("b", "x", "aaa") is not None)
show(lambda: re.match(r"(a)(b)", "ab").expand(r"\2\1\g<0>"))
show(lambda: re.sub(rb"(\d)", rb"<\1>", b"a1b2"))
show(lambda: re.split(rb"\s", b"a b\tc"))
show(lambda: re.findall(rb"[a-c]+", bytearray(b"xxabcyy")))
show(lambda: re.sub(r"\s+", " ", "  many   spaces\there  ").strip())
show(lambda: re.findall(r"\d+(?:\.\d+)?", "pi 3.14, e 2.718, n 42"))
show(lambda: dict(re.findall(r"(\w+)=(\w+)", "a=1 b=2 c=3")))
show(lambda: re.sub(r"(?i)hello", "bye", "Hello hello HELLO"))
