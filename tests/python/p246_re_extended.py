# re's constructs past the regular ones, on the runtime's regex layer:
# look-ahead and look-behind, backreferences (case-insensitive too), atomic
# groups, possessive repeats and group conditions.
import re


def show(f):
    try:
        print(repr(f()))
    except Exception as e:
        print(type(e).__name__ + ":", e)


show(lambda: re.match(r"(?<=a)b", "ab"))
show(lambda: re.search(r"(?<=a)b", "ab"))
show(lambda: re.search(r"(?<!a)b", "ab cb"))
show(lambda: re.search(r"(?<=ab|cd)x", "cdx"))
show(lambda: re.compile(r"(?<=a)b").search("ab", 1))
show(lambda: re.search(r"a(?=b)", "ac ab"))
show(lambda: re.search(r"a(?!b)", "ab ac"))
show(lambda: re.search(r"(?=(\w+))\w", "abc").groups())
show(lambda: re.findall(r"(?=(aa))", "aaaa"))
show(lambda: re.search(r"(a)\1", "xaay"))
show(lambda: re.search(r"(?i)(a)\1", "xaAy"))
show(lambda: re.search(r"(?i)(σ)\1", "Σς"))
show(lambda: re.search(rb"(?i)(a)\1", b"xaAy"))
show(lambda: re.search(r"(?P<q>['\"]).*?(?P=q)", "say 'hi' \"x\""))
show(lambda: re.search(r"(a)|\1", "x"))
show(lambda: re.match(r"(?>a+)b", "aaab"))
show(lambda: re.match(r"(?>a+)a", "aaa"))
show(lambda: re.match(r"(?>(a+))(b)", "aab").groups())
show(lambda: re.match(r"(?>a|ab)c", "abc"))
show(lambda: re.match(r"a++a", "aaa"))
show(lambda: re.match(r"a*+b", "aab"))
show(lambda: re.match(r"a?+a", "a"))
show(lambda: re.match(r"a{1,2}+a", "aaa"))
show(lambda: re.match(r"(?:ab)++", "ababx"))
show(lambda: re.match(r"(a)?(?(1)b|c)", "ab"))
show(lambda: re.match(r"(a)?(?(1)b|c)", "c"))
show(lambda: re.match(r"(a)?(?(1)b)", "x"))
show(lambda: re.match(r"(?P<o><)?\w+(?(o)>)", "<tag>"))
show(lambda: re.match(r"(?P<o><)?\w+(?(o)>)", "tag>"))
show(lambda: re.match(r"(a|)*", "aa").groups())
show(lambda: re.match(r"(a*)+", "b").groups())
show(lambda: re.match(r"(a|b)*?c", "abac").groups())
show(lambda: re.match(r"(?:(a)|b)*", "ab").groups())
show(lambda: re.match(r"((a)|b)+", "ab").groups())
show(lambda: re.match(r"((a)|b)+", "ab").lastindex)
show(lambda: re.match(r"(a)(b)", "ab").lastindex)
show(lambda: re.match(r"((a)b)", "ab").lastindex)
show(lambda: re.match(r"(?P<x>a)(?P<y>b)?", "a").lastgroup)
show(lambda: re.match(r"(a)(b)?", "a").lastindex)
