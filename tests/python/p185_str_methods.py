tests = [
 ("capitalize", "hello world", ()), ("casefold", "HeLLo", ()), ("center", "ab", (6, "*")), ("count", "banana", ("a",)),
 ("endswith", "abc", ("bc",)), ("expandtabs", "a\tb", (4,)), ("find", "abc", ("c",)), ("index", "abc", ("b",)),
 ("isalnum", "ab1", ()), ("isalpha", "ab", ()), ("isascii", "ab", ()), ("isdecimal", "12", ()), ("isdigit", "12", ()),
 ("isidentifier", "a_1", ()), ("islower", "ab", ()), ("isnumeric", "12", ()), ("isprintable", "ab", ()),
 ("isspace", " ", ()), ("istitle", "Ab", ()), ("isupper", "AB", ()), ("join", ",", (["a", "b"],)), ("ljust", "ab", (5, "-")),
 ("lower", "AB", ()), ("lstrip", "  ab", ()), ("lstrip", "xxab", ("x",)), ("partition", "a=b", ("=",)),
 ("removeprefix", "abc", ("a",)), ("removesuffix", "abc", ("c",)), ("replace", "aaa", ("a", "b", 2)), ("rfind", "abca", ("a",)),
 ("rindex", "abca", ("a",)), ("rjust", "ab", (5,)), ("rpartition", "a=b=c", ("=",)), ("rsplit", "a b c", (None, 1)),
 ("rstrip", "ab  ", ()), ("rstrip", "abxx", ("x",)), ("split", "a,b,,c", (",",)), ("split", "a b c", (None, 1)), ("splitlines", "a\nb", ()),
 ("startswith", "abc", (("x", "a"),)), ("strip", "xxaxx", ("x",)), ("swapcase", "aB", ()), ("title", "ab cd", ()),
 ("translate", "abc", ({97: "X"},)), ("upper", "ab", ()), ("zfill", "-42", (5,)), ("format", "{}-{}", (1, 2)),
]
bad = []
for name, s, args in tests:
    try:
        r = getattr(s, name)(*args)
        print(name, repr(r))
    except Exception as e:
        print(name, "ERR", type(e).__name__, e)
