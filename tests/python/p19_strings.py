s = "Hello, World"
print(s.upper(), s.lower(), s.split(", "), " a b  c ".split(), "  pad ".strip())
print(s.replace("l", "L"), s.startswith("He"), s.endswith("x"), s.find("World"), s.find("zz"), s.count("l"))
print("-".join(["a", "b", "c"]), "".join([]), "123".isdigit(), "12a".isdigit())
print(repr("it's"), repr('say "hi"'), repr('both \' and "'), repr("tab\there\n"), repr("\x01\x7f"))
print(s[0], s[-1], s[1:5], s[::-1], len("héllo"), str(42), repr(42), int("  -17 "), int("1_000"), int(True))
print(str([1, "a", None]), repr((1, "b")), [str(1), repr("x")])
