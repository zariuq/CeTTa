# str methods in the forms the host does not take whole (the prelude's)
s = "pkg.sub.module_name"
n = 0
for i in range(5000):
    n += s.find(".", 4) + s.rfind(".") + len(s.rpartition(".")[0]) + len(s.partition(".")[2])
    n += s.startswith("pkg", 0) + s.endswith(("name", "x")) + s.count(".", 1)
    n += len(s.rsplit(".", 1)) + len(s.lstrip("p")) + len(s.rstrip("e"))
print(n)
