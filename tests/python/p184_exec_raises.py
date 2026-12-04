src = "def g(x):\n    return x + 1\nresult = g(41)\n"
ns = {}
exec(src, ns)
print(ns["result"], ns["g"].__name__)
exec("raise ValueError(\"from exec\")", ns)
