print("{} + {} = {}".format(1, 2, 3), "{0}{1}{0}".format("a", "b"), "{name}!".format(name="hi"))
print("{:>8.3f}|{:^7}|{!r}|{0:{1}}".format(3.14159, "mid", "q", 5) if False else "{:>8.3f}|{:^7}|{!r}".format(3.14159, "mid", "q"))
print("{0:{1}}|{x[0]}|{x[k]}|{o.real}|{{}}|{{{0}}}".format(42, 6, x={0: "zero", "k": "kay"}, o=7))
print("{0[1]}".format([10, 20]), "{p.imag}".format(p=3), "{:,}".format(10**6))
print("{a}-{b}".format_map({"a": 1, "b": 2}))
for bad in ["{", "}", "{0!x}", "{0:{1:{2}}}", "{} {0}", "{0} {}", "{5}", "{a.}", "{0[}", "{0]x}", "{!r", "{x"]:
    try:
        print(bad, "->", bad.format("v", "w", "z", a="A", x="X"))
    except (ValueError, IndexError, KeyError) as e:
        print(bad, type(e).__name__, e)
