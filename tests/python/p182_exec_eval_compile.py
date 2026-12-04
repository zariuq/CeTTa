print(eval("1 + 2"), eval(" 3 * 4"), eval("1, 2,"), eval("(lambda x: x + 1)(5)"))
x = 10
print(eval("x * 2"), eval("x + y", {"x": 1, "y": 2}), eval("x + y", {"x": 1}, {"y": 5}))
exec("z = x + 1")
print(z)
g = {}
exec("a = 1\nb = a + 1\ndef f(n): return n * b\n", g)
print(sorted(k for k in g if k != "__builtins__"), g["f"](3), type(g["__builtins__"]).__name__)
def inner():
    v = 5
    exec("v = 99; w = 1")
    print(v, "w" in locals(), eval("v + 1"))
inner()
c = compile("p = 7\nprint('in code', p)", "<mine>", "exec")
print(type(c).__name__, c.co_name, c.co_filename)
exec(c)
print(p)
ce = compile("2 ** 10", "<e>", "eval")
print(eval(ce), exec(ce))
loc = {}
exec("class K:\n    n = 3\nk = K()", None, loc) if False else exec("class K:\n    n = 3\nk = K()", {}, loc)
print(type(loc["k"]).__name__, loc["k"].n)
for src, mode in [("x = ", "exec"), ("x = 1", "eval"), ("1;", "eval"), ("  1\n", "exec"), ("*a, b", "eval"), ("return 1", "exec")]:
    try:
        compile(src, "<string>", mode)
    except SyntaxError as e:
        print(type(e).__name__, e.msg, e.lineno, e.offset, repr(e.text))
for f in (lambda: exec(5), lambda: eval([]), lambda: exec("1", []), lambda: eval("1", []), lambda: eval("1", {}, 5), lambda: compile("1", "f", "bogus"), lambda: eval("1/0")):
    try: print(f())
    except Exception as e: print(type(e).__name__, e)
print(eval("[i * i for i in range(4)]"), eval("sum(range(5))"))
