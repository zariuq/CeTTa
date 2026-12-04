# the SyntaxWarnings a compilation emits (3.15): a return, break or continue
# leaving a finally block (PEP 765), is with a literal, an assertion of a
# tuple, a literal called or subscripted; shown as compiled, before any output
def f():
    try:
        pass
    finally:
        return 1
f()
for i in range(2):
    try:
        pass
    finally:
        break
x = 1
print(x is 1, x is "a", x is not (), x is None, x is (1, x))
assert (x, "m")
try:
    pass
finally:
    for j in []:
        break
    while False:
        continue
    def g():
        return 2
print([1, 2][x], (1, 2)["a"] if x == 0 else 0)
try:
    (1)(2)
except TypeError as e:
    print("call:", e)
try:
    print(5[0])
except TypeError as e:
    print("sub:", e)
code = compile("y is 2\nassert (y,)\n", "<warn>", "exec")
exec("def h():\n    try:\n        pass\n    finally:\n        return 3\nprint(h())\n")
print("done")
