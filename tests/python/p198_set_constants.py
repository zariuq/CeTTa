# the frozenset constants of set displays (3.15): folded displays of 3 to 30 constants,
# rebuilt once when they hold an identifier-like str; one per key in a compilation, the
# first registered (nested units first); used directly by for and in
print({10, 2, 18})
print({2, 18, 10})
print({"s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "s12", "s13", "s14", "s15", "s16", "s17", "s18", "s19", "s20", "s21", "s22", "s23", "s24", "s25", "s26", "s27", "s28", "s29"})
print({"t0", "t1", "t2", "t3", "t4", "t5", "t6", "t7", "t8", "t9", "t10", "t11", "t12", "t13", "t14", "t15", "t16", "t17", "t18", "t19", "t20", "t21", "t22", "t23", "t24", "t25", "t26", "t27", "t28", "t29", "t30"})
print({"u0", "u1", "u2", "u3", "u4", "u5", "u6", "u7", "u8", "u9", "u10", "u11", "u12", "u13", "u14", "u15", "u16"})
for x in {"p", "q", "r", "s", "t"}: print(x, end=" ")
print()
print("q" in {"p", "q"}, [x for x in {"m", "n"}])
def f(): return {"c", "a", "b", "d"}
print({"d", "b", "a", "c"}, f())
def f():
    return {2, 18, 10}
print({10, 2, 18}, f())
class C:
    s = {18, 2, 10}
print(C.s, {2, 10, 18})
x = 10
print(x in {2, 10}, [y for y in {18, 2} for z in {10, 2, 18}])
print(1 < 2 in {2, 18, 10}, 2 in {10, 2} in [True])
g = (a for a in {10, 18, 2, 26, 34})
print(list(g))
print({"ab", "cd", "ef", "gh", "ij"}, {"ef", "ab", "cd", "gh", "ij"})
for q in {"ab", "cd", "ef", "gh", "ij"}: print(q, end=" ")
print()
for q in {"x1", "y2"}: print(q, end=" ")
print()
print({1, 1.0, 2}, {1.0, 1, 2}, {True, 1, 2}, {0.0, -0.0, 5}, {-0.0, 0.0, 5})
lam = lambda: {18, 10, 2, 26}
print(lam(), {26, 2, 10, 18})
print([w for w in {"p", "q", "r", "s", "t"}], {k: 0 for k in {9, 1, 17, 25, 33}})
