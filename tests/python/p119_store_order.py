try:
    a[0] = b
except NameError as e:
    print(e)
try:
    a.x = b
except NameError as e:
    print(e)
d = {}
def k():
    print("k"); return 1
def v():
    print("v"); return 2
def o():
    print("o"); return d
o()[k()] = v()
class A:
    pass
def oa():
    print("oa"); return A
oa().attr = v()
print(d, A.attr)
