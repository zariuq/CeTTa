"""doc"""
print(list(globals().keys()))
x: int = 1
(y): print("non-simple evaluated?") = 2
a = type("A", (), {})()
a.b: print("attr ann evaluated?")
print(__conditional_annotations__)
for i in range(1):
    try:
        if i == 5:
            break
        z: str
    finally:
        w: float
q: list
print(__conditional_annotations__)
print(__annotate__.__qualname__, __annotate__.__name__)
print(__annotate__(1))
import sys
print(sys.modules[__name__].__annotations__)
print([k for k in globals() if 'annot' in k])
print(compile("x: int", "m", "exec").co_name)
try:
    __annotate__(3)
except NotImplementedError as e:
    print("NIE", repr(e))
print(__annotate__(2))
