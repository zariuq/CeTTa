from __future__ import annotations
"""doc"""
print([k for k in globals() if 'annot' in k])
x: int = 1
(y): print("e") = 2
if x:
    z: list[int]
def f(a: int, *b: str, c: dict[str, int] = 3, **d: "q") -> None | 1e309: pass
print(f.__annotations__, f.__annotate__.__qualname__)
print(f.__annotate__(1) if f.__annotate__ else None)
class C:
    """cdoc"""
    p: lambda x, *y, z=3: x
    q: [i for i in range(3) if i] = 5
    r: {1: 2, **k} | {3, 4} | f"a{b!r:>{w}}c{{d}}" | 1j | -1.5j | (1,) | () | ... | b'x\n' | 'it\'s' | u'u'
    s: a if b else c
    t: (not a) | ~b | -c | +d | a**-b | (-a)**b | a.b.c | 1 .real | x[1:2, ::3] | x[()] | x[*a]
    u: a < b <= c is not d not in e
    v: lambda: (x := 1)
    def m(self) -> C: pass
print(list(C.__dict__.keys()))
print(C.__annotations__)
print(C.m.__annotations__)
print(__annotations__)
import sys
print(sys.modules[__name__].__annotations__ is __annotations__, sys.modules[__name__].__annotate__)
import __future__
print(__future__.annotations, __future__.annotations.getMandatoryRelease(), __future__.all_feature_names[-1])
print(__future__.CO_FUTURE_ANNOTATIONS == __future__.annotations.compiler_flag)
