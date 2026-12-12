from __future__ import annotations
def g(a: lambda *a: 1, b: lambda: 0, c: lambda *, k: k, d: lambda x, /, y=2, *z, w, **kw: 0) -> {x: 1 for x in y}: pass
def h(a: 1.0, b: 1e16, c: 100.0, d: 1e-5, e: 2.5j, f: 1e309j, g: 0x10, h: 10**100, i: 'a"b', j: "a'b", k: 'a\'b"c', l: '\t\x00ሴ\U0001F600', m: f"{x!s}{y=}{z:{w}.{p}}" , n: f'{"q"}', o: rb'\d', p: x if y else (z if w else v)) -> (a, b): pass
def k(a: a or b and not c, b: (a or b) and c, c: -(-x), d: 2**3**4, e: (2**3)**4, f: a - (b - c), g: (a - b) - c, h: a[b:c, d], i: a[:], j: a[::], k: (*a,), l: [*a, *b], m: {**a}, n: f(*a, **k, x=1), o: f(x for x in y), p: f((x for x in y), 1), s: t"t{a}b{c!r:>3}", u: 1 if 2 else 3 if 4 else 5, v: (lambda: 1)(), w: x.y(), z: (-1) .real, aa: 1 .real, bb: 1.5 .real, cc: True, dd: None, ee: ..., ff: (...), gg: {1, 2}, hh: {}, ii: [], jj: (), kk: (1, 2), ll: a @ b, mm: a // b, nn: a % b, oo: a >> b << c, pp: a | b ^ c & d): pass
print(g.__annotations__)
print(h.__annotations__)
print(k.__annotations__)
