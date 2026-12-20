"""Small independent, explicitly typed HOL task vocabulary."""

from dataclasses import dataclass
import json
from pathlib import Path


@dataclass(frozen=True)
class Sort:
    name: str
    params: tuple = ()
    variable: bool = False

    def __str__(self):
        return (
            "("
            + ("V" if self.variable else "T")
            + " "
            + json.dumps(self.name)
            + "".join(" " + str(a) for a in self.params)
            + ")"
        )


def arr(*args):
    if len(args) == 1:
        return args[0]
    return Sort("fun", (args[0], arr(*args[1:])))


def tv(n):
    return Sort(n, (), True)


B = Sort("bool")
IND = Sort("ind")
N = Sort("num")
A = tv("A")
Y = tv("B")


@dataclass(frozen=True)
class Expr:
    form: str
    typ: Sort
    left: object
    right: object = None

    def __str__(self):
        left, right = (
            (json.dumps(self.left), self.typ)
            if self.form in ("v", "c")
            else (self.left, self.right)
        )
        return f"({self.form} {left} {right})"

    def __call__(self, *args):
        f = self
        for a in args:
            assert f.typ.name == "fun" and f.typ.params[0] == a.typ, (str(f), str(a))
            f = Expr("A", f.typ.params[1], f, a)
        return f


def c(n, t):
    return Expr("c", t, n)


def var(n, t):
    return Expr("v", t, n)


def lam(*args):
    *binders, body = args
    for v in reversed(binders):
        assert v.form == "v"
        body = Expr("L", arr(v.typ, body.typ), v, body)
    return body


def eq(x, y):
    return c("=", arr(x.typ, x.typ, B))(x, y)


def selfid(n, ty=B):
    x = var(n, ty)
    return lam(x, x)


def write_task(name, rows):
    Path(name).write_text("".join("\t".join(map(str, row)) + "\n" for row in rows))
