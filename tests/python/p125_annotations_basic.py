def f(x: int, y: "str" = "a") -> bool:
    return True
print(f.__annotations__)
count: int = 5
label: str
print(count, __annotations__)
class P:
    x: int
    y: float = 1.5
    def m(self) -> None:
        local: int = 3
        return local
print(P.__annotations__, P.y, P().m())
