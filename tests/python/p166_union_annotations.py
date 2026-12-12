def f(x: int | None = None) -> list[str] | None:
    return None
print(f.__annotations__)
print(int | str, type(int | str).__name__, (int | str) | None)
print(isinstance(3, int | str), isinstance("a", int | None))
