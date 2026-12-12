class C:
    def __repr__(self): return "C!"
print([C()], {"a": C()}, (C(),), {C()})
print([int | str], {"k": list[int]})
print({"x": int | None})
