import builtins
GA = type(list[int])
cases = [lambda: GA(list), lambda: GA(list, int, 3), lambda: GA(list, int, x=1), lambda: GA(list, (int,)),
         lambda: (int | str)[int], lambda: list[int][str], lambda: isinstance(1, list[int]), lambda: issubclass(int, list[int]),
         lambda: isinstance(1, int | list[int]), lambda: int | 3, lambda: str[int], lambda: (int|str).__module__,
         lambda: list[int].__module__, lambda: hash(int|str) == hash(str|int),
         lambda: (int|str) == (str|int), lambda: int | int, lambda: None | None, lambda: tuple[()], lambda: tuple[int, ...],
         lambda: dict[str, list[int]].__args__, lambda: list[int] == list[int], lambda: list[int] | None,
         lambda: type[int].__origin__, lambda: [*tuple[int, str]], lambda: list[int].__parameters__,
         lambda: (int | list[int]).__args__, lambda: type(int | str), lambda: GA, lambda: type(list[int]) is GA,
         lambda: None | int, lambda: (None | int).__args__, lambda: type(int | str).__name__, lambda: issubclass(bool, int | str),
         lambda: isinstance("s", (bytes, int | str)), lambda: frozenset[int], lambda: enumerate[str],
         lambda: list[int].__unpacked__, lambda: (*tuple[int],)[0].__unpacked__, lambda: list[int] != list[str],
         lambda: {list[int]: 1}[list[int]], lambda: list[int].__class__, lambda: type(list[int]).__mro__,
         lambda: int | list[int] | None, lambda: (int | str) | (str | bytes), lambda: dict[str, int]({'a': 1})]
for i, f in enumerate(cases):
    try: print(i, repr(f()))
    except Exception as e: print(i, type(e).__name__, e)
class D(list[int]): pass
print(D.__bases__, D.__mro__[1])
