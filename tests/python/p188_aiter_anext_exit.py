import builtins
print(getattr(builtins, "True"), getattr(builtins, "None"), builtins.__debug__, repr(exit), repr(quit))
class AIt:
    def __init__(self): self.i = 0
    def __aiter__(self): return self
    async def __anext__(self):
        self.i += 1
        if self.i > 2: raise StopAsyncIteration
        return self.i
async def main():
    it = aiter(AIt())
    print(await anext(it), await anext(it), await anext(it, "done"))
    try:
        await anext(it)
    except StopAsyncIteration:
        print("stop")
    async def agen():
        yield 10
        yield 20
    g = agen()
    print(await anext(g), await anext(g), await anext(g, None))
co = main()
try:
    co.send(None)
except StopIteration:
    pass
for f in (lambda: aiter(5), lambda: anext(5), lambda: aiter([])):
    try: f()
    except TypeError as e: print("TE", e)
try:
    exit(3)
except SystemExit as e:
    print("exit", e.code)
quit()
print("not reached")
