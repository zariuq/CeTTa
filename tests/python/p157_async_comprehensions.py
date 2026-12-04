class Pause:
    def __await__(self):
        yield "p"

async def agen(n):
    for i in range(n):
        await Pause()
        yield i

async def double(x):
    await Pause()
    return x * 2

def drive(coro):
    try:
        while True:
            coro.send(None)
    except StopIteration as e:
        return e.value

async def main():
    a = [x async for x in agen(4)]
    b = {x: x * x async for x in agen(3) if x}
    c = {x % 2 async for x in agen(5)}
    d = [await double(x) for x in range(3)]
    e = [y async for x in agen(3) for y in range(x)]
    f = [x async for x in agen(5) if await double(x) > 4]
    g = (x * 10 async for x in agen(3))
    h = [v async for v in g]
    k = (await double(x) for x in [5, 6])
    m = [v async for v in k]
    return a, b, c, d, e, f, h, type(g).__name__, m

print(drive(main()))

def sync_genexp():
    return type((x async for x in agen(2))).__name__
print(sync_genexp())
