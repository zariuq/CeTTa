class Pause:
    def __await__(self):
        v = yield "paused"
        return v

async def counter(n):
    for i in range(n):
        got = await Pause()
        yield i * 10 + (got or 0)
    print("counter done")

def drive(coro, feed=None):
    log = []
    try:
        x = coro.send(None)
        while True:
            log.append(x)
            x = coro.send(feed)
    except StopIteration as e:
        return e.value, log

async def main():
    out = []
    async for v in counter(3):
        out.append(v)
    return out

print(drive(main()))
print(drive(main(), feed=1))

async def echo():
    received = []
    try:
        while True:
            x = yield len(received)
            received.append(x)
    except GeneratorExit:
        print("closing with", received)
        raise
    finally:
        print("finally")

async def talk():
    g = echo()
    print(type(g).__name__, g.ag_running)
    first = await g.asend(None)
    second = await g.asend("a")
    third = await g.asend("b")
    await g.aclose()
    try:
        await g.asend("c")
    except StopAsyncIteration:
        print("closed: StopAsyncIteration")
    return first, second, third

print(drive(talk()))

async def thrower():
    try:
        yield 1
    except ValueError as e:
        yield "caught " + str(e)
    yield 3

async def throw_in():
    g = thrower()
    a = await g.__anext__()
    b = await g.athrow(ValueError("x"))
    c = await g.__anext__()
    try:
        await g.__anext__()
    except StopAsyncIteration:
        return a, b, c, "end"

print(drive(throw_in()))

async def stubborn():
    try:
        yield 1
    finally:
        yield 2

async def ignore_exit():
    g = stubborn()
    await g.__anext__()
    try:
        await g.aclose()
    except RuntimeError as e:
        return str(e)

print(drive(ignore_exit()))

async def bad():
    yield 1
    raise StopAsyncIteration

async def run_bad():
    out = []
    try:
        async for v in bad():
            out.append(v)
    except RuntimeError as e:
        out.append(str(e))
    return out

print(drive(run_bad()))
