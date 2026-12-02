class Ticker:
    def __init__(self, n):
        self.n = n
        self.i = 0
    def __aiter__(self):
        return self
    async def __anext__(self):
        if self.i >= self.n:
            raise StopAsyncIteration
        self.i += 1
        return self.i

class Pause:
    def __await__(self):
        yield "tick"

class Slow:
    def __init__(self, items):
        self.items = list(items)
    def __aiter__(self):
        return self
    def __anext__(self):
        return self._next()
    async def _next(self):
        await Pause()
        if not self.items:
            raise StopAsyncIteration
        return self.items.pop(0)

class CM:
    def __init__(self, name, suppress=False):
        self.name = name
        self.suppress = suppress
    async def __aenter__(self):
        print("enter", self.name)
        await Pause()
        return self.name.upper()
    async def __aexit__(self, t, v, tb):
        print("exit", self.name, t.__name__ if t else None, v)
        return self.suppress

def drive(coro):
    steps = 0
    try:
        while True:
            coro.send(None)
            steps += 1
    except StopIteration as e:
        return e.value, steps

async def main():
    out = []
    async for i in Ticker(3):
        out.append(i)
    else:
        out.append("else")
    async for x in Slow("abc"):
        if x == "b":
            continue
        out.append(x)
    async for i in Ticker(10):
        if i == 2:
            break
    else:
        out.append("not reached")
    async with CM("a") as v:
        out.append(v)
    async with CM("b", suppress=True):
        raise ValueError("inside")
    try:
        async with CM("c") as w, CM("d") as z:
            out.append((w, z))
            raise KeyError("k")
    except KeyError as e:
        out.append("caught " + repr(e))
    return out

print(drive(main()))

async def early():
    async with CM("r"):
        return "returned"
print(drive(early()))

async def errors():
    msgs = []
    for obj in (5, Ticker):
        try:
            async for _ in obj:
                pass
        except TypeError as e:
            msgs.append(str(e))
    class NoNext:
        def __aiter__(self):
            return 1
    try:
        async for _ in NoNext():
            pass
    except TypeError as e:
        msgs.append(str(e))
    class BadNext:
        def __aiter__(self):
            return self
        def __anext__(self):
            return 7
    try:
        async for _ in BadNext():
            pass
    except TypeError as e:
        msgs.append(str(e) + " / cause: " + str(e.__cause__))
    for mgr in (object(), CM):
        try:
            async with mgr:
                pass
        except TypeError as e:
            msgs.append(str(e))
    class BadEnter:
        def __aenter__(self):
            return 1
        async def __aexit__(self, *a):
            pass
    try:
        async with BadEnter():
            pass
    except TypeError as e:
        msgs.append(str(e))
    return msgs

for m in drive(errors())[0]:
    print(m)
