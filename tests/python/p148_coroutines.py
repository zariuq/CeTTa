async def add(a, b):
    return a + b

async def main():
    x = await add(1, 2)
    print("x", x)
    return x * 10

c = main()
print(type(c).__name__, c.cr_running, c.cr_await)
try:
    c.send(None)
except StopIteration as e:
    print("result", e.value)

class Awaitable:
    def __await__(self):
        got = yield "suspend"
        print("resumed with", got)
        return 42

async def uses():
    v = await Awaitable()
    w = await add(v, 1)
    return v, w

c = uses()
print(c.send(None), c.cr_suspended)
try:
    c.send("hello")
except StopIteration as e:
    print("got", e.value)

async def bad():
    await 5
try:
    bad().send(None)
except TypeError as e:
    print("TypeError", e)

class BadAwait:
    def __await__(self):
        return 7
async def bad2():
    await BadAwait()
try:
    bad2().send(None)
except TypeError as e:
    print("TypeError", e)

c = add(1, 2)
try:
    c.send(None)
except StopIteration:
    pass
try:
    c.send(None)
except RuntimeError as e:
    print("RuntimeError", e)

async def thrower():
    try:
        await Awaitable()
    except ValueError as e:
        print("caught", e)
        return "handled"
c = thrower()
print(c.send(None))
try:
    c.throw(ValueError("boom"))
except StopIteration as e:
    print("after throw", e.value)

w = add(3, 4).__await__()
print(type(w).__name__, iter(w) is w)
try:
    next(w)
except StopIteration as e:
    print("wrapper done", e.value)

def drive(coro):
    try:
        while True:
            coro.send(None)
    except StopIteration as e:
        return e.value

async def fib(n):
    if n < 2:
        return n
    return await fib(n - 1) + await fib(n - 2)
print(drive(fib(10)))
print(drive(main()))
