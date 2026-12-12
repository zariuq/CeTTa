ys = [[1, 2], [], (3,), "ab"]
print([*y for y in ys])
print(sorted({*y for y in ys}, key=str))
print({**d for d in [{1: 'a'}, {2: 'b', 1: 'c'}]})
g = (*y for y in ys)
print(type(g).__name__, list(g))
print(list(*y for y in ys))
print([*range(i) for i in range(4) if i % 2])
print([*(y if y else [0]) for y in ys])
print({**{k: v} for k, v in [(1, 2), (3, 4)]})
def gen():
    r = yield 1
    print("gen got", r)
    yield 2
it = (*x for x in [gen()])
print(next(it), it.send("hello"))
for bad in ("[*1 for x in [0]]", "{*1 for x in [0]}", "{**1 for x in [0]}", "list(*1 for x in [0])"):
    try:
        eval(bad)
    except TypeError as e:
        print(type(e).__name__, e)
async def agen():
    yield [1, 2]
    yield [3]
async def main():
    return [z async for z in (*w async for w in agen())]
co = main()
try:
    co.send(None)
except StopIteration as e:
    print(e.value)
