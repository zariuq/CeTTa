total = 0
for i in range(10):
    if i % 2:
        continue
    total += i
print(total)
for x in [1, 2, 3]:
    if x == 2:
        break
else:
    print("no")
for x in []:
    pass
else:
    print("empty else")
for c in "héllo":
    print(c, end="|")
print()
print(list(range(5)), list(range(2, 10, 3)), list(range(5, 0, -1)), range(3), range(1, 9, 2), len(range(0, 10, 3)))
for i, p in enumerate(["a", "b"]):
    print(i, p)
print(list(zip([1, 2, 3], "ab")), list(reversed([1, 2, 3])), sum([1, 2, 3]), min([4, 2, 8]), max("hello"))
print(any([0, 0, 1]), all([1, 1, 0]), all([]), any([]))
