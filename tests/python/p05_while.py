i = 0
total = 0
while i < 10:
    i += 1
    if i == 3:
        continue
    if i == 8:
        break
    total += i
else:
    print("not reached")
print(i, total)
j = 0
while j < 3:
    j += 1
else:
    print("else ran", j)
k = 0
while True:
    k += 1
    m = 0
    while m < k:
        m += 1
        if m == 2:
            break
    if k > 4:
        break
print(k, m)
