class Point:
    def __init__(self, x, y):
        self.x = x
        self.y = y
    def total(self):
        return self.x + self.y
s = 0
for i in range(10000):
    p = Point(i, i + 1)
    s += p.total()
print(s)
